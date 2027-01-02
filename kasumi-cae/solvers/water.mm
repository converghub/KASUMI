#include "Advance.hpp"
#include "water.hpp"
#include <cerrno>
#include <charconv>
#include <cstdio>
#include <cstdlib>
#include <iomanip>

namespace {
using namespace water;

struct Arguments {
    int count;
    char** args;
    int i=1;
    std::string next(){
        if(i==count)throw std::invalid_argument("Missing argument");
        return args[i++];
    }
    unsigned whole(unsigned min,unsigned max){
        std::string s=next();
        unsigned x=0;
        auto stop=s.data()+s.size();
        auto result=std::from_chars(s.data(),stop,x);
        if(result.ec!=std::errc()||result.ptr!=stop||x<min||x>max)throw std::invalid_argument("Invalid integer");
        return x;
    }
    unsigned substeps(){
        // Optional final argument, also used by the display-only replay.
        unsigned n=i==count?1:whole(1,16);
        if(n&(n-1))throw std::invalid_argument("Substeps must be a power of two");
        return n;
    }
    double real(double min,double max){
        std::string s=next();
        char* end=nullptr;
        errno=0;
        double x=std::strtod(s.c_str(),&end);
        if(errno||end==s.c_str()||end!=s.c_str()+s.size()||!(x>=min&&x<=max))
            throw std::invalid_argument("Invalid real input");
        return x;
    }
};

// A power of two divides the binary32 output interval exactly. Keep the
// CFL controller and pressure history across *all* internal intervals.
class OutputAdvance {
    unsigned count;
    Advance advance;
public:
    OutputAdvance(float dt,unsigned n):count(n),advance(dt/n,.80){}
    Interval operator()(Tank& tank,id<MTLCommandQueue> queue){
        Interval q;
        for(unsigned i=0;i<count;++i){
            q.include(advance(tank,queue));
            if(q.parts>256)throw std::runtime_error("Required flow update count exceeds 256");
        }
        return q;
    }
};

std::ofstream csv(const char* path,const char* names){
    std::ofstream f(path);
    f.exceptions(std::ios::failbit|std::ios::badbit);
    f<<names<<'\n'<<std::setprecision(17);
    return f;
}

void bodies(const Tank& tank,std::ofstream& file,double time){
    auto grain=static_cast<const Grain*>(tank.bodies().contents);
    for(unsigned i=0;i<tank.params().dim.w;++i){
        const auto& b=grain[i];
        file<<time<<','<<i+1;
        for(auto v:{b.x,b.u,b.n,b.ell})for(unsigned j=0;j<3;++j){
            if(!std::isfinite(v[j]))throw std::runtime_error("Nonfinite body state");
            file<<','<<v[j];
        }
        file<<'\n';
    }
}

// Intersection of a unit horizontal cell with a circular sector at x=z=0.
double sector(double x,double z,double r){
    auto primitive=[&](double t){
        return .5*(t*std::sqrt(std::max(0.,r*r-t*t))+r*r*std::asin(std::min(1.,t/r)));
    };
    auto above=[&](double level){
        if(level>=r)return 0.;
        double edge=std::min(x+1,std::sqrt(r*r-level*level));
        return edge<=x ? 0. : primitive(edge)-primitive(x)-level*(edge-x);
    };
    return std::clamp(above(z)-above(z+1),0.,1.);
}

// Additional release shapes. Keep KASUMI's cell volume fraction convention.
void initialShape(Tank& tank,const std::string& mode,double depth,double rise,double width){
    auto v=static_cast<float4*>(tank.flow().contents);
    auto c=tank.params();
    double h=c.fluid.x,k=std::numbers::pi/c.dim.x;
    for(unsigned x=0;x<c.dim.x;++x){
        double high=depth+rise,span=std::clamp(width/h-x,0.,1.);
        if(mode=="wave"){
            high=depth+rise*(std::sin((x+1)*k)-std::sin(x*k))/k;
            span=1;
        }
        for(unsigned z=0;z<c.dim.z;++z){
            if(mode=="cylinder")span=sector(x,z,width/h);
            for(unsigned y=0;y<c.dim.y;++y){
                auto fill=[&](double a){return std::clamp(a/h-y,0.,1.);};
                v[x+c.dim.x*(y+c.dim.y*z)].w=float((1-span)*fill(depth)+span*fill(high));
            }
        }
    }
}

// Small-grid reference check only. The solver itself never requires this file.
void writeAudit(const Tank& tank){
    const auto& c=tank.params();
    auto n=c.dim.x*c.dim.y*c.dim.z;
    std::ofstream f("projection.bin",std::ios::binary);
    f.exceptions(std::ios::failbit|std::ios::badbit);
    for(auto b:{tank.star(),tank.masks()})f.write(static_cast<const char*>(b.contents),n*sizeof(float4));
    f.write(static_cast<const char*>(tank.potentials().contents),n*sizeof(simd_float2));
    f.close();
}

int run(Arguments args){
    auto mode=args.next();
    if(mode!="still"&&mode!="gate"&&mode!="column"&&mode!="wave"&&mode!="cylinder")
        throw std::invalid_argument("Unknown release");
    Settings s;
    s.side=args.whole(32,192);
    double length=args.real(.1,100),rho=args.real(200,3000),gas=args.real(.01,rho*.95);
    double nu=args.real(0,.01),depth=args.real(0,length/4),rise=args.real(0,length/4-depth);
    double width=args.real(0,length),x0=args.real(0,length),z0=args.real(0,length);
    double px=args.real(0,length),py=args.real(0,length/4),pz=args.real(0,length);
    unsigned number=args.whole(0,8);
    double bx=args.real(0,length),by=args.real(0,length/4),bz=args.real(0,length);
    double gap=args.real(0,length),a=args.real(.0001,10),b=args.real(.0001,10),sg=args.real(.05,10);
    double duration=args.real(.0001,100);
    unsigned steps=args.whole(2,1600);
    s.cycles=args.whole(2,32);
    unsigned frames=args.whole(0,std::min(16u,steps)),stride=args.whole(1,8);
    bool audit=args.whole(0,1);
    unsigned substeps=args.substeps();
    if(args.i!=args.count||(s.side/4)%stride||frames==1||(audit&&s.side!=32)
       ||(mode=="wave"&&rise>=depth)||gas/rho<1.e-4||duration/steps>.051)
        throw std::invalid_argument("Invalid time, output or wave controls");
    if(number&&(a>bx||bx+a>length||b>by||by+b>length/4||a>bz||bz+(number-1)*gap+a>length
                 ||(number>1&&gap<2*a)))throw std::invalid_argument("Body placement");
    s.layers=number ? uint4{number,1,1,0} : uint4{0,0,0,0};
    float L=float(length);
    s.box={L,.25f*L,L,float(duration/steps)};
    s.air=float(gas/rho);
    s.viscosity=float(nu);
    s.width=mode=="column"?float(width):0.f;
    s.water={float(depth),mode=="column"?float(rise):0.f,float(x0),float(z0)};
    // The solver uses density ratios. Its liquid mass unit is 1000 kg/m³.
    s.material={float(a),float(b),float(sg*1000),0};
    s.law.x=float(std::max({.01,2.01*std::max(a,b),length/16}));
    s.contactsPerStep=4;
    s.initialCycles=std::max(16,s.cycles);
    s.check();
    checkPointBound(s.side);

    auto device=MTLCreateSystemDefaultDevice();
    if(!device)throw std::runtime_error("No Metal device");
    auto queue=[device newCommandQueue];
    if(!queue)throw std::runtime_error("No command queue");
    auto path=[NSProcessInfo.processInfo.arguments.firstObject.stringByDeletingLastPathComponent
        stringByAppendingPathComponent:@"transport.metallib"];
    NSError* error=nil;
    auto lib=[device newLibraryWithURL:[NSURL fileURLWithPath:path] error:&error];
    if(!lib)throw std::runtime_error(error?error.localizedDescription.UTF8String:"Missing transport.metallib");
    Tank tank(device,lib,s);
    if(mode=="gate"||mode=="wave"||mode=="cylinder")initialShape(tank,mode,depth,rise,width);
    auto grain=static_cast<Grain*>(tank.bodies().contents);
    for(unsigned i=0;i<number;++i)grain[i].x={float(bx),float(by),float(bz+i*gap),float(a)};
    const auto& c=tank.params();
    auto data=csv("gauges.csv","step,time_s,parts,dt_last_s,cfl,div_per_s,alpha_over,alpha_under,water_m3,"
                  "level_m,mode_m,front10_m,front50_m,front90_m,front1mm_m,probe_Pa,hydro_Pa,nonhydro_Pa,dynamic_Pa,"
                  "wall_N,wall_hydro_N,wall_moment_Nm,top_alpha,rejected,contacts,overlap_m,gpu_ms,"
                  "min_dt_s,max_dt_s,imbalance,residual_ratio,extra_cycles,force_error_N,pressure_error_Pa,"
                  "front_spread_m,cut_trials,cut_used,wall_reorder_N,probe_lower_Pa,probe_upper_Pa,"
                  "front50_cap_m,front50_rays,wall_mixed_Nm,wall_lower_Nm,wall_upper_Nm,moment_error_Nm");
    auto tracks=csv("bodies.csv","time_s,body,x_m,y_m,z_m,ux_mps,uy_mps,uz_mps,nx,ny,nz,Lx_m2ps,Ly_m2ps,Lz_m2ps");
    bodies(tank,tracks,0.);
    unsigned frame=0;
    OutputAdvance advance(s.box.w,substeps);
    for(unsigned i=1;i<=steps;++i)@autoreleasepool{
        Interval q=advance(tank,queue);
        double time=double(s.box.w)*i;
        Fields fields(tank,rho);
        if(mode=="cylinder")fields.radialFront();
        auto probe=fields.sample(px,py,pz);
        auto wall=fields.wall();
        auto bound=fields.projection(tank);
        data<<i<<','<<time<<','<<q.parts<<','<<c.extent.w<<','<<q.maxInput<<','<<q.div/fields.h
            <<','<<q.over<<','<<q.under<<','<<fields.volume<<','<<probe.level<<','<<fields.mode;
        for(double f:fields.front)data<<','<<f;
        data<<','<<probe.hydro+probe.extra<<','<<probe.hydro<<','<<probe.extra<<','<<probe.dynamic
            <<','<<wall.force<<','<<wall.hydro<<','<<wall.moment<<','<<fields.top
            <<','<<q.rejected<<','<<q.collisions<<','<<q.peak<<','<<q.gpu<<','<<q.minStep<<','<<q.maxStep
            <<','<<q.imbalance<<','<<q.residualFraction<<','<<q.extraCycles
            <<','<<bound.forceError<<','<<bound.pressureError<<','<<fields.spread<<','<<q.cutTrials<<','<<q.cutUsed
            <<','<<wall.reorder<<','<<probe.lower+probe.extra<<','<<probe.upper+probe.extra
            <<','<<fields.frontCap<<','<<fields.rays50<<','<<wall.mixedMoment<<','<<wall.lowerMoment
            <<','<<wall.upperMoment<<','<<bound.momentError<<'\n';
        bodies(tank,tracks,time);
        if(frame<frames&&i==1+frame*(steps-1)/(frames-1)){
            fields.snapshot("frame-"+std::to_string(frame)+".f32",stride);
            ++frame;
        }
        if(i==steps){
            if(frame!=frames)throw std::runtime_error("Incomplete frame sequence");
            Reading r;
            r.get(tank);
            if(r.errors||std::abs(r.water-fields.volume)>1.e-8*fields.volume)
                throw std::runtime_error("Final field validation failed");
            auto summary=csv("projection.csv","h_m,residual_mps,min_weight,force_error_N,kinetic_J,max_face_mps,"
                             "final_div_per_s,g_mps2,rho_liquid_kgm3,rho_gas_kgm3,coarse_error_N,pressure_error_Pa,"
                             "moment_error_Nm");
            summary<<fields.h<<','<<bound.residual<<','<<bound.minimum<<','<<bound.forceError<<','
                   <<r.kinetic*rho/c.fluid.w<<','<<r.maxspeed<<','<<r.maxDiv/fields.h<<','
                   <<fields.g<<','<<rho<<','<<fields.air<<','<<bound.coarseError<<','<<bound.pressureError
                   <<','<<bound.momentError<<'\n';
            summary.close();
            auto profile=csv("wall.csv","y_m,mean_pressure_Pa");
            for(unsigned j=0;j<c.dim.y;++j)profile<<(j+.5)*fields.h<<','<<wall.profile[j]<<'\n';
            profile.close();
            auto level=csv("surface.csv","x_m,level_m,bed_Pa");
            for(unsigned j=0;j<c.dim.x;++j){
                double x=(j+.5)*fields.h;
                auto sample=fields.sample(x,0,pz);
                level<<x<<','<<sample.level<<','<<sample.hydro+sample.extra<<'\n';
            }
            level.close();
            fields.snapshot("fields.f32",1);
            if(audit)writeAudit(tank);
        }
        if(i==1||i==steps||i%std::max(1u,steps/40)==0){
            std::printf("%u %u\n",i,steps);
            std::fflush(stdout);
        }
    }
    data.close();tracks.close();
    return 0;
}
}

int main(int argc,char** argv)try{
    @autoreleasepool{return run({argc,argv});}
}catch(const std::exception& error){
    std::fprintf(stderr,"%s\n",error.what());
    return 1;
}
