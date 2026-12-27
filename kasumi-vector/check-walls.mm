// Metal readback test. Recompute the open graph from the sign of the mask.
// A binary16 value is an integer multiple of 2^-24. We can therefore test
// the divergence and kinetic-energy changes of the stored fields exactly.
#define KASUMI_FLUID_TEST
#include "Fluid.hpp"
#include "Chamber.hpp"
#include "SolidImport.hpp"
#include <cstdio>
#include <numeric>
#include <iostream>
#include <fstream>
using namespace solid;
namespace {
void require(bool ok,const char* text){ if(!ok)throw std::runtime_error(text); }
void finish(id<MTLCommandBuffer> cb){
    [cb commit]; [cb waitUntilCompleted];
    if(cb.status!=MTLCommandBufferStatusCompleted)
        throw std::runtime_error(cb.error?cb.error.localizedDescription.UTF8String:"Metal submission failed");
}
template<class T,int C=4> struct Read {
    id<MTLBuffer> storage;
    int w,h,d;
    Read(id<MTLBlitCommandEncoder> blit,id<MTLTexture> src)
    :w(int(src.width)),h(int(src.height)),d(int(src.depth)){
        require(src!=nil,"missing input");
        size_t row=w*C*sizeof(T);
        storage=[src.device newBufferWithLength:row*h*d options:MTLResourceStorageModeShared];
        require(storage!=nil,"readback allocation");
        [blit copyFromTexture:src sourceSlice:0 sourceLevel:0 sourceOrigin:MTLOriginMake(0,0,0)
            sourceSize:MTLSizeMake(w,h,d) toBuffer:storage destinationOffset:0
            destinationBytesPerRow:row destinationBytesPerImage:row*h];
    }
    const T* at(int i)const{return static_cast<const T*>(storage.contents)+C*i;}
    unsigned count()const{return w*h*d;}
};
using F=Read<_Float16>;
using Mask=Read<int8_t>;
using PressureField=Read<float,2>;
using Big=__int128_t;
int64_t fixed(_Float16 x){
    require(std::isfinite(float(x)),"invalid velocity");
    return int64_t(double(x)*16777216.);
}
struct Audit {
    Big div0=0,div1=0,energy0=0,energy1=0;
    double density=0,above=0,radius2=0,maximum=0,residual=0,support=0;
    double spin=0,weight=0;
    int blocked=0,closed=0;
    double ratio()const{return div0?std::sqrt(double(div1)/double(div0)):0.;}
    void check(const Mask& mask,const F& source,const F& out,const PressureField& pressure){
        int n=mask.count(),stride[3]={1,mask.w,mask.w*mask.h};
        double rel=0,rhs=0;
        for(int i=0;i<n;++i){
            auto m=mask.at(i);
            blocked+=m[3]<0;
            int pos[3]={i%mask.w,i/mask.w%mask.h,i/stride[2]};
            int dim[3]={mask.w,mask.h,mask.d};
            int64_t x=0,y=0;
            double lap=0;
            auto p=pressure.at(i);
            require(std::isfinite(p[0]) && std::isfinite(p[1]),"invalid pressure");
            for(int j=0;j<3;++j){
                int s=stride[j];
                bool open=pos[j]+1<dim[j] && m[3]>=0 && mask.at(i+s)[3]>=0;
                require((m[j]>0)==open,"incorrect conductance");
                auto u=fixed(source.at(i)[j]),v=fixed(out.at(i)[j]);
                if(!open){
                    require(u==0 && v==0,"flow crossed a solid face");
                    ++closed;
                }
                maximum=std::max(maximum,std::abs(double(out.at(i)[j])));
                energy0+=Big(u)*u;energy1+=Big(v)*v;
                x+=u;y+=v;
                if(open)lap+=double(p[0])-pressure.at(i+s)[0];
                if(pos[j]){
                    x-=fixed(source.at(i-s)[j]);y-=fixed(out.at(i-s)[j]);
                    if(mask.at(i-s)[j]>0)lap+=double(p[0])-pressure.at(i-s)[0];
                }
            }
            if(m[3]<0)require(x==0 && y==0,"divergence in solid");
            div0+=Big(x)*x;div1+=Big(y)*y;
            double b=-double(x)/16777216.;
            require(std::abs(b-p[1])<=2.e-6,"pressure load changed");
            rel+=(b-lap)*(b-lap);rhs+=b*b;
        }
        residual=std::sqrt(rel/std::max(rhs,1.e-50));
        require(div0==0?div1==0:div1<div0,"no divergence reduction");
        require(energy1<=energy0,"projection increased kinetic energy");
    }
    // Signed angular momentum proxy on resolved cell centres. Weight
    // by active smoke. Positive is rotation about the vertical axis.
    void motion(const Mask& mask,const F& flow,const F& dye){
        for(int i=0;i<int(mask.count());++i){
            if(mask.at(i)[3]<0)continue;
            double h=mask.h;
            double x=(i%mask.w+.5)/h-.75;
            double y=(i/mask.w%mask.h+.5)/h;
            double z=(i/(mask.h*mask.w)+.5)/h-.375;
            if(y<.49||y>.65||x*x+z*z>.09)continue;
            double rho=dye.at(i)[0];
            double u=.5*(float(flow.at(i)[0])+float(flow.at(i-1)[0]));
            double w=.5*(float(flow.at(i)[2])+float(flow.at(i-mask.w*mask.h)[2]));
            spin+=rho*(z*u-x*w);
            weight+=rho;
        }
    }
    void checkDye(const Mask& mask,const F& dye,bool active){
        require(mask.count()==dye.count(),"invalid dye shape");
        for(int i=0;i<int(mask.count());++i){
            auto p=dye.at(i);
            for(int j=0;j<4;++j) {
                require(float(p[j])>=0 && float(p[j])<=1,"dye bounds");
                if(mask.at(i)[3]<0)require(p[j]==0,"dye in solid");
            }
            if(active)continue;
            double q=p[0],h=double(mask.h);
            double x=(i%mask.w+.5)/h-.75;
            double y=(i/mask.w%mask.h+.5)/h;
            double z=(i/(mask.h*mask.w)+.5)/h-.375;
            density+=q;
            if(y>.58)above+=q;
            if(y>.24 && y<.50){radius2+=q*(x*x+z*z);support+=q;}
        }
    }
};

unsigned components(const Mask& m){
    std::vector<bool> seen(m.count());
    unsigned total=0;
    int dim[3]={m.w,m.h,m.d},stride[3]={1,m.w,m.w*m.h};
    std::vector<int> stack;
    for(int p=0;p<int(m.count());++p){
        if(seen[p]||m.at(p)[3]>=0)continue;
        ++total;
        stack.push_back(p);seen[p]=true;
        while(!stack.empty()){
            int i=stack.back();stack.pop_back();
            for(int k=0;k<3;++k)for(int sign:{-1,1}){
                int j=(i/stride[k])%dim[k]+sign;
                if(j<0||j>=dim[k])continue;
                int next=i+sign*stride[k];
                if(!seen[next] && m.at(next)[3]<0){
                    stack.push_back(next);seen[next]=true;
                }
            }
        }
    }
    return total;
}
Layout setup(const std::string& test){
    if(test=="bed"||test=="pack")return preset(test=="bed"?5:6).bodies;
    if(test=="fork")return preset(2).bodies;
    if(test=="vanes"||test=="mirror"){
        Body guide=initial(Kind::Mesh);
        auto src=importMesh("examples/vanes.obj");
        if(test=="mirror"){
            auto field=std::make_shared<Field>(*src);
            for(size_t j=0;j<meshVoxels;j+=meshSide)
                std::reverse(field->samples.begin()+j,field->samples.begin()+j+meshSide);
            src=field;
        }
        guide.mesh=src;
        return {guide};
    }
    Body b=initial(Kind::Ball);
    if(test=="partition"){ b.kind=Kind::Block;b.size={1.68f,.06f,.90f}; }
    else if(test=="pipe")b=initial(Kind::Tube);
    else if(test=="ring")b=initial(Kind::Ring);
    else if(test=="shelf")b=initial(Kind::Block);
    else if(test=="rod")b=initial(Kind::Cylinder);
    else if(test=="side")b.center={.56f,.40f,.22f};
    else if(test=="zero"||test=="sphere"){}
    else throw std::runtime_error("Unknown layout");
    return {b};
}
int run(int argc,char** argv){
    if(argc!=5 && argc!=6)throw std::runtime_error("Use check-walls LAYOUT HEIGHT TRACER STEPS [SNAPSHOT]");
    auto dev=MTLCreateSystemDefaultDevice();
    require(dev!=nil,"no Metal device");
    auto q=[dev newCommandQueue];
    NSError* error=nil;
    auto lib=[dev newLibraryWithURL:[NSURL fileURLWithPath:@"build/fluid.metallib"] error:&error];
    if(!lib)throw std::runtime_error(error.localizedDescription.UTF8String);
    std::string name=argv[1];
    int n=std::stoi(argv[2]),tracer=std::stoi(argv[3]),steps=std::stoi(argv[4]);
    require(steps>0,"steps required");
    auto layout=setup(name);
    Fluid f(dev,lib,n,tracer,Pressure::Live,false,-.5f);
    auto setupBuffer=[q commandBuffer];
    f.reset(setupBuffer);f.place(setupBuffer,layout);finish(setupBuffer);
    std::vector<double> times;
    int rate=n>=192?120:60;
    std::puts("case,height,tracer,tick,gpu_ms,speed,divergence_ratio,pressure_residual,energy_ratio,solid_cells,closed_faces,dye,above_058,radial_rms,spin_y,band_dye");
    for(int i=1;i<=steps;++i)@autoreleasepool{
        auto cb=[q commandBuffer];
        f.step(cb,float(i-1)/rate,1.f/rate,0,0,name=="zero"?0.f:1.f,0);
        finish(cb);
        double ms=1000*(cb.GPUEndTime-cb.GPUStartTime);
        if(i>=20)times.push_back(ms);
        if(i!=1 && i%30!=0 && i!=steps)continue;
        auto read=[q commandBuffer];auto b=[read blitCommandEncoder];
        F src(b,f.predicted()),out(b,f.projected()),dye(b,f.activeDye());
        Mask mask(b,f.wallMask());
        PressureField pressure(b,f.wallPressure());
        F passive(b,f.volume());
        Mask t(b,tracer?f.tracerMask():f.wallMask());
        [b endEncoding];finish(read);
        if(argc==6 && i==steps){
            // Little-endian masks, half velocity (before/after), float pressure/RHS.
            std::ofstream file(argv[5],std::ios::binary);
            file.write("KASWALL1",8);
            uint32_t shape[]={unsigned(mask.w),unsigned(mask.h),unsigned(mask.d),unsigned(i),1,0};
            file.write(reinterpret_cast<const char*>(shape),sizeof(shape));
            for(id<MTLBuffer> buf in @[mask.storage,src.storage,out.storage,pressure.storage])
                file.write(static_cast<const char*>(buf.contents),buf.length);
            file.close();require(bool(file),"snapshot write");
        }
        Audit a;
        a.check(mask,src,out,pressure);
        a.motion(mask,out,dye);
        if(i==1&&(name=="bed"||name=="pack")){
            unsigned grains=components(mask);
            std::fprintf(stderr,"%s separate solid groups on the pressure grid: %u\n",name.c_str(),grains);
            require(grains==layout[0].count(),"array has merged or missing solids");
            if(n==128 && name=="pack"){
                // FoldedWall.exact_core, after subtracting 24 cells in y.
                auto inside=[](int j){return j%4==1 || j%4==2;};
                for(int j=0;j<int(mask.count());++j){
                    int x=j%mask.w,y=j/mask.w%mask.h,z=j/(mask.w*mask.h);
                    bool expected=y>=24&&y<120&&inside(x)&&inside(y)&&inside(z);
                    require((mask.at(j)[3]<0)==expected,"voxel differs from exact ball array");
                }
                require(a.blocked==221184,"solid volume mismatch");
            }
        }
        a.checkDye(mask,dye,true);a.checkDye(t,passive,false);
        require(a.blocked>0 && a.closed>0,"no solid cells");
        if(name=="partition")require(a.above==0,"dye beyond sealed partition");
        if(name=="zero")require(a.maximum==0 && a.density==0,"unforced tank not at rest");
        else require(a.density>0,"heater has no smoke");
        std::printf("%s,%d,%d,%d,%.6f,%.8g,%.8g,%.8g,%.8g,%d,%d,%.9g,%.9g,%.9g,%.9g,%.9g\n",
            name.c_str(),n,tracer,i,ms,a.maximum,a.ratio(),a.residual,
            a.energy0?double(a.energy1)/double(a.energy0):0.,a.blocked,a.closed,
            a.density,a.above,a.support?std::sqrt(a.radius2/a.support):0.,a.weight?a.spin/a.weight:0.,a.weight);
    }
    if(!times.empty()){
        std::sort(times.begin(),times.end());
        std::fprintf(stderr,"%s GPU step n=%d median %.4f p95 %.4f ms (%zu samples)\n",
            name.c_str(),n,times[times.size()/2],times[times.size()*95/100],times.size());
    }
    return 0;
}
}
int main(int argc,char** argv)try{
    @autoreleasepool{return run(argc,argv);}
}catch(const std::exception& e){
    std::fprintf(stderr,"check-walls: %s\n",e.what());return 1;
}
