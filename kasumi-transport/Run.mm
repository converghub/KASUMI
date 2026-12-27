#include "Transport.hpp"
#include <cstdio>
#include <string>
#include <chrono>

namespace {
void verify(id<MTLCommandBuffer> cb){
    [cb waitUntilCompleted];
    if(cb.status!=MTLCommandBufferStatusCompleted)
        throw std::runtime_error(cb.error?cb.error.localizedDescription.UTF8String:"GPU completion failed");
}
struct Reading {
    double water=0,kinetic=0,defect=0,load=0,maxspeed=0,maxDiv=0,cfl=0,peakWater=0;
    double slip=0,impact=0,depth=0,spin=0,maxGrain=0,move=0;
    size_t pairs=0,wall=0;
    unsigned errors=0,parts=0;
    double maxInput=0;
    void get(const Tank& tank){
        const auto& c=tank.params();
        auto d=c.dim;
        auto v=static_cast<const float4*>(tank.flow().contents);
        auto u=static_cast<const float4*>(tank.star().contents);
        auto w=static_cast<const float4*>(tank.masks().contents);
        auto g=static_cast<const Grain*>(tank.bodies().contents);
        auto out=static_cast<const float4*>(tank.ledger().contents);
        auto contact=static_cast<const float4*>(tank.contactsLog().contents);
        errors=*static_cast<const uint32_t*>(tank.status().contents);
        double h=c.fluid.x;
        unsigned s[3]={1,d.x,d.x*d.y};
        for(unsigned z=0;z<d.z;++z)for(unsigned y=0;y<d.y;++y)for(unsigned x=0;x<d.x;++x){
            unsigned pos[3]={x,y,z},i=x+d.x*(y+d.y*z);
            if(!std::isfinite(v[i].w)||v[i].w<0||v[i].w>1)throw std::runtime_error("Bad water fraction");
            water+=v[i].w;
            double a=0,b=0,q=0;
            for(int k=0;k<3;++k){
                double f=v[i][k],t=u[i][k];
                if(!std::isfinite(f)||!std::isfinite(t))throw std::runtime_error("Nonfinite velocity");
                if(pos[k]+1==d[k]&&(f!=0||t!=0))throw std::runtime_error("Boundary leak");
                maxspeed=std::max(maxspeed,std::abs(f));
                if(v[i].w>.5f)peakWater=std::max(peakWater,std::abs(f));
                if(w[i][k]>0)kinetic+=f*f/w[i][k];
                double low=pos[k]?double(v[i-s[k]][k]):0;
                a+=f-low;b+=t-(pos[k]?double(u[i-s[k]][k]):0);
                q+=std::max(0.,f)-std::min(0.,low);
            }
            defect+=a*a; load+=b*b;
            maxDiv=std::max(maxDiv,std::abs(a));
            cfl=std::max(cfl,q*c.extent.w/h);
        }
        water*=h*h*h;kinetic*=.5*c.fluid.w*h*h*h;
        for(unsigned i=0;i<d.w;++i){
            auto grain=g[i];
            if(!std::isfinite(simd_length(grain.u.xyz)+simd_length(grain.x.xyz)+
               simd_length(grain.n.xyz)+simd_length(grain.ell.xyz)))throw std::runtime_error("Nonfinite grain");
            maxGrain=std::max(maxGrain,double(simd_length(grain.u.xyz)));
            spin=std::max(spin,double(simd_length(grain.ell.xyz)));
            move+=simd_length(grain.u.xyz);
            slip+=out[i].x;impact+=out[i].w;
            depth=std::max(depth,double(contact[i].y));
            pairs+=size_t(contact[i].x);
            wall+=size_t(contact[i].z);
            if(contact[i].w!=0)errors|=64;
        }
        if(pairs%2)throw std::runtime_error("Unpaired contact");
        if(d.w)move/=d.w;
    }
    void row(int tick,double ms)const{
        printf("%d,%.6f,%.10g,%.9g,%.6g,%.6g,%.7g,%.7g,%.7g,%.6g,%.6g,%.6g,%.6g,%zu,%zu,%.6g,%.7g,%.7g,%u,%u,%.8g\n",
            tick,ms,water,kinetic,std::sqrt(defect),std::sqrt(defect/std::max(1.e-30,load)),
            maxDiv,maxspeed,peakWater,cfl,move,maxGrain,spin,pairs/2,wall,depth,slip,impact,errors,parts,maxInput);
        fflush(stdout);
    }
};
int run(int argc,char** argv){
    Settings s;
    int steps=20,interval=5;
    double limit=.88;
    for(int j=1;j<argc;++j){
        std::string a=argv[j];
        if(a=="--flat"){s.water.y=0;continue;}
        if(a=="--empty"){s.layers={0,0,0,0};continue;}
        if(a=="--million"){s.side=384;s.layers={200,25,200,0};continue;}
        if(a=="--grid" && j+3<argc){
            for(int k=0;k<3;++k)s.layers[k]=std::stoul(argv[++j]);
            continue;
        }
        if(++j>=argc)throw std::invalid_argument("Missing argument");
        std::string value=argv[j];
        if(a=="--cycles")s.cycles=std::stoi(value);
        else if(a=="--limit")limit=std::stod(value);
        else if(a=="--sub")s.contactsPerStep=std::stoi(value);
        else if(a=="--beta")s.law.w=std::stof(value);
        else if(a=="--a")s.material.x=std::stof(value);
        else if(a=="--c")s.material.y=std::stof(value);
        else if(a=="--friction")s.law.y=std::stof(value);
        else if(a=="--n")s.side=std::stoul(value);
        else if(a=="--lift")s.lift=std::stof(value);
        else if(a=="--theta")s.theta=std::stof(value);
        else if(a=="--density")s.material.z=std::stof(value);
        else if(a=="--dt")s.box.w=std::stof(value);
        else if(a=="--air")s.air=std::stof(value);
        else if(a=="--steps")steps=std::stoi(value);
        else if(a=="--every")interval=std::stoi(value);
        else throw std::invalid_argument("Unknown option "+a);
    }
    if(!(limit>0 && limit<=1) || steps<=0 || interval<=0)throw std::invalid_argument("Steps and observation interval must be positive");
    auto d=MTLCreateSystemDefaultDevice();
    if(!d)throw std::runtime_error("No Metal device");
    auto q=[d newCommandQueue];
    auto path=[NSProcessInfo.processInfo.arguments.firstObject.stringByDeletingLastPathComponent
        stringByAppendingPathComponent:@"transport.metallib"];
    NSError* error=nil;
    auto lib=[d newLibraryWithURL:[NSURL fileURLWithPath:path] error:&error];
    if(!lib)throw std::runtime_error(error.localizedDescription.UTF8String);
    Tank tank(d,lib,s);
    fprintf(stderr,"%s, %u cells, %u grains, %d cycles, dt %.9g, tank buffers %.1f MiB\n",
        d.name.UTF8String,s.side*s.side/4*s.side,s.count(),s.cycles,s.box.w,tank.buffers()/1048576.);
    puts("step,gpu_ms,water_m3,kinetic_J,div_L2,relative_div,max_div,max_face,wet_face,cfl,mean_body,max_body,max_specific_L,pairs,walls,overlap_m,floor_J,impulse_Ns,flags,substeps,max_input_cfl");
    std::vector<double> ms;
    auto start=std::chrono::steady_clock::now();
    float peakOverlap=0.f;
    uint64_t observed=0;
    unsigned substeps=0;
    double maxCfl=0,rate=0;
    for(int i=1;i<=steps;++i)@autoreleasepool{
        double left=s.box.w,gpu=0;
        for(unsigned split=0;left>1.e-12;++split){
            double demand=left*rate/limit;
            if(!(demand>=0 && demand<=256) || split>=256)throw std::runtime_error("Required time step too small");
            float dt=float(left/std::max(1.,std::ceil(demand)));
            maxCfl=std::max(maxCfl,double(dt)*rate);
            auto cb=[q commandBuffer];
            tank.step(cb,dt);[cb commit];verify(cb);
            gpu+=1000*(cb.GPUEndTime-cb.GPUStartTime);
            left-=dt;++substeps;
            auto words=static_cast<const uint32_t*>(tank.status().contents);
            rate=std::bit_cast<float>(words[4]);
            peakOverlap=std::max(peakOverlap,std::bit_cast<float>(words[1]));
            observed+=words[2]/2;
            if(words[0])break;
        }
        if(i>std::min(steps-1,10))ms.push_back(gpu);
        if(i==1||i%interval==0||i==steps||*static_cast<uint32_t*>(tank.status().contents)){
            Reading r;r.get(tank);r.depth=peakOverlap;r.parts=substeps;r.maxInput=maxCfl;
            r.row(i,gpu);peakOverlap=0.f;maxCfl=0;substeps=0;
            if(r.errors)throw std::runtime_error("Step failed a numerical check");
        }
    }
    fprintf(stderr,"%llu contacts sampled over all rigid substeps\n",(unsigned long long)observed);
    std::sort(ms.begin(),ms.end());
    fprintf(stderr,"%.3fs elapsed, GPU step median %.4f ms p95 %.4f ms (%zu samples)\n",
        std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count(),
        ms[ms.size()/2],ms[ms.size()*95/100],ms.size());
    return 0;
}
}
int main(int argc,char** argv)try{
    @autoreleasepool{return run(argc,argv);}
}catch(const std::exception& e){
    fprintf(stderr,"transport: %s\n",e.what());
    return 1;
}
