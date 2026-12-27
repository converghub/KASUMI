#include "Advance.hpp"
#include "Reading.hpp"
#include <cstdio>
#include <numbers>

// For any stratification the exact answer with this velocity is zero.
// The prescribed vertical velocity can be integrated as a pressure
// gradient layer by layer, independently of the horizontal coordinates.
namespace {
void require(bool ok,const char* what){if(!ok)throw std::runtime_error(what);}

void sheet(Tank& tank,unsigned mask){
    tank.initialize();
    auto& c=tank.params();
    auto star=static_cast<float4*>(tank.star().contents);
    auto weight=static_cast<float4*>(tank.masks().contents);
    auto liquid=[&](unsigned y){return (mask>>y)&1u;};
    auto rho=[&](unsigned y){return liquid(y)?1.f:c.fluid.z;};
    auto d=c.dim;
    for(unsigned z=0;z<d.z;++z)for(unsigned y=0;y<d.y;++y)for(unsigned x=0;x<d.x;++x){
        auto i=x+d.x*(y+d.y*z);
        float v=y+1<d.y ? float(std::sin(std::numbers::pi*(y+1)/d.y)):0.f;
        star[i]={0.f,v,0.f,float(liquid(y))};
        weight[i]={x+1<d.x ? 1.f/rho(y):0.f,y+1<d.y ? 2.f/(rho(y)+rho(y+1)):0.f,
                   z+1<d.z ? 1.f/rho(y):0.f,0.f};
    }
}

void check(){
    auto dev=MTLCreateSystemDefaultDevice();
    auto queue=[dev newCommandQueue];
    auto path=[NSProcessInfo.processInfo.arguments.firstObject.stringByDeletingLastPathComponent
        stringByAppendingPathComponent:@"transport.metallib"];
    NSError* error=nil;
    auto lib=[dev newLibraryWithURL:[NSURL fileURLWithPath:path] error:&error];
    if(!lib)throw std::runtime_error(error.localizedDescription.UTF8String);
    Settings s;
    s.layers={0,0,0,0};
    s.side=32;
    s.initialCycles=4;
    Tank tank(dev,lib,s);
    int failures=0;
    std::puts("layers,before4_relative,after_relative,after_max,after_speed,cycles,extra,volume,limit_fraction");
    for(unsigned i=0;i<256;++i)@autoreleasepool{
        unsigned mask=i^51;
        sheet(tank,mask);
        auto cb=[queue commandBuffer];
        tank.projectStar(cb,1.f);
        complete(cb);
        Reading first;first.get(tank);
        Interval report;
        try{
            finishProjection(tank,queue,report);
        }catch(const std::exception& ex){
            std::fprintf(stderr,"mask %u: %s\n",mask,ex.what());
            ++failures;
            continue;
        }
        Reading done;done.get(tank);
        double old=std::sqrt(first.defect/first.load),now=std::sqrt(done.defect/done.load);
        std::printf("%u,%.8g,%.8g,%.8g,%.8g,%d,%u,%.8g,%.8g\n",
            mask,old,now,done.maxDiv,done.maxspeed,tank.projectionCycles(),report.extraCycles,
            report.imbalance,report.residualFraction);
        require(done.load==first.load && done.water==first.water, "Pressure retry modified star or mass");
        if(mask==51)require(old>15 && report.extraCycles,"Missing original amplification");
        require(now<.002 && done.maxspeed<.002 && report.residualFraction<=1 && report.imbalance<=s.volumeLimit,
            "Manufactured solution failed");
    }
    std::fprintf(stderr,"256 stratifications, %d pressure failures\n",failures);
    require(failures==0,"Nonconvergence");
    s.maxCycles=4;
    Tank cap(dev,lib,s);
    sheet(cap,51);
    auto cb=[queue commandBuffer];
    cap.projectStar(cb,1.f);
    complete(cb);
    Interval report;
    try{
        finishProjection(cap,queue,report);
    }catch(const std::runtime_error& ex){
        require(std::string(ex.what()).find("MAC projection failed")!=std::string::npos,"Wrong rejection path");
        std::fprintf(stderr,"Expected rejection confirmed: %s\n",ex.what());
        return;
    }
    throw std::runtime_error("Nonconvergent solve passed");
}
}
int main()try{
    @autoreleasepool{check();}
    return 0;
}catch(const std::exception& ex){
    std::fprintf(stderr,"%s\n",ex.what());
    return 1;
}
