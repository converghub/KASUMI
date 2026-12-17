// Standalone checks for the simulation. No copy is requested by the live renderer.
#define KASUMI_FLUID_TEST
#include "Fluid.hpp"
#include <cmath>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>

namespace {
void require(bool ok, const char* message){
    if(!ok)throw std::runtime_error(message);
}
template<class T> struct Readback {
    id<MTLBuffer> buffer;
    int w,h,d;
    Readback(id<MTLBlitCommandEncoder> blit,id<MTLTexture> src)
    : w((int)src.width),h((int)src.height),d((int)src.depth) {
        const size_t stride=4*sizeof(T);
        require(stride==8,"texel");
        buffer=[src.device newBufferWithLength:stride*w*h*d options:MTLResourceStorageModeShared];
        require(buffer!=nil,"readback");
        [blit copyFromTexture:src sourceSlice:0 sourceLevel:0 sourceOrigin:MTLOriginMake(0,0,0)
                    sourceSize:MTLSizeMake(w,h,d) toBuffer:buffer destinationOffset:0
                 destinationBytesPerRow:w*stride destinationBytesPerImage:w*h*stride];
    }
    const T* at(int x,int y,int z)const {
        return static_cast<const T*>(buffer.contents)+4*((z*h+y)*w+x);
    }
};
using Field=Readback<_Float16>;
double divergence(const Field& v,double* vmax=nullptr){
    double ss=0,m=0.;
    for(int z=0;z<v.d;z++)for(int y=0;y<v.h;y++)for(int x=0;x<v.w;x++){
        const auto a=v.at(x,y,z);
        const double u=a[0],j=a[1],k=a[2];
        require(std::isfinite(u+j+k),"non-finite speed");
        require((x!=v.w-1||u==0.)&&(y!=v.h-1||j==0.)&&(z!=v.d-1||k==0.),"wall flux");
        const double dv=u+j+k-(x?v.at(x-1,y,z)[0]:0.)-(y?v.at(x,y-1,z)[1]:0.)-(z?v.at(x,y,z-1)[2]:0.);
        ss+=dv*dv;
        m=std::max(m,std::sqrt(u*u+j*j+k*k));
    }
    if(vmax)*vmax=m;
    return std::sqrt(ss);
}
struct Coarse {
    id<MTLBuffer> buffer;
    int w,h,d;
    Coarse(id<MTLBlitCommandEncoder> b,id<MTLTexture> p):w(int(p.width)),h(int(p.height)),d(int(p.depth)){
        buffer=[p.device newBufferWithLength:8*w*h*d options:MTLResourceStorageModeShared];
        require(buffer!=nil,"coarse readback");
        [b copyFromTexture:p sourceSlice:0 sourceLevel:0 sourceOrigin:MTLOriginMake(0,0,0)
            sourceSize:MTLSizeMake(w,h,d) toBuffer:buffer destinationOffset:0
            destinationBytesPerRow:w*8 destinationBytesPerImage:w*h*8];
    }
    double residual()const{
        const float* v=static_cast<float*>(buffer.contents);
        double rr=0,bb=0;
        for(int z=0;z<d;z++)for(int y=0;y<h;y++)for(int x=0;x<w;x++){
            auto q=v+2*((z*h+y)*w+x);
            const double value=q[0];
            double lap=0;
            if(x)lap+=value-q[-2];
            if(y)lap+=value-q[-2*w];
            if(z)lap+=value-q[-2*w*h];
            if(x+1<w)lap+=value-q[2];
            if(y+1<h)lap+=value-q[2*w];
            if(z+1<d)lap+=value-q[2*w*h];
            double r=q[1]-lap;
            rr+=r*r;bb+=double(q[1])*q[1];
        }
        return std::sqrt(rr/std::max(bb,1.e-20));
    }
};
void snapshot(const Field& f,const std::string& path,bool unforced,bool injecting){
    double density=0,ymean=0,high=0,peak=0,heat=0,maxA=0;
    std::ofstream out;
    if(!path.empty()){
        out.open(path,std::ios::binary);
        require(bool(out),"snapshot file");
        out<<"P6\n"<<f.w<<' '<<f.h<<"\n255\n";
    }
    for(int y=f.h-1;y>=0;y--)for(int x=0;x<f.w;x++){
        double column=0,t=0;
        for(int z=0;z<f.d;z++){
            auto a=f.at(x,y,z);
            for(int k=0;k<4;k++){
                require(a[k]>=0&&a[k]<=1,"transported fields out of range");
                if(unforced)require(a[k]==0.,"unforced tank contains dye or vorticity");
            }
            double h=(y+.5)/f.h;
            if(a[0]>.06f)high=std::max(high,h);
            density+=a[0];
            ymean+=a[0]*h;
            column+=a[0];
            t+=a[0]*a[1];
            peak=std::max(peak,double(a[0]));
            heat=std::max(heat,double(a[1]));
            maxA=std::max(maxA,double(a[3]));
        }
        if(!path.empty()){
            const double value=std::sqrt(1.-std::exp(-19.*column/f.h));
            const double warm=t/std::max(column,1.e-5);
            out.put(char(255*value*(.6+.4*warm)));
            out.put(char(255*value*(.87-.2*warm)));
            out.put(char(255*value*(1.-.78*warm)));
        }
    }
    if(injecting)require(density>0.,"no smoke in a driven tank");
    std::printf(",%.7g,%.4f,%.4f,%.4f,%.4f,%.4f\n",
        density/(f.w*f.h*f.d),ymean/std::max(density,1.e-8),high,peak,heat,maxA);
    std::fflush(stdout);
}
int test(int argc,char**argv){
    if(argc<4)throw std::runtime_error("fluid-test fluid.metallib height steps [still|move|off|zero] [existing-output-directory-or-empty] [passive-tracer-height] [solver] [detail]");
    int n=std::stoi(argv[2]),count=std::stoi(argv[3]);
    require(count>0,"test needs at least one step");
    std::string method=argc>4?argv[4]:"still";
    require(method=="move"||method=="off"||method=="still"||method=="zero","unknown mode");
    auto device=MTLCreateSystemDefaultDevice();
    require(device!=nil,"Metal GPU unavailable");
    auto queue=[device newCommandQueue];
    NSError* error=nil;
    auto lib=[device newLibraryWithURL:[NSURL fileURLWithPath:[NSString stringWithUTF8String:argv[1]]] error:&error];
    if(!lib)throw std::runtime_error(error.localizedDescription.UTF8String);
    int tracer=argc>6?std::stoi(argv[6]):0;
    auto policy=argc>7?parsePressure(argv[7]):Pressure::Live;
    float detail=argc>8?std::stof(argv[8]):0.f;
    Fluid fluid(device,lib,n,tracer,policy,false,detail);
    // Count single solver steps, not movie frames. Keep pulse and shutoff
    // timings in seconds when the offline grids take two steps per frame.
    const int stepsPerFrame=n>=192?2:1;
    const int hz=60*stepsPerFrame;
    auto v=fluid.volume(),p=fluid.coarsePressure();
    auto vel=fluid.projected();
    require(vel.width==NSUInteger(3*n/2) && vel.height==NSUInteger(n) && vel.depth==NSUInteger(3*n/4),"unexpected velocity grid");
    const NSUInteger h=NSUInteger(tracer?tracer:n);
    require(v.width==3*h/2 && v.height==h && v.depth==3*h/4,"unexpected fine grid");
    const NSUInteger bottom=(n==64||n==128||n==256)?8:12;
    require(p.width==3*bottom/2 && p.height==bottom && p.depth==3*bottom/4,"unexpected coarse grid");
    std::fprintf(stderr,"grid %zux%zux%zu, bottom %zux%zux%zu, %d Hz\n",
        size_t(v.width),size_t(v.height),size_t(v.depth),size_t(p.width),size_t(p.height),size_t(p.depth),hz);
    std::vector<double> times;
    std::printf("step,time_s,ms,peak_velocity,divergence_ratio,coarse_rel,density,center_y,top_006,rmax,gmax,amax\n");
    for(int i=1;i<=count;i++)@autoreleasepool{
        auto cb=[queue commandBuffer];
        if(i==1)fluid.reset(cb);
        const float t=(i-1)/float(hz);
        bool move=method=="move";
        float x=move?.39f*std::sin(1.4f*t):0.f;
        float z=move?.16f*std::sin(2.7f*t):0.f;
        float heat=method=="zero"||(method=="off"&&i>210*stepsPerFrame)?0.f:1.f;
        float puff=move && i%(240*stepsPerFrame)<16*stepsPerFrame ? 1.f : 0.f;
        fluid.step(cb,t,1.f/hz,x,z,heat,puff);
        const bool inspect=i==1||i%30==0||i==count;
        [cb commit];[cb waitUntilCompleted];
        require(cb.status==MTLCommandBufferStatusCompleted,"step failed");
        double elapsed=1000.*(cb.GPUEndTime-cb.GPUStartTime);
        if(i>=20)times.push_back(elapsed);
        if(!inspect)continue;
        auto copy=[queue commandBuffer];
        auto blit=[copy blitCommandEncoder];
        Field predicted(blit,fluid.predicted()),projected(blit,fluid.projected()),vol(blit,fluid.volume());
        Coarse pressure(blit,fluid.coarsePressure());
        [blit endEncoding];
        [copy commit];[copy waitUntilCompleted];
        require(copy.status==MTLCommandBufferStatusCompleted,"readback failed");
        double speed=0,initial=divergence(predicted),final=divergence(projected,&speed);
        double ratio=final/std::max(initial,1.e-12),r=pressure.residual();
        std::printf("%d,%.4f,%.4f,%.4f,%.5f,%.6g",i,i/double(hz),elapsed,speed,ratio,r);
        std::string file=argc>5 && *argv[5]?std::string(argv[5])+"/"+std::to_string(i)+".ppm":"";
        snapshot(vol,file,method=="zero",heat>0.f||puff>0.f);
        require(r<=1.001,"coarse iteration increased the defect");
        require(r<=1.e-3,"coarse true residual missed target");
        require(ratio<1.,"pressure projection increased divergence");
        if(method=="zero")require(speed==0.,"unforced tank must stay at rest");
    }
    if(policy!=Pressure::Live){
        auto history=fluid.samples();
        require(history.size()==size_t(2*count),"missing pressure samples");
        for(auto row:history){
            require(row.passed && row.relative<=1.e-3f && std::abs(row.projected)<=plumeTolerance,
                    "coarse goal or true residual failed");
            if(policy==Pressure::Norm)require(row.relative<=plumeTolerance,"norm target missed");
        }
    }
    if(times.size()){
        std::sort(times.begin(),times.end());
        std::fprintf(stderr,"%s h=%d samples=%zu median=%.4f p95=%.4f mean=%.4f ms GPU per step\n",
            device.name.UTF8String,n,times.size(),times[times.size()/2],times[times.size()*95/100],
            std::accumulate(times.begin(),times.end(),0.)/times.size());
    }
    return 0;
}
}
int main(int argc,char** argv)try{
    @autoreleasepool{return test(argc,argv);}
}catch(const std::exception& e){
    std::fprintf(stderr,"%s\n",e.what());return 1;
}
