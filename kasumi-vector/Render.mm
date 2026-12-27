#include "Render.hpp"
#import <QuartzCore/CAMediaTiming.h>
#include "Fluid.hpp"
#include <simd/simd.h>
#include <array>
#include <cmath>
#include <stdexcept>

namespace {
using Tex = id<MTLTexture>;
using PSO = id<MTLComputePipelineState>;
struct Uniform {
    simd_float4 frame;    // seconds, heat X, heat Z, strength
    simd_float4 camera;   // turntable, pitch, zoom, focus X
    simd_float4 config;   // focus height, quality, exposure, transient injection
    simd_float4 extent;   // active ray grid, native output size
    simd_float4 objects;  // active, selected index plus one, reserved
};

id<MTLLibrary> library(id<MTLDevice> d, NSString* dir, NSString* file){
    NSError *err=nil;
    auto lib=[d newLibraryWithURL:[NSURL fileURLWithPath:[dir stringByAppendingPathComponent:file]] error:&err];
    if(!lib)throw std::runtime_error(err.localizedDescription.UTF8String);
    return lib;
}
void checkStatus(id<MTLCommandBuffer> cb) {
    if(cb.status==MTLCommandBufferStatusError)
        throw std::runtime_error(cb.error.localizedDescription.UTF8String);
}
float smooth(float lo,float hi,float t){
    t=std::clamp((t-lo)/(hi-lo),0.f,1.f);return t*t*(3-2*t);
}
float bump(float t,float start,float rise,float hold,float end) {
    return smooth(start,rise,t)*(1-smooth(hold,end,t));
}
}

struct Scene::State {
    id<MTLDevice> device;
    id<MTLCommandQueue> queue;
    id<MTLCommandBuffer> last=nil,older=nil;
    Fluid fluid;
    solid::Layout bodies;
    bool changed=false;
    PSO pickBody,derive,light,scatter,ray,down,finish,noisePS,blocks,expand,integrate,compose;
    Tex medium,direct,field,mask,flags,noise,hdr=nil,radiance=nil,reflection=nil,refraction=nil;
    const int substeps;
    std::array<Tex,5> bloom;
    long long tick=0;
    double carry=0,deadline=0;
    float injection=0, sx=0,sz=0, strength=1,autoSpin=0;
    bool clear=true;
    State(id<MTLDevice> dev,NSString *res,int n,int tracer,Pressure mode,bool dump,float detail):
        device(dev),queue([dev newCommandQueue]),
        fluid(dev,library(dev,res,@"fluid.metallib"),n,tracer,mode,dump,detail,res.UTF8String),substeps(n>=192?2:1) {
        if(!queue)throw std::runtime_error("No Metal command queue");
        auto lib=library(dev,res,@"optics.metallib");
        auto pipeline=[&](NSString *name){
            auto f=[lib newFunctionWithName:name];
            if(!f)throw std::runtime_error(name.UTF8String);
            NSError* e=nil;
            auto p=[dev newComputePipelineStateWithFunction:f error:&e];
            if(!p)throw std::runtime_error(e.localizedDescription.UTF8String);
            return p;
        };
        pickBody=pipeline(@"pickBody");
        derive=pipeline(@"buildMedium");light=pipeline(@"illuminate");scatter=pipeline(@"bounce");
        blocks=pipeline(@"markBricks");expand=pipeline(@"growBricks");ray=pipeline(@"photograph");
        integrate=pipeline(@"liveVolume");compose=pipeline(@"liveGlass");
        down=pipeline(@"reduceBloom"); finish=pipeline(@"develop");noisePS=pipeline(@"makeNoise");
        Tex v=fluid.volume();
        medium=texture(v.width,v.height,v.depth);
        direct=texture(v.width,v.height,v.depth);
        field=texture(v.width,v.height,v.depth);
        mask=texture(v.width/4,v.height/4,v.depth/4,MTLPixelFormatR8Unorm);
        flags=texture(v.width/4,v.height/4,v.depth/4,MTLPixelFormatR8Unorm);
        noise=texture(64,64,64,MTLPixelFormatRGBA8Unorm);
        auto cb=[queue commandBuffer];
        auto e=[cb computeCommandEncoder];
        [e setComputePipelineState:noisePS]; [e setTexture:noise atIndex:0];
        dispatch(e,noise);[e endEncoding];[cb commit];last=cb;
    }
    Tex texture(NSUInteger x,NSUInteger y,NSUInteger z=1,MTLPixelFormat fmt=MTLPixelFormatRGBA16Float){
        auto d=[MTLTextureDescriptor new];d.pixelFormat=fmt;
        d.textureType=z>1?MTLTextureType3D:MTLTextureType2D;
        d.width=x;d.height=y;d.depth=z;d.usage=MTLTextureUsageShaderRead|MTLTextureUsageShaderWrite;
        d.storageMode=MTLStorageModePrivate;
        Tex t=[device newTextureWithDescriptor:d];
        if(!t)throw std::runtime_error("Cannot allocate rendering surface");
        return t;
    }
    static void dispatch(id<MTLComputeCommandEncoder> e,Tex dst){
        [e dispatchThreads:MTLSizeMake(dst.width,dst.height,dst.depth)
            threadsPerThreadgroup:dst.depth>1?MTLSizeMake(8,4,4):MTLSizeMake(16,8,1)];
    }
    void size(Tex dst,bool live){
        if(live){
            // Allocate for the widest view. Zoom only changes dispatch size.
            const auto x=std::min<NSUInteger>(dst.width,1920);
            const auto y=std::min<NSUInteger>(dst.height,1080);
            if(radiance.width!=x || radiance.height!=y){
                radiance=texture(x,y);reflection=texture(x,y);
                refraction=texture(x,y,1,MTLPixelFormatRG16Float);
            }
        }
        if(hdr.width==dst.width&&hdr.height==dst.height)return;
        auto w=dst.width,h=dst.height;hdr=texture(w,h);
        for(auto& level:bloom){
            w=std::max<NSUInteger>(1,(w+1)/2);h=std::max<NSUInteger>(1,(h+1)/2);
            level=texture(w,h);
        }
    }
    void evolve(Scene& a,id<MTLCommandBuffer> cb,int count){
        if(clear){fluid.reset(cb);clear=false;}
        if(changed){fluid.place(cb,bodies);changed=false;}
        for(int i=0;i<count;i++){
            float t=float(tick/60.0);
            if(a.automatic){
                // Move the heater through a smooth, closed 20 s score.
                float ph=t*.31415926536f;
                a.x=-.202f*std::cos(ph-.60f)+.086f*std::sin(ph*3-1.33f);
                a.z=.088f*std::sin(ph*2-1.85f);
                a.heat=.88f+.19f*std::sin(ph*3-.72f)+.15f*std::cos(ph*5-.2f);
            }
            float envelope=0;
            if(a.automatic){
                float s=std::fmod(t,20.f);
                for(float k:{0.f,3.5f,8.5f,14.5f,18.5f})
                    envelope=std::max(envelope,bump(s,k-.08f,k+.10f,k+.34f,k+.85f));
            }
            float turn=a.automatic?.108f*std::sin(.27f*t-.6f):0.f;
            if(tick==0){sx=a.x;sz=a.z;strength=a.heat;autoSpin=turn;}
            autoSpin+=(turn-autoSpin)*.06f;
            const float dx=(a.x-sx)*.125f, dz=(a.z-sz)*.125f, dh=(a.heat-strength)*.105f;
            const float dt=1.f/(60*substeps);
            for(int j=0;j<substeps;++j){
                float f=float(j+1)/substeps;
                fluid.step(cb,t+dt*j,dt,sx+dx*f,sz+dz*f,strength+dh*f,std::max(injection,envelope));
            }
            sx+=dx;sz+=dz;strength+=dh;
            injection=std::max(0.f,injection-.025f);
            ++tick;
        }
    }
    Uniform params(Scene& a){
        float t=tick/60.f;
        float spin=a.yaw+autoSpin;
        float tilt=a.pitch+.105f, zoom=a.zoom;
        float focus=.397f,dx=0;
        if(a.cinema||a.liveCamera){
            float s=std::clamp(t-float(a.cameraStart),0.f,20.f);
            float turn=spin,angle=tilt,normalFocus=focus;
            float close=bump(s,3.2f,8.9f,10.35f,17.2f);
            spin=.396f-.79f*smooth(.3f,13.1f,s)+.60f*smooth(12.6f,21.4f,s);
            tilt=.222f+.035f*std::cos(s*.344f)+.13f*close;
            zoom=(.884f+.078f*std::sin(s*.145f)+1.85f*close)*(a.cinema?a.zoom:1.f);
            focus+=close*(-.217f+.44f*smooth(8.7f,14.35f,s));
            dx=.9f*sx*close;
            if(a.liveCamera){
                float mix=bump(s,0.f,1.65f,18.35f,20.f);
                spin=std::lerp(turn,spin,mix);
                tilt=std::lerp(angle,tilt,mix);
                zoom=std::lerp(.896f*a.zoom,zoom,mix);
                focus=std::lerp(normalFocus,focus,mix);
                dx*=mix;
                if(s>=20.f)a.stopCamera();
            }
        }else zoom*=.896f;
        return {{t,sx,sz,strength},{spin,tilt,zoom,dx},{focus,(float)a.quality,a.exposure,injection},{},
                {fluid.geometry()?1.f:0.f,float(a.selected+1),0,0}};
    }
    void capture(Scene& a,id<MTLCommandBuffer> cb,Tex dst) {
        const bool live=a.quality>=5;
        size(dst,live);Uniform u=params(a);
        // A voxel subtends more screen pixels at higher magnification. Spend
        // the spare rays integrating along the optical path, not on repeats.
        if(live){
            float t=smooth(1.f,a.quality==7?1.96f:2.30f,u.camera.z);
            float s=std::min({1.f,(1920.f-640.f*t)/dst.width,(1080.f-360.f*t)/dst.height});
            u.extent={std::max(1.f,roundf(dst.width*s)),std::max(1.f,roundf(dst.height*s)),
                      float(dst.width),float(dst.height)};
        }
        auto e=[cb computeCommandEncoder];e.label=@"Light transport, optical tank and film";
        auto run=[&](PSO p,Tex out,std::initializer_list<Tex> args){
            [e setComputePipelineState:p];[e setBytes:&u length:sizeof(u) atIndex:0];
            [e setTexture:out atIndex:0];NSUInteger index=1;
            for(auto tex:args)[e setTexture:tex atIndex:index++];
            if(p==integrate){
                [e dispatchThreads:MTLSizeMake(NSUInteger(u.extent.x),NSUInteger(u.extent.y),1)
                    threadsPerThreadgroup:MTLSizeMake(16,8,1)];
            }else dispatch(e,out);
        };
        run(derive,medium,{fluid.volume(),noise});
        run(blocks,mask,{medium}); run(expand,flags,{mask});
        Tex objects=fluid.geometry()?:fluid.volume();
        run(light,direct,{medium,fluid.volume(),objects});
        run(scatter,field,{direct});
        if(live){
            run(integrate,radiance,{reflection,refraction,field,medium,flags,objects});
            run(compose,hdr,{radiance,reflection,refraction});
        } else run(ray,hdr,{field,medium,flags,noise,objects});
        Tex from=hdr;
        for(auto level:bloom){run(down,level,{from});from=level;}
        run(finish,dst,{hdr,bloom[0],bloom[1],bloom[2],bloom[3],bloom[4]});
        [e endEncoding];
    }
    void submit(id<MTLCommandBuffer> cb){
        [cb commit];
        if(older){[older waitUntilCompleted];checkStatus(older);}
        older=last;last=cb;
    }
};

Scene::Scene(id<MTLDevice> device, NSString *dir,int n,int tracer,Pressure mode,bool dump,float detail,bool warm):state(std::make_unique<State>(device,dir,n,tracer,mode,dump,detail)){
    if(warm)advance(150);
}
Scene::~Scene(){ [state->last waitUntilCompleted]; }
void Scene::setBodies(const solid::Layout& bodies){
    solid::validate(bodies);
    state->bodies=bodies;
    state->changed=true;
}
const solid::Layout& Scene::bodies()const{return state->bodies;}
solid::View Scene::view(float aspect){
    auto u=state->params(*this);
    return solid::camera(u.camera.x,u.camera.y,u.camera.z,u.camera.w,u.config.x,aspect);
}
int Scene::pick(float x,float y,float width,float height){
    if(!solid::active(state->bodies) || width<1 || height<1)return -1;
    auto cb=[state->queue commandBuffer];
    state->evolve(*this,cb,0);
    auto hit=[state->device newBufferWithLength:sizeof(int) options:MTLResourceStorageModeShared];
    if(!hit)throw std::runtime_error("Cannot allocate picking result");
    Uniform u=state->params(*this);
    simd_float4 point={x,height-y,width,height};
    auto e=[cb computeCommandEncoder];
    [e setComputePipelineState:state->pickBody];
    [e setTexture:state->fluid.geometry() atIndex:0];
    [e setBytes:&u length:sizeof(u) atIndex:0];
    [e setBytes:&point length:sizeof(point) atIndex:1];
    [e setBuffer:hit offset:0 atIndex:2];
    [e dispatchThreads:MTLSizeMake(1,1,1) threadsPerThreadgroup:MTLSizeMake(1,1,1)];
    [e endEncoding];
    state->submit(cb);sync();
    int slot=*static_cast<const int*>(hit.contents);
    return slot>=0 && size_t(slot)<state->bodies.size()?slot:-1;
}
void Scene::reset(){
    stopCamera();
    state->tick=0;state->carry=0;state->injection=0;
    state->clear=true;paused=false;
}
void Scene::pulse(){state->injection=1.f;paused=false;}
void Scene::cameraPass(){liveCamera=true;cameraStart=time();paused=false;}
void Scene::stopCamera(){liveCamera=false;cameraStart=2.5;}
void Scene::update(float dt){
    if(!paused)state->carry+=std::clamp(double(dt),0.,.1)*60;
}
double Scene::time()const{return state->tick/60.;}
void Scene::advance(int ticks){
    while(ticks>0){@autoreleasepool{
        int n=std::min(ticks,8);auto cb=[state->queue commandBuffer];
        state->evolve(*this,cb,n);state->submit(cb);ticks-=n;
    }}
}
void Scene::draw(Tex target,id<CAMetalDrawable> drawable){
    // A window callback can arrive just short of the nominal refresh.
    // Select the nearest simulation tick for display, and keep the remainder.
    int ns=std::max(0,int(std::floor(state->carry+(drawable?.5:1e-7))));
    state->carry-=ns;
    auto cb=[state->queue commandBuffer];
    state->evolve(*this,cb,ns);
    state->capture(*this,cb,target);
    if(drawable){
        // Give the compositor a fixed phase instead of racing the next
        // 120 Hz refresh. Rebase after a pause or a substantial stall.
        double now=CACurrentMediaTime();
        state->deadline+=1./60.;
        if(state->deadline<now+.016 || state->deadline>now+.043)
            state->deadline=now+.030;
        [cb presentDrawable:drawable atTime:state->deadline];
    }
    state->submit(cb);
}
void Scene::sync(){
    [state->last waitUntilCompleted];
    checkStatus(state->older);checkStatus(state->last);
}
double Scene::lastGPUTime()const{return (state->last.GPUEndTime-state->last.GPUStartTime)*1000.;}

std::vector<PressureSample> Scene::pressureLog(){
    sync();return state->fluid.samples();
}

const char* Scene::raw()const{return state->fluid.raw();}
