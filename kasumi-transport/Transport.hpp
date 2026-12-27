#pragma once
#import <Metal/Metal.h>
#include "Contact.hpp"
#include "Transport.h"
#include <algorithm>
#include <bit>
#include <cmath>
#include <cstring>
#include <initializer_list>
#include <memory>
#include <stdexcept>
#include <vector>

struct Settings {
    uint32_t side=96;
    uint4 layers={20,4,20,0};
    float4 box={20,5,20,.003f};
    float4 law={.1f,.20f,.05f,.18f};
    float4 material={.043f,.036f,1000,0};
    float4 water={2.5f,2.5f,0,0};
    float gravity=9.81f,air=.0012f,theta=1.f,viscosity=1.e-6f,width=5.f;
    int cycles=4,contactsPerStep=1,initialCycles=12;
    bool balance=true,guard=true;
    float lift=1.95f;
    int bottom=96;
    int maxCycles=128;
    // Maximum signed volume imbalance per cell over an accepted update,
    // and absolute + relative limits on the unscaled normal speed sum.
    double volumeLimit=1.e-5,absLimit=5.e-6,relLimit=1.e-3;
    uint32_t bins(float span) const {
        float v=std::ceil(span/law.x);
        if(!(v>=1 && v<=0xffffff))throw std::invalid_argument("Invalid bin resolution");
        return uint32_t(v);
    }
    unsigned count()const{return layers.x*layers.y*layers.z;}
    void check()const{
        if(side!=32 && side!=48 && side!=64 && side!=96 && side!=128 && side!=192 && side!=256 && side!=384 && side!=512)
            throw std::invalid_argument("Unsupported resolution");
        if(layers.x>1024||layers.y>256||layers.z>1024||count()>8388608)
            throw std::invalid_argument("Invalid body count");
        if(count()==0 && (layers.x||layers.y||layers.z))
            throw std::invalid_argument("Use zero for all three counts for an empty tank");
        if(!(maxCycles>=std::max(cycles,initialCycles) && maxCycles<=4096 &&
             volumeLimit>0 && volumeLimit<=1 && absLimit>=0 && std::isfinite(absLimit)
             && relLimit>=0 && relLimit<1))throw std::invalid_argument("Invalid projection tolerances");
        if(initialCycles<1||initialCycles>64||contactsPerStep<1 || contactsPerStep>64 || cycles<1 || cycles>64 || bottom<2 || bottom>2048 || !(theta>=0 && theta<=2 && lift>=0.f && lift<=2.f))
            throw std::invalid_argument("Invalid iteration controls");
        if(!(box.x>0&&box.z==box.x&&box.x==4.f*box.y&&box.w>=0x1p-103f&&std::isfinite(box.w)&&
             air>0 && air<=1.f && gravity>=0 && gravity<=100 && width>=0 && width<=box.x &&
             water.x>=0 && water.y>=0 && water.x+water.y<=box.y && water.z>=0 && water.w>=0 &&
             water.z+width<=box.x && water.w+width<=box.z && viscosity>=0 && std::isfinite(viscosity) && std::isfinite(box.x)))
            throw std::invalid_argument("Invalid tank parameters");
        if(count() && !(law.x>=.01f && std::isfinite(law.x) && material.x>0 && material.y>=.6f*material.x && material.y<=1.5f*material.x &&
            material.z>0 && material.z<=50000 && std::max(material.x,material.y)*2<=law.x))
            throw std::invalid_argument("Invalid particle shape");
        if(count())for(int k=0;k<3;++k)(void)bins(box[k]);
    }
};

// One tank per command queue. Readbacks wait for the encoded steps.
class Tank {
    using Buffer=id<MTLBuffer>;
    using Encoder=id<MTLComputeCommandEncoder>;
    using PSO=id<MTLComputePipelineState>;
    using CB=id<MTLCommandBuffer>;
    struct Level {
        uint4 config;
        Buffer w=nil,pressure=nil,other=nil;
    };
    std::vector<Level> grid;
    id<MTLDevice> device;
    PSO jumps,prefix,seed;
    Buffer cutFlux,cutHead;
    PSO flux,advect,minimum,shift,load,gather,exchange,force,rhs,coarsen,relax,restrictPS,prolong,bottom,project,measure,rate;
    bool beginning=true;
    int cyclesDone=0;
    Buffer layers,profile,oldProfile;
    Buffer liquid,freeFlow,provisional,sample,acc,grains,driven,budget,flags,temporary;
    std::unique_ptr<Contact> contacts;
    Settings opts;
    WaterParams c;
    size_t bytes=0;
    Buffer allocate(size_t length,NSString* name,bool host=false){
        length=std::max(length,size_t(64));
        if(length>device.maxBufferLength)throw std::runtime_error("Requested field exceeds device limit");
        auto b=[device newBufferWithLength:length options:host?MTLResourceStorageModeShared:MTLResourceStorageModePrivate];
        if(!b)throw std::runtime_error("Field allocation failed");
        b.label=name;bytes+=length;
        return b;
    }
    void pass(Encoder e,PSO f,std::initializer_list<Buffer> values,MTLSize size,MTLSize group){
        [e setComputePipelineState:f];
        int idx=1;
        for(auto v:values)[e setBuffer:v offset:0 atIndex:idx++];
        [e dispatchThreads:size threadsPerThreadgroup:group];
    }
    void volume(Encoder e,PSO f,std::initializer_list<Buffer> values,uint4 dim){
        [e setBytes:&dim length:sizeof(dim) atIndex:0];
        pass(e,f,values,MTLSizeMake(dim.x,dim.y,dim.z),MTLSizeMake(16,4,2));
    }
    static size_t cells(uint4 config){return size_t(config.x)*config.y*config.z;}
    static uint4 control(uint4 d,float value){
        d.w=std::bit_cast<uint32_t>(value);
        return d;
    }
    void smooth(Encoder e,Level& l){
        for(float omega:{1.52f,.56f}){
            volume(e,relax,{l.pressure,l.w,l.other},control(l.config,omega));
            std::swap(l.pressure,l.other);
        }
    }
    void cycle(Encoder e){
        for(size_t j=0;j+1<grid.size();++j){
            auto& l=grid[j];auto& dst=grid[j+1];
            smooth(e,l);
            volume(e,restrictPS,{l.pressure,l.w,dst.pressure},dst.config);
        }
        auto& last=grid.back();
        auto d=last.config;
        d.w=opts.bottom;
        [e setBytes:&d length:sizeof(d) atIndex:0];
        pass(e,bottom,{last.pressure,last.w,last.other},MTLSizeMake(512,1,1),MTLSizeMake(512,1,1));
        std::swap(last.pressure,last.other);
        for(size_t j=grid.size()-1;j>0;--j){
            auto& l=grid[j-1];
            volume(e,prolong,{l.pressure,grid[j].pressure,l.other,grid[j].w},control(l.config,opts.lift));
            std::swap(l.pressure,l.other);
            smooth(e,l);
        }
    }
public:
    Tank(id<MTLDevice> dev,id<MTLLibrary> lib,Settings s):device(dev),opts(s){
        opts.check();
        auto make=[&](NSString *name){
            auto fn=[lib newFunctionWithName:name];
            if(!fn)throw std::runtime_error(name.UTF8String);
            NSError *err=nil;
            auto pipe=[dev newComputePipelineStateWithFunction:fn error:&err];
            if(!pipe)throw std::runtime_error(err.localizedDescription.UTF8String);
            return pipe;
        };
        flux=make(@"waterFlux");advect=make(@"waterAdvect");
        minimum=make(@"layerMinimum");shift=make(@"layerShift");
        rate=make(@"measureRate");
        jumps=make(@"cutJumps");prefix=make(@"cutPressure");seed=make(@"cutSeed");
        cutFlux=allocate(3*s.side*sizeof(simd_float2),@"Cut projection coefficients");
        cutHead=allocate(3*s.side*sizeof(float),@"Cut pressure");
        measure=make(@"measureContact");
        load=make(@"grainLoad");gather=make(@"gatherFluid");exchange=make(@"grainExchange");
        force=make(@"waterForce");rhs=make(@"makeRhs");
        coarsen=make(@"mgFaces");relax=make(@"mgJacobi");restrictPS=make(@"mgRestrict");
        prolong=make(@"mgLift");bottom=make(@"mgBottom");project=make(@"waterProject");
        c.dim={s.side,s.side/4,s.side,s.count()};
        c.extent=s.box;
        c.fluid={s.box.x/s.side,s.gravity,s.air,1000};
        c.run={s.theta,s.balance?1.f:0.f,s.viscosity,s.width};
        c.depth=s.water;
        c.methods={uint32_t(s.guard),0,0,0};
        size_t size=cells(c.dim)*sizeof(float4),n=s.count();
        layers=allocate(c.dim.y*sizeof(float),@"Layer minimum");
        profile=allocate(c.dim.y*sizeof(simd_float2),@"Hydrostatic profile",true);
        oldProfile=allocate(c.dim.y*sizeof(simd_float2),@"Last profile",true);
        liquid=allocate(size,@"Projected flow and liquid fraction",true);
        freeFlow=allocate(size,@"Advected MAC flow",true);
        provisional=allocate(size,@"Phase flux then provisional velocity",true);
        sample=allocate(n?size:0,@"Cell velocity and inertia ratio",true);
        acc=allocate(n?size:0,@"Integer impulses and support weights",true);
        flags=allocate(64,@"Sticky error mask",true);
        grains=allocate(n*sizeof(Grain),@"Rigid state",true);
        driven=allocate(n*sizeof(Grain),@"After wet exchange",true);
        budget=allocate(n*sizeof(float4),@"Energy diagnostics",true);
        if(n){
            auto bins=[&](float x){return s.bins(x);};
            ContactParams p{{bins(s.box.x),bins(s.box.y),bins(s.box.z),s.count()},s.box,s.law};
            p.box.w/=s.contactsPerStep;
            contacts=std::make_unique<Contact>(dev,lib,p);
            if(s.contactsPerStep>1)temporary=allocate(n*sizeof(Grain),@"Rigid intermediate",true);
        }
        for(auto d=c.dim;;d/=2){
            d.w=0;
            size_t field=cells(d)*sizeof(float);
            grid.push_back({d,allocate(4*field,@"Face coefficients",true),
                            allocate(2*field,@"Pressure",true),allocate(2*field,@"Pressure scratch",true)});
            if(cells(d)<=512)break;
            if((d.x|d.y|d.z)&1u)throw std::runtime_error("Bad multigrid dimensions");
        }
        initialize();
    }
    void initialize(){
        auto flow=static_cast<float4*>(liquid.contents);
        auto particles=static_cast<Grain*>(grains.contents);
        auto d=c.dim;
        auto h=double(c.fluid.x);
        auto portion=[&](double x){return std::clamp(x/h,0.,1.);};
        for(unsigned z=0;z<d.z;++z)for(unsigned y=0;y<d.y;++y)for(unsigned x=0;x<d.x;++x){
            auto span=[&](double coord,double offset){
                return portion(std::min((coord+1)*h,offset+c.run.w)-std::max(coord*h,offset));
            };
            double column=span(x,c.depth.z)*span(z,c.depth.w);
            double level=portion(c.depth.x-y*h);
            double high=portion(double(c.depth.x)+c.depth.y-y*h);
            flow[x+d.x*(y+d.y*z)]={0,0,0,float(level+(high-level)*column)};
        }
        auto shape=opts.material;
        auto counts=opts.layers;
        for(uint32_t i=0;i<d.w;++i){
            uint32_t x=i%counts.x,y=i/counts.x%counts.y,z=i/(counts.x*counts.y);
            auto& g=particles[i];
            g.x={(x+.5f)*c.extent.x/counts.x,(y+.5f)*.96f*c.depth.x/counts.y,
                 (z+.5f)*c.extent.z/counts.z,shape.x};
            g.u={0,0,0,shape.z};
            g.n={0,1,0,shape.y};
            g.ell={0,0,0,0};
        }
        beginning=true;
        c.extent.w=opts.box.w;
        auto rows=static_cast<simd_float2*>(profile.contents);
        for(unsigned y=0;y<c.dim.y;++y)rows[y]={-1.f,0};
        std::memset(flags.contents,0,flags.length);
        std::memset(grid[0].pressure.contents,0,grid[0].pressure.length);
    }
    void step(CB cb,float dt=0){
        if(dt==0)dt=opts.box.w;
        if(!(dt>0&&dt<=opts.box.w))throw std::invalid_argument("Invalid flow time step");
        float ratio=dt/c.extent.w;
        c.extent.w=dt;
        uint4 d=c.dim;
        Level& l=grid.front();
        {
            auto b=[cb blitCommandEncoder];
            [b fillBuffer:flags range:NSMakeRange(4,flags.length-4) value:0];
            [b fillBuffer:layers range:NSMakeRange(0,layers.length) value:255];
            if(d.w)[b fillBuffer:acc range:NSMakeRange(0,acc.length) value:0];
            [b endEncoding];
        }
        auto e=[cb computeCommandEncoder];e.label=@"Water, air and support impulses";
        [e setBytes:&c length:sizeof(c) atIndex:0];
        auto run=[&](PSO pipeline,std::initializer_list<Buffer> args,bool particles=false){
            pass(e,pipeline,args,particles?MTLSizeMake(d.w,1,1):MTLSizeMake(d.x,d.y,d.z),
                particles?MTLSizeMake(128,1,1):MTLSizeMake(16,4,2));
        };
        run(flux,{liquid,provisional,flags});
        run(advect,{liquid,provisional,freeFlow,flags});
        pass(e,minimum,{freeFlow,layers},MTLSizeMake(std::min(4096u,d.x*d.z),d.y,1),MTLSizeMake(128,1,1));
        std::swap(oldProfile,profile);
        pass(e,shift,{layers,oldProfile,profile},MTLSizeMake(d.y,1,1),MTLSizeMake(128,1,1));
        if(d.w){
            run(load,{grains,acc,flags},true);
            run(gather,{freeFlow,acc,sample});
            run(exchange,{grains,driven,freeFlow,sample,acc,budget,flags},true);
        }
        run(force,{freeFlow,acc,provisional,l.w,profile});
        [e endEncoding];
        if(contacts){
            Buffer in=driven;
            for(int i=opts.contactsPerStep;i>0;--i){
                Buffer out=i%2?grains:temporary;
                contacts->step(cb,in,out,dt/opts.contactsPerStep);
                auto audit=[cb computeCommandEncoder];
                [audit setComputePipelineState:measure];
                [audit setBuffer:contacts->diagnostics() offset:0 atIndex:0];
                [audit setBuffer:flags offset:0 atIndex:1];
                [audit dispatchThreads:MTLSizeMake(d.w,1,1) threadsPerThreadgroup:MTLSizeMake(128,1,1)];
                [audit endEncoding];
                in=out;
            }
        }
        projectStar(cb,ratio);
    }
    // For independent tests the caller may instead supply a stored
    // provisional velocity, inverse face inertias and warm start directly.
    void projectStar(CB cb,float ratio){
        auto& l=grid.front();
        auto d=c.dim;
        auto e=[cb computeCommandEncoder];e.label=@"Density-weighted MAC projection";
        volume(e,rhs,{provisional,l.pressure,l.other,profile},control(d,ratio));
        std::swap(l.pressure,l.other);
        for(size_t i=1;i<grid.size();++i)volume(e,coarsen,{grid[i-1].w,grid[i].w},grid[i].config);
        int cycles=cyclesDone=beginning?std::max(opts.cycles,opts.initialCycles):opts.cycles;
        for(int k=0;k<cycles;++k)cycle(e);
        beginning=false;
        volume(e,project,{l.pressure,l.w,provisional,liquid},d);
        [e setBytes:&c length:sizeof(c) atIndex:0];
        pass(e,rate,{liquid,flags,provisional},MTLSizeMake(d.x,d.y,d.z),MTLSizeMake(16,4,2));
        [e endEncoding];
    }
    // Repeat only pressure work, always projecting the same provisional
    // velocity. Neither the material step nor the contacts may run twice.
    void restoreProjection(){
        auto& l=grid.front();
        std::swap(l.pressure,l.other);
    }
    int refineProjection(CB cb,bool tryCuts=false){
        const int count=std::min(tryCuts?1:4,opts.maxCycles-cyclesDone);
        if(count<=0)throw std::runtime_error("Pressure iteration limit exceeded");
        auto clear=[cb blitCommandEncoder];
        [clear fillBuffer:flags range:NSMakeRange(16,4) value:0];
        [clear fillBuffer:flags range:NSMakeRange(32,8) value:0];
        [clear endEncoding];
        auto e=[cb computeCommandEncoder];
        auto& l=grid.front();
        auto d=c.dim;
        if(tryCuts){
            e.label=@"Independent section flux projection";
            [e setBytes:&d length:sizeof(d) atIndex:0];
            pass(e,jumps,{provisional,l.w,cutFlux},MTLSizeMake(256*d.x,3,1),MTLSizeMake(256,1,1));
            pass(e,prefix,{cutFlux,cutHead},MTLSizeMake(3,1,1),MTLSizeMake(3,1,1));
            volume(e,seed,{cutHead,l.pressure,l.other},d);
            std::swap(l.pressure,l.other);
        }else{
            e.label=@"Repeat MAC projection on the original pressure RHS";
            for(int j=0;j<count;++j)cycle(e);
        }
        cyclesDone+=count;
        volume(e,project,{l.pressure,l.w,provisional,liquid},d);
        [e setBytes:&c length:sizeof(c) atIndex:0];
        pass(e,rate,{liquid,flags,provisional},MTLSizeMake(d.x,d.y,d.z),MTLSizeMake(16,4,2));
        [e endEncoding];
        return count;
    }
    double tolerance(double initial)const{
        return std::min(opts.absLimit+opts.relLimit*initial,
                        opts.volumeLimit*double(c.fluid.x)/c.extent.w);
    }
    int projectionCycles()const{return cyclesDone;}
    int maxCycles()const{return opts.maxCycles;}
    const WaterParams& params()const{return c;}
    size_t buffers()const{return bytes;}
    Buffer flow()const{return liquid;}
    Buffer before()const{return freeFlow;}
    Buffer star()const{return provisional;}
    Buffer masks()const{return grid[0].w;}
    Buffer potentials()const{return grid[0].pressure;}
    Buffer reference()const{return profile;}
    Buffer impulses()const{return acc;}
    Buffer support()const{return sample;}
    Buffer bodies()const{return grains;}
    Buffer exchanged()const{return driven;}
    Buffer ledger()const{return budget;}
    Buffer status()const{return flags;}
    Buffer contactsLog()const{return contacts?contacts->diagnostics():nil;}
};
