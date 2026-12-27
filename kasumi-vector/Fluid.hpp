#pragma once
#import <Metal/Metal.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <initializer_list>
#include <stdexcept>
#include <string>
#include "Plume.hpp"
#include "Pressure.hpp"
#include "SolidFlow.hpp"

// A single queue owns the simulation. All texture changes are encoded into
// caller-supplied command buffers. Use volume() after the last step encoded.
class Fluid final {
    using Tex=id<MTLTexture>;
    using PSO=id<MTLComputePipelineState>;
    struct Level { Tex a=nil, b=nil; };
    struct Params { float time,dt,x,z,heat,puff,detail; };
    struct Control { uint32_t mode,slot; float tolerance;uint32_t dump; };
    static constexpr size_t capacity_=16384;
    id<MTLBuffer> lift_,audit_,output_;
    float detail_;
    bool dump_;
    Pressure mode_;
    size_t used_=0;
    Level velocity_, smoke_, tracer_;
    Tex predictor_=nil;
    PSO clearTracer_=nil;
    Tex temp_;
    // Six levels suffice for both 256 -> 8 and 384 -> 12. Only the final
    // 12 x 8 x 6 or 18 x 12 x 9 grid enters the fixed-size BiCGSTAB kernel.
    std::array<Level,6> grid_;
    int coarse_=0;
    id<MTLDevice> device_;
    id<MTLLibrary> library_;
    std::unique_ptr<SolidFlow> walls_;
    PSO clear_, predict_, confine_, div_, jacobi_, down_, up_, solve_, project_, transport_, correct_;

    static void pass(id<MTLComputeCommandEncoder> e, PSO pipe, Tex domain, std::initializer_list<Tex> args) {
        [e setComputePipelineState:pipe];
        NSUInteger i=0;
        for(Tex t:args) [e setTexture:t atIndex:i++];
        [e dispatchThreads:MTLSizeMake(domain.width,domain.height,domain.depth)
             threadsPerThreadgroup:MTLSizeMake(8,4,4)];
    }

public:
    Fluid(id<MTLDevice> device,id<MTLLibrary> lib,int n,int tracer=0,Pressure mode=Pressure::Live,bool dump=false,float detail=0, std::string resource="build"): detail_(detail),dump_(dump),mode_(mode),device_(device),library_(lib) {
        if(mode!=Pressure::Live && n!=128)
            throw std::invalid_argument("The calibrated plume operator requires grid 128");
        auto w=plume::makeTable();
        if(mode==Pressure::Dual)plume::appendFine(w,resource);
        lift_=[device newBufferWithBytes:w.data() length:w.size()*sizeof(float) options:MTLResourceStorageModeShared];
        audit_=[device newBufferWithLength:capacity_*sizeof(PressureSample) options:MTLResourceStorageModeShared];
        if(dump_ && n!=128)throw std::invalid_argument("dump requires grid 128");
        output_=[device newBufferWithLength:(dump_?capacity_*576*8:8) options:MTLResourceStorageModeShared];
        if(!lift_ || !audit_ || !output_)throw std::runtime_error("failed to allocate pressure diagnostics");
        if(n!=64 && n!=96 && n!=128 && n!=192 && n!=256 && n!=384)
            throw std::invalid_argument("Fluid height must be 64, 96, 128, 192, 256 or 384");
        auto load=[&](NSString* name) -> PSO {
            auto function=[lib newFunctionWithName:name];
            if(!function)throw std::runtime_error(std::string("missing fluid kernel ")+name.UTF8String);
            NSError* error=nil;
            auto p=[device newComputePipelineStateWithFunction:function error:&error];
            if(!p)throw std::runtime_error(error.localizedDescription.UTF8String);
            return p;
        };
        clear_=load(@"flowClear"); predict_=load(@"flowPredict"); confine_=load(@"flowConfine");
        div_=load(@"flowRHS"); jacobi_=load(@"flowRelax"); down_=load(@"flowRestrict");
        up_=load(@"flowProlong"); solve_=load(@"flowCoarseBiCGSTAB"); project_=load(@"flowProject");
        transport_=load(@"flowTransport"); correct_=load(@"flowCorrect");
        if(solve_.threadExecutionWidth!=32 || solve_.maxTotalThreadsPerThreadgroup<512)
            throw std::runtime_error("Fluid needs 512 threads per group with SIMD width 32");
        auto volume3d=[&](int h, MTLPixelFormat fmt) -> Tex {
            auto desc=[[MTLTextureDescriptor alloc] init];
            desc.textureType=MTLTextureType3D;
            desc.width=h*3/2; desc.height=h; desc.depth=h*3/4;
            desc.pixelFormat=fmt;
            desc.storageMode=MTLStorageModePrivate;
            desc.usage=MTLTextureUsageShaderRead | MTLTextureUsageShaderWrite;
            Tex t=[device newTextureWithDescriptor:desc];
            if(!t)throw std::runtime_error("failed to allocate smoke fields");
            return t;
        };
        for(auto layer:{&velocity_,&smoke_}){
            layer->a=volume3d(n,MTLPixelFormatRGBA16Float);
            layer->b=volume3d(n,MTLPixelFormatRGBA16Float);
        }
        temp_=volume3d(n,MTLPixelFormatRGBA16Float);
        if(tracer){
            if(tracer<=n || tracer>384 || tracer%16)
                throw std::invalid_argument("Use a taller passive grid divisible by 16, at most 384");
            clearTracer_=load(@"clearTracer");
            tracer_.a=volume3d(tracer,MTLPixelFormatRGBA16Float);
            tracer_.b=volume3d(tracer,MTLPixelFormatRGBA16Float);
            predictor_=volume3d(tracer,MTLPixelFormatRGBA16Float);
        }
        for(int h=n;;h/=2,++coarse_){
            // Deep pressure hierarchies amplify half-float roundoff on moving
            // jets. Keep both pressure and RHS at FP32 for offline grids.
            auto fmt=(n>=192 || h<=12)?MTLPixelFormatRG32Float:MTLPixelFormatRG16Float;
            grid_[coarse_].a=volume3d(h,fmt);
            grid_[coarse_].b=volume3d(h,fmt);
            if(h<=12)break;
        }
    }
    void place(id<MTLCommandBuffer> cb,const solid::Layout& bodies){
        solid::validate(bodies);
        if(!solid::active(bodies)){walls_.reset();return;}
        if(dump_)throw std::invalid_argument("The rectangular pressure dump requires an empty chamber");
        if(!walls_)walls_=std::make_unique<SolidFlow>(device_,library_,int(velocity_.a.height),int(tracer_.a.height));
        walls_->rebuild(cb,bodies);
        walls_->clearCovered(cb,velocity_.a,velocity_.b,smoke_.a,smoke_.b,tracer_.a,tracer_.b);
        std::swap(velocity_.a,velocity_.b);
        std::swap(smoke_.a,smoke_.b);
        std::swap(tracer_.a,tracer_.b);
    }
    Tex geometry()const{return walls_?walls_->distanceField():nil;}
    void reset(id<MTLCommandBuffer> cb) {
        auto e=[cb computeCommandEncoder];
        used_=0;
        e.label=@"Smoke initial conditions";
        if(predictor_)pass(e,clearTracer_,tracer_.a,{tracer_.a});
        pass(e,clear_,velocity_.a,{velocity_.a,smoke_.a});
        [e endEncoding];
    }
    void step(id<MTLCommandBuffer> cb,float time,float dt,float x,float z,float heat,float puff) {
        Params u{time,dt,x,z,std::clamp(heat,0.f,1.5f),std::clamp(puff,0.f,1.f),detail_};
        auto e=[cb computeCommandEncoder];
        e.label=@"Buoyancy, pressure projection, smoke transport";
        [e setBytes:&u length:sizeof(u) atIndex:0];
        if(walls_){
            walls_->step(e,velocity_.a,velocity_.b,temp_,smoke_.a,smoke_.b,tracer_.a,tracer_.b,predictor_);
            std::swap(velocity_.a,velocity_.b);
            std::swap(smoke_.a,smoke_.b);
            std::swap(tracer_.a,tracer_.b);
            [e endEncoding];
            return;
        }
        pass(e,predict_,velocity_.a,{velocity_.a,smoke_.a,velocity_.b,temp_});
        pass(e,confine_,velocity_.a,{velocity_.b,temp_,velocity_.a});
        // Two geometric V-cycles. Each freshly constructed level starts with
        // a damped Jacobi iteration from zero. Restrict the remaining defect.
        pass(e,div_,velocity_.a,{velocity_.a,grid_[0].a});
        for(int cycle=0;cycle<2;++cycle){
            for(int i=0;i<coarse_;++i){
                auto& g=grid_[i];
                auto& next=grid_[i+1];
                if(cycle==0 || i>0)pass(e,jacobi_,g.b,{g.a,g.b});
                pass(e,down_,next.a,{g.b,next.a});
            }
            auto& bottom=grid_[coarse_];
            // Standalone projection-only comparator with a 5e-8 empirical
            // rounding allowance. The independent acceptance bound stays 5e-5.
            const bool guard=mode_==Pressure::Guarded;
            Control ctrl{uint32_t(guard?Pressure::Vector:mode_),uint32_t(used_++%capacity_),
                         guard?plumeTolerance-5.e-8f:plumeTolerance,uint32_t(dump_)};
            [e setComputePipelineState:solve_];
            [e setBuffer:lift_ offset:0 atIndex:1];
            [e setBuffer:audit_ offset:0 atIndex:2];
            [e setBuffer:output_ offset:0 atIndex:4];
            [e setBytes:&ctrl length:sizeof(ctrl) atIndex:3];
            [e setTexture:bottom.a atIndex:0];
            [e setTexture:bottom.b atIndex:1];
            [e dispatchThreadgroups:MTLSizeMake(1,1,1) threadsPerThreadgroup:MTLSizeMake(512,1,1)];
            for(int i=coarse_-1;i>=0;--i){
                auto& g=grid_[i];
                pass(e,up_,g.a,{g.b,grid_[i+1].b,g.a});
                pass(e,jacobi_,g.b,{g.a,g.b});
                pass(e,jacobi_,g.a,{g.b,g.a});
                pass(e,jacobi_,g.b,{g.a,g.b});
            }
        }
        pass(e,project_,velocity_.a,{velocity_.a,grid_[0].b,velocity_.b});
        std::swap(velocity_.a,velocity_.b);
        pass(e,transport_,smoke_.a,{velocity_.a,smoke_.a,temp_});
        pass(e,correct_,smoke_.a,{velocity_.a,smoke_.a,temp_,smoke_.b});
        std::swap(smoke_.a,smoke_.b);
        if(predictor_){
            pass(e,transport_,tracer_.a,{velocity_.a,tracer_.a,predictor_});
            pass(e,correct_,tracer_.a,{velocity_.a,tracer_.a,predictor_,tracer_.b});
            std::swap(tracer_.a,tracer_.b);
        }
        [e endEncoding];
    }
    // Read only after completion. In the interactive app only GPU writes occur.
    std::vector<PressureSample> samples()const {
        if(used_>capacity_)throw std::runtime_error("pressure trace exceeded 8192 steps");
        auto p=static_cast<const PressureSample*>(audit_.contents);
        return {p,p+used_};
    }
    const char* raw()const{return dump_?static_cast<const char*>(output_.contents):nullptr;}
    Tex volume()const {return predictor_?tracer_.a:smoke_.a;}
#ifdef KASUMI_FLUID_TEST
    Tex wallMask()const{return walls_?walls_->openings():nil;}
    Tex tracerMask()const{return walls_?walls_->passiveOpenings():nil;}
    Tex wallPressure()const{return walls_?walls_->pressure():nil;}
    Tex activeDye()const{return smoke_.a;}
    Tex predicted()const {return velocity_.b;}
    Tex projected()const {return velocity_.a;}
    Tex coarsePressure()const {return grid_[coarse_].b;}
#endif
};
