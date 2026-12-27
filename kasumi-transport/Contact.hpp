#pragma once

#import <Metal/Metal.h>
#include "Transport.h"
#include <algorithm>
#include <cmath>
#include <stdexcept>

// One in-flight sequence per queue. A step only encodes commands. The owner
// commits and waits or schedules its next pass on the same tracked resources.
// diagnostics() is overwritten at each step. Copy it on the GPU if needed.
class Contact final {
    using Buffer=id<MTLBuffer>;
    using Pipeline=id<MTLComputePipelineState>;
    using Encoder=id<MTLComputeCommandEncoder>;
    const ContactParams p_;
    NSUInteger n_,cells_;
    Buffer heads_,next_,rows_,diagnostics_;
    Pipeline insert_,sort_,find_,apply_;
public:
    Contact(id<MTLDevice> dev,id<MTLLibrary> lib,ContactParams p):p_(p),n_(p.bins.w),cells_(1){
        if(!dev || !lib)throw std::invalid_argument("Contact requires a device and a Metal library");
        if(!n_ || n_>0xffffff || !(p.box.w>0 && p.law.x>0 && p.law.y>=0 &&
            p.law.z>=0 && p.law.z<=1 && p.law.w>=0 && p.law.w<=1))
            throw std::invalid_argument("Invalid contact count, time step or material parameters");
        for(int i=0;i<4;++i){
            if(!std::isfinite(p.law[i]) || !std::isfinite(p.box[i]) || p.box[i]<=0)
                throw std::invalid_argument("Invalid contact domain or coefficients");
            if(i==3)continue;
            if(!p.bins[i] || p.bins[i]>0xffffff || p.bins[i]<std::ceil(p.box[i]/p.law.x)
                || cells_>0xffffffffu/p.bins[i])
                throw std::invalid_argument("Contact bin count does not cover the box");
            cells_*=p.bins[i];
        }
        auto buffer=[&](NSUInteger bytes,MTLResourceOptions storage,NSString *name){
            if(bytes>dev.maxBufferLength)throw std::invalid_argument("Contact buffer too large");
            Buffer result=[dev newBufferWithLength:bytes options:storage];
            if(!result)throw std::runtime_error("Contact buffer allocation failed");
            result.label=name;
            return result;
        };
        // The last word is a global crowding failure signal.
        heads_=buffer((cells_+1)*sizeof(uint32_t),MTLResourceStorageModePrivate,@"Bin heads");
        next_=buffer(n_*sizeof(uint32_t),MTLResourceStorageModePrivate,@"Bin links");
        rows_=buffer(n_*sizeof(uint4),MTLResourceStorageModePrivate,@"Contact degrees and cache");
        diagnostics_=buffer(n_*sizeof(float4),MTLResourceStorageModeShared,@"Contact diagnostics");
        auto load=[&](NSString *name){
            auto f=[lib newFunctionWithName:name];
            if(!f)throw std::runtime_error(name.UTF8String);
            NSError *e=nil;
            auto pipe=[dev newComputePipelineStateWithFunction:f error:&e];
            if(!pipe)throw std::runtime_error(e?e.localizedDescription.UTF8String:"Contact pipeline error");
            return pipe;
        };
        insert_=load(@"ctInsert");sort_=load(@"ctSort");find_=load(@"ctFind");apply_=load(@"ctApply");
    }
    Contact(const Contact&)=delete;
    Contact& operator=(const Contact&)=delete;

    void step(id<MTLCommandBuffer> cb,Buffer input,Buffer output,float dt=0){
        ContactParams current=p_;
        if(dt!=0){
            if(!(dt>0 && std::isfinite(dt)))throw std::invalid_argument("Invalid rigid time step");
            current.box.w=dt;
        }
        if(!cb || input==output || input.length<n_*sizeof(Grain) || output.length<n_*sizeof(Grain))
            throw std::invalid_argument("Contact requires separate input and output grain arrays");
        auto clear=[cb blitCommandEncoder];
        [clear fillBuffer:heads_ range:NSMakeRange(0,heads_.length) value:0];
        // Before ctApply, use the empty output buffer for a counter
        // and N query indices. Every grain is rewritten by ctApply.
        [clear fillBuffer:output range:NSMakeRange(0,sizeof(uint32_t)) value:0];
        [clear endEncoding];
        Encoder e=[cb computeCommandEncoder];
        e.label=@"Ellipsoid contact and rigid drift";
        auto pass=[&](Pipeline pipe,NSUInteger n){
            [e setComputePipelineState:pipe];
            [e dispatchThreads:MTLSizeMake(n,1,1) threadsPerThreadgroup:
                MTLSizeMake(std::min(NSUInteger(128),pipe.maxTotalThreadsPerThreadgroup),1,1)];
        };
        [e setBuffer:input offset:0 atIndex:0];
        [e setBuffer:heads_ offset:0 atIndex:1];
        [e setBuffer:next_ offset:0 atIndex:2];
        [e setBytes:&current length:sizeof(current) atIndex:3];
        pass(insert_,n_);
        [e setBuffer:heads_ offset:0 atIndex:0];
        [e setBuffer:next_ offset:0 atIndex:1];
        [e setBuffer:output offset:0 atIndex:5];
        pass(sort_,cells_);
        [e setBuffer:input offset:0 atIndex:0];
        [e setBuffer:heads_ offset:0 atIndex:1];
        [e setBuffer:rows_ offset:0 atIndex:4];
        [e setBuffer:diagnostics_ offset:0 atIndex:6];
        pass(find_,n_);
        pass(apply_,n_);
        [e endEncoding];
    }
    Buffer diagnostics()const{return diagnostics_;}
};
