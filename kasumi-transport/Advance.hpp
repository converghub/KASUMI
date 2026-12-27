#pragma once
#include "Transport.hpp"
#include <string>

// One output interval can include many completed GPU commands. Keep the
// input CFL and the contact and fraction extrema over *all* its substeps.
struct Interval {
    uint64_t rejected=0,collisions=0;
    unsigned parts=0;
    double peak=0,maxInput=0,over=0,under=0,div=0,gpu=0;
    void include(const Interval& q){
        parts+=q.parts;gpu+=q.gpu;
        rejected+=q.rejected;collisions+=q.collisions;
        maxInput=std::max(maxInput,q.maxInput);peak=std::max(peak,q.peak);
        over=std::max(over,q.over);under=std::max(under,q.under);
        div=std::max(div,q.div);
    }
};

inline void complete(id<MTLCommandBuffer> cb){
    if(!cb)throw std::runtime_error("Missing command buffer");
    [cb commit];
    [cb waitUntilCompleted];
    if(cb.status!=MTLCommandBufferStatusCompleted)
        throw std::runtime_error(cb.error?cb.error.localizedDescription.UTF8String:"GPU completion failed");
}

class Advance {
    double outputDt,limit,rate=0;
public:
    explicit Advance(double dt,double bound=.88):outputDt(dt),limit(bound){
        if(!(limit>0&&limit<=1&&dt>0&&std::isfinite(dt)))throw std::invalid_argument("Invalid interval");
    }
    // Initial tank velocity is zero. Use a fresh controller for each reset.
    Interval operator()(Tank& tank,id<MTLCommandQueue> queue){
        Interval q;
        double left=outputDt;
        while(left>0.){
            double demand=left*rate/limit;
            if(!(demand>=0 && demand<=256) || q.parts>=256)throw std::runtime_error("Required time step too small");
            float dt=float(left/std::max(1.,std::ceil(demand)));
            if(!(dt>0))throw std::runtime_error("Zero time step");
            q.maxInput=std::max(q.maxInput,double(dt)*rate);
            auto cb=[queue commandBuffer];
            tank.step(cb,dt);complete(cb);
            q.gpu+=1000*(cb.GPUEndTime-cb.GPUStartTime);
            left-=dt;++q.parts;
            if(left<outputDt*1.e-10)left=0.;
            auto words=static_cast<const uint32_t*>(tank.status().contents);
            auto scalar=[&](int i){return double(std::bit_cast<float>(words[i]));};
            rate=scalar(4);
            q.peak=std::max(q.peak,scalar(1));
            q.over=std::max(q.over,scalar(6));q.under=std::max(q.under,scalar(7));
            q.div=std::max(q.div,scalar(8));
            q.rejected+=words[5];q.collisions+=words[2]/2;
            if(words[0] || (words[2]&1))
                throw std::runtime_error("Step rejected, status "+std::to_string(words[0])+", directed contacts "+std::to_string(words[2]));
        }
        return q;
    }
};
