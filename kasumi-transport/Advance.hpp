#pragma once
#include "Transport.hpp"
#include <string>
#include <limits>
#include "Clock.hpp"

// One output interval can include many completed GPU commands. Keep the
// input CFL and the contact and fraction extrema over *all* its substeps.
struct Interval {
    uint64_t rejected=0,collisions=0;
    unsigned parts=0,extraCycles=0,cutTrials=0,cutUsed=0;
    double minStep=std::numeric_limits<double>::infinity(),maxStep=0.;
    double imbalance=0,residualFraction=0;
    double peak=0,maxInput=0,over=0,under=0,div=0,gpu=0;
    void include(const Interval& q){
        parts+=q.parts;gpu+=q.gpu;extraCycles+=q.extraCycles;
        cutTrials+=q.cutTrials;cutUsed+=q.cutUsed;
        minStep=std::min(minStep,q.minStep);maxStep=std::max(maxStep,q.maxStep);
        imbalance=std::max(imbalance,q.imbalance);
        residualFraction=std::max(residualFraction,q.residualFraction);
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

inline void finishProjection(Tank& tank,id<MTLCommandQueue> queue,Interval& q,bool previousMiss=false){
    double dt=tank.params().extent.w;
    auto words=static_cast<const uint32_t*>(tank.status().contents);
    auto scalar=[&](int i){return double(std::bit_cast<float>(words[i]));};
    bool tried=false;
    for(;;){
        if(words[0] || (words[2]&1))
            throw std::runtime_error("Step rejected, status "+std::to_string(words[0])+", directed contacts "+std::to_string(words[2]));
        double permitted=tank.tolerance(scalar(9));
        double actual=scalar(8);
        if(actual<=permitted){
            q.imbalance=std::max(q.imbalance,actual*dt/tank.params().fluid.x);
            q.residualFraction=std::max(q.residualFraction,permitted ? actual/permitted : 0.);
            break;
        }
        if(tank.projectionCycles()>=tank.maxCycles())
            throw std::runtime_error("MAC projection failed at "+std::to_string(tank.projectionCycles())+
                " cycles, residual "+std::to_string(actual)+" m/s, limit "+std::to_string(permitted)+" m/s");
        auto cb=[queue commandBuffer];
        // With a warm start there is little value in repeatedly discarding
        // the iterate. Reconsider the independent seed on growth or a stall.
        int probeAt=previousMiss ? 12 : 4;
        bool cut=!tried && tank.projectionCycles()+1<tank.maxCycles() &&
            (tank.projectionCycles()>=probeAt || actual>scalar(9));
        q.extraCycles+=tank.refineProjection(cb,cut);
        complete(cb);
        if(cut){
            ++q.cutTrials;tried=true;
            if(scalar(8)<actual)++q.cutUsed;
            else tank.restoreProjection(); // the next pass re-evaluates the flow
        }
        q.gpu+=1000*(cb.GPUEndTime-cb.GPUStartTime);
    }
}

class Advance {
    float outputDt,rate=0;
    double limit;
    bool previousMiss=false;
public:
    explicit Advance(double dt,double bound=.88):outputDt(float(dt)),limit(bound){
        if(!(limit>0&&limit<=1&&dt>0&&std::isfinite(dt)))throw std::invalid_argument("Invalid interval");
    }
    // Initial tank velocity is zero. Use a fresh controller for each reset.
    Interval operator()(Tank& tank,id<MTLCommandQueue> queue){
        Interval q;
        FluidClock clock(outputDt,limit);
        while(clock){
            float dt=clock.next(rate);
            q.minStep=std::min(q.minStep,double(dt));q.maxStep=std::max(q.maxStep,double(dt));
            q.maxInput=std::max(q.maxInput,double(dt)*rate);
            auto cb=[queue commandBuffer];
            tank.step(cb,dt);complete(cb);
            q.gpu+=1000*(cb.GPUEndTime-cb.GPUStartTime);
            ++q.parts;
            unsigned trials=q.cutTrials,used=q.cutUsed;
            finishProjection(tank,queue,q,previousMiss);
            if(trials!=q.cutTrials)previousMiss=(q.cutUsed==used);
            auto words=static_cast<const uint32_t*>(tank.status().contents);
            auto scalar=[&](int i){return double(std::bit_cast<float>(words[i]));};
            rate=float(scalar(4));
            q.peak=std::max(q.peak,scalar(1));
            q.over=std::max(q.over,scalar(6));q.under=std::max(q.under,scalar(7));
            q.div=std::max(q.div,scalar(8));
            q.rejected+=words[5];q.collisions+=words[2]/2;
        }
        return q;
    }
};
