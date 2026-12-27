#pragma once
#include "Advance.hpp"
#include <cstdio>
struct Reading {
    double water=0,kinetic=0,defect=0,load=0,maxspeed=0,maxDiv=0,cfl=0,peakWater=0;
    double slip=0,impact=0,depth=0,spin=0,maxGrain=0,move=0;
    size_t pairs=0,wall=0;
    unsigned errors=0,parts=0;
    double maxInput=0,rounded=0;
    uint64_t skipped=0;
    double over=0,under=0,div=0;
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
                if(pos[k]+1<d[k] && v[i].w+v[i+s[k]].w>1.f)peakWater=std::max(peakWater,std::abs(f));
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
            rounded+=out[i].y;slip+=out[i].x;impact+=out[i].w;
            depth=std::max(depth,double(contact[i].y));
            pairs+=size_t(contact[i].x);
            wall+=size_t(contact[i].z);
            if(contact[i].w!=0)errors|=64;
        }
        if(pairs%2)throw std::runtime_error("Unpaired contact");
        if(d.w)move/=d.w;
    }
    void row(int tick,double ms,const Interval& info)const{
        printf("%d,%.6f,%.10g,%.9g,%.6g,%.6g,%.7g,%.7g,%.7g,%.6g,%.6g,%.6g,%.6g,%zu,%zu,%.6g,%.7g,%.7g,%u,%u,%.8g,%.9g,%llu,%.8g,%.8g,%.8g,%u,%u,%u,%.9g,%.9g,%.8g,%.8g\n",
            tick,ms,water,kinetic,std::sqrt(defect),std::sqrt(defect/std::max(1.e-30,load)),
            maxDiv,maxspeed,peakWater,cfl,move,maxGrain,spin,pairs/2,wall,depth,slip,impact,errors,parts,maxInput,rounded,(unsigned long long)skipped,over,under,div,
            info.extraCycles,info.cutTrials,info.cutUsed,info.minStep,info.maxStep,info.imbalance,info.residualFraction);
        fflush(stdout);
    }
};
