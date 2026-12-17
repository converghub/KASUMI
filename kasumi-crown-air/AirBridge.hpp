#pragma once
#include "AirFilm.hpp"
#include <optional>
#include <cstdint>

namespace film {
// Independent pre-contact solve with a prescribed relative translation.
// Compute ahead on the approach frames. Transfer ONLY pressure impulse,
// never paste the local displacement over the coarse level set.
struct Bridge {
    enum class Mode { compressible, constant, unloaded, original };
    Mode mode=Mode::compressible;
    Input input;
    std::optional<Gas> gas;
    int segments=1;
    int cols=0, transferred=0, loadedSteps=0, bins=0;
    double dx=0., impulseMapped=0., volumeScale=0.;
    V history;
    std::vector<float> load;
    std::vector<int> low,high;
    bool enabled=false;
    bool loaded()const{return mode==Mode::compressible||mode==Mode::constant;}
    void reset(double diameter,int D,double speed,double depth) {
        input.radius=diameter*.5;input.speed=speed;input.sheet=depth*diameter;
        input.constantDensity=mode==Mode::constant;
        dx=diameter/D;
        cols=int(std::ceil(input.lateral/dx));
        volumeScale=water*speed*dx;
        bins=input.steps;
        low.resize(cols);high.resize(cols);load.assign(cols,0);
        history.assign((bins+1)*cols,0.);
        transferred=loadedSteps=0;impulseMapped=0.;enabled=false;
        gas.reset();
        if(loaded())gas.emplace(input);
    }
    void prepare(int upto){
        if(!gas)return;
        auto& a=*gas;
        // Split every annular time integral by exact overlap area.
        while(a.step<std::min(upto,bins)){
            a.advance();
            double* row=&history[a.step*cols];
            for(int i=0;i<cols;++i){
                const double l=i*dx,r=(i+1)*dx;
                int lo=int(l/a.dr),hi=std::min(int(r/a.dr)+1,a.n);
                double sum=0;
                for(int j=lo;j<hi;++j){
                    double b=std::min(r,(j+1)*a.dr);
                    double t=std::max(l,j*a.dr);
                    if(b>t)sum+=(b*b-t*t)*a.impulse[j];
                }
                row[i]=sum/(r*r-l*l);
            }
        }
    }
    void ahead(){if(gas)prepare(gas->step+(bins+39)/40);}
    // Split at both endpoints so the pressure impulse is applied before
    // the level set can merge. The unloaded control uses identical splits.
    double limit(double nondimTime,int D,double len)const{
        if(mode==Mode::original)return len;
        for(int piece=0;piece<=segments;++piece){
            double gap=input.initial+(input.stop-input.initial)*(double(piece)/segments);
            double cells=-gap/dx-nondimTime*D;
            if(cells>1.e-6 && cells<len)len=cells;
        }
        return len;
    }
    template<class Grid>
    void update(const Grid& g,double length){
        enabled=false;
        if(!gas||transferred==bins)return;
        double gap=-(g.time*g.D+length)*dx;
        int end=int(std::lround(std::clamp((input.initial-gap)/(input.initial-input.stop),0.,1.)*bins));
        if(end<=transferred)return;
        prepare(end);
        for(int i=0;i<cols;i++){
            int j=0;
            while(j<g.ny&&g.wet[g.at(i,j)])++j;
            low[i]=j;
            while(j<g.ny&&!g.wet[g.at(i,j)])++j;
            high[i]=j;
            check(low[i]>0&&high[i]<g.ny&&high[i]>low[i],"air load has no pair of interfaces");
            const double Ji=history[end*cols+i]-history[transferred*cols+i];
            load[i]=float(Ji/volumeScale);
            impulseMapped+=pi*(2*i+1)*dx*dx*double(load[i])*volumeScale;
        }
        enabled=true; ++loadedSteps;transferred=end;
        if(end==bins)check(std::abs(impulseMapped-gas->totalImpulse())<1.e-15,"impulse mapping");
    }
    // Dry cell is on the air side of a wet/dry face. The same pressure
    // jump must enter the RHS and the final face-velocity correction.
    float onDrySide(int k,int stride)const{
        if(!enabled)return 0;
        int i=k%stride-4,j=k/stride-4;
        return i>=0&&i<cols&&j>=low[i]&&j<high[i]?load[i]:0;
    }
};
}
