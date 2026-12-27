#include "Clock.hpp"
#include <array>
#include <cstdio>
#include <random>

static void require(bool ok){
    if(!ok)throw std::runtime_error("Clock regression");
}

int main(){
    FluidClock probe(.003f,.88);
    double t1=probe.next(625),t2=probe.next(416);
    require(!probe && t1+t2==.003f && t1*625<=.88 && t2*416<=.88);
    std::printf("Changing rate example %.17g + %.17g, error %.17g\n",t1,t2,t1+t2-.003f);
    FluidClock full(1.f,1.);
    for(int i=0;i<256;++i)require(full.next(256)==1.f/256);
    require(!full);
    bool rejected=false;
    try{FluidClock(1,1).next(std::nextafter(256.f,512.f));}
    catch(const std::runtime_error&){rejected=true;}
    require(rejected);
    std::mt19937 r(823);
    std::size_t samples=0;
    for(int i=0;i<10000;++i){
        float duration=std::ldexp(1.f+float(r()&0x7fffff)*0x1p-23f,int(r()%92)-42);
        double cap=.125+.875*double(r())/r.max();
        FluidClock test(duration,cap);
        double sum=0;
        unsigned count=0;
        while(test){
            float speed=float((r()%255u)*cap/duration);
            float dt=test.next(speed);
            require(dt>0 && double(dt)*speed<=cap);
            sum+=dt;
            ++count;
            ++samples;
        }
        require(sum==duration && count<=256);
    }
    std::printf("10000 exact periods, %zu accepted time steps, 256 and overflow tested\n",samples);
}
