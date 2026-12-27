#pragma once
#include <cmath>
#include <cstdint>
#include <limits>
#include <stdexcept>

// Express one binary32 output interval as integers times one fixed power
// of two. Each step is a normal, exactly representable binary32 number.
// No residual fractional tick may cause an extra collision update.
class FluidClock {
    static_assert(std::numeric_limits<float>::is_iec559 &&
                  std::numeric_limits<float>::digits==24);
    std::uint32_t left_;
    int exponent_;
    double limit_;
    unsigned taken_=0;
    float seconds(std::uint32_t n)const{return std::ldexp(float(n),exponent_);}
public:
    explicit FluidClock(float dt,double limit):limit_(limit){
        if(!(limit>0 && limit<=1 && dt>=0x1p-103f && std::isfinite(dt)))
            throw std::invalid_argument("Invalid flow interval or Courant limit");
        float m=std::frexp(dt,&exponent_);
        exponent_-=24;
        left_=std::uint32_t(std::ldexp(m,24));
    }
    explicit operator bool()const{return left_!=0;}
    float next(float rate){
        if(!left_ || !(rate>=0 && std::isfinite(rate)))
            throw std::invalid_argument("Invalid clock state or flow rate");
        // A product of two binary32 numbers is exact in binary64. Test
        // candidate tick counts by multiplication even right at the limit.
        auto fits=[&](std::uint32_t n){return double(seconds(n))*rate<=limit_;};
        std::uint32_t room=left_;
        if(!fits(room)){
            std::uint32_t lo=0,hi=room;
            while(hi-lo>1){
                std::uint32_t mid=(lo+hi)/2;
                if(fits(mid))lo=mid;
                else hi=mid;
            }
            room=lo;
        }
        if(!room || taken_>=256 || (left_+room-1)/room>256-taken_)
            throw std::runtime_error("Required flow update count exceeds 256");
        std::uint32_t parts=(left_+room-1)/room;
        std::uint32_t step=left_/parts;
        left_-=step;
        ++taken_;
        return seconds(step);
    }
};
