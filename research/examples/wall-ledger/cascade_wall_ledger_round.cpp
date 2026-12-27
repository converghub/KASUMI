// Optional independent check against the host binary32 and _Float16 types.
// Build *this file only* in a dedicated test executable, without fast math.
#define main ledger_cli_main
#include "cascade_wall_ledger.cpp"
#undef main
#include <random>

namespace {
static_assert(sizeof(_Float16)==2);
Term asTerm(float x){return term(std::bit_cast<uint32_t>(x));}
bool equal(Term x,Term y){return x.m==y.m&&x.e==y.e;}

struct Counts {
    uint64_t trials=0,finite=0,overflow=0,differences=0,additions=0,ordered=0;
    void test(uint16_t hv,uint32_t a,uint32_t b){
        if((hv&0x7c00)==0x7c00)return;
        float h=float(std::bit_cast<_Float16>(hv));
        float pa=std::bit_cast<float>(a),pb=std::bit_cast<float>(b);
        if(!std::isfinite(pa)||!std::isfinite(pb))return;
        ++trials;
        const auto p=term(a),q=term(b),u=normalize32({half24(hv),-24});
        require(equal(u,asTerm(h)),"exact half conversion differs");
        float diff=pa-pb;
        float current=h+diff;
        if(std::isfinite(diff)){
            auto d=plus32(p,{-q.m,q.e});
            require(equal(d,asTerm(diff)),"binary32 pressure difference differs");
            ++differences;
            require(equal(plus32(u,d),asTerm(current)),"binary32 velocity sum differs");
            ++additions;
        }
        _Float16 saved=_Float16(current);
        bool accepted=true;
        I value=0;
        try{value=replay(half24(hv),p,q);}
        catch(const std::exception&){accepted=false;}
        require(accepted==std::isfinite(float(saved)),"binary16 overflow decisions differ");
        if(!accepted){++overflow;return;}
        ++finite;
        require(value==half24(std::bit_cast<uint16_t>(saved)),"binary16 store differs");
        // Check the two alternative associations in the input envelope.
        if(std::abs(h)>=512.f||std::abs(float(saved))>=512.f)return;
        for(int k=0;k<2;++k){
            const auto first=k?Term{-q.m,q.e}:p,second=k?p:Term{-q.m,q.e};
            float tmp=k?h-pb:h+pa;
            float alt=k?tmp+pa:tmp-pb;
            auto z=plus32(plus32(u,first),second);
            require(equal(z,asTerm(alt)),"alternative binary32 result differs");
            bool agrees=z.e+width(z.m)<=10&&storeHalf(z)==value;
            require(agrees==(_Float16(alt)==saved),"alternative agreement differs");
            require(Orders::smaller(z,asTerm(current))==(std::abs(alt)<std::abs(current)),
                    "ordering the candidate magnitudes differs");
            ++ordered;
        }
    }
};
} // namespace

int main()try{
    require(std::fegetround()==FE_TONEAREST,"use round-to-nearest");
    Counts counts;
    for(uint32_t h=0;h<65536;++h){
        counts.test(h,0,0);counts.test(h,1,0);counts.test(h,0,1);
        if((h&0x7c00)==0x7c00)continue;
        auto low=std::bit_cast<_Float16>(uint16_t(h));
        auto high=std::bit_cast<_Float16>(uint16_t(h+1));
        if(std::isfinite(float(high))){
            // Halfway to the next finite value, with a one-float step
            // on either side. Adding in binary32 can itself round first.
            auto center=std::bit_cast<uint32_t>((float(high)-float(low))/2);
            for(int step=-1;step<=1;step++)counts.test(h,center+step,0);
        }
    }
    std::mt19937 gen(1847);
    for(int i=0;i<2000000;++i){
        auto h=uint16_t(gen());
        uint32_t a=gen(),b=gen();
        if(i&1){
            a=(a&0x807fffff)|((gen()%145+1)<<23);
            b=(b&0x807fffff)|((gen()%145+1)<<23);
        }
        counts.test(h,a,b);
    }
    std::cout<<"finite inputs "<<counts.trials<<"\n"
             <<"finite differences "<<counts.differences<<"\n"
             <<"finite additions "<<counts.additions<<"\n"
             <<"finite stores "<<counts.finite<<"\n"
             <<"overflowing stores "<<counts.overflow<<"\n"
             <<"alternate associations "<<counts.ordered<<"\n";
    return 0;
}
catch(const std::exception& e){std::cerr<<"wall rounding test: "<<e.what()<<"\n";return 1;}
