// Exact signed work of *stored* binary64 arrays. No FFT, no solver
// state, no reference solution and no floating-point reductions.
// Bin products by the sum of their biased exponents. Both subnormal
// significands and normals then use the same shift e1+e2-2150.
#include <algorithm>
#include <cstdint>
#include <cstring>
#include <limits>
#include <vector>

namespace work_band {
using U=__uint128_t;
using L=std::uint64_t;
using D=const double*;
constexpr int groups=20,bins=4096;
static_assert(sizeof(double)==8 && std::numeric_limits<double>::is_iec559);
struct Scalar {
    L mag;
    int exp;
    bool neg;
    explicit Scalar(double x){
        L u;
        std::memcpy(&u,&x,8);
        neg=u>>63;
        exp=int((u>>52)&2047);
        if(exp==2047)throw 1;
        mag=(u&((L(1)<<52)-1))+(exp?L(1)<<52:0);
        exp=std::max(1,exp);
    }
};
// Signed value = hi*2^128 + lo. Low word overflow is intentional.
// At most 3*3*32,000,000 entries less than 2^107 per bin, hence
// the signed high word cannot overflow even for repeated exponents.
struct Wide {
    U lo=0;
    std::int64_t hi=0;
    void add(U v,bool negative){
        if(negative){
            hi-=std::int64_t(lo<v);
            lo-=v;
        }else{
            lo+=v;
            hi+=std::int64_t(lo<v);
        }
    }
};
struct Sums {
    std::vector<Wide> table;
    Sums():table(groups*bins){}
    void cross(int group,const Scalar& a,const Scalar& b,bool subtract=false,int twice=0){
        const bool sign=(a.neg!=b.neg)!=subtract;
        table[group*bins+a.exp+b.exp].add((U(a.mag)*b.mag)<<twice,sign);
    }
    void square(int group,const Scalar& a){
        table[group*bins+2*a.exp].add(U(a.mag)*a.mag,false);
    }
    void store(L* out)const{
        for(int k=0;k<groups*bins;++k){
            out[3*k]=L(table[k].lo);
            out[3*k+1]=L(table[k].lo>>64);
            out[3*k+2]=L(table[k].hi);
        }
    }
};
int run(int x,int y,int z,D rho,D u,D p,D f,int middle,int high,L* result,int slots){
    if(x<2||x>4096||y<2||y>2048||z<2||z>2048||L(x)*y*z>32000000 ||
       !rho||!u||!p||!f||!result||slots!=groups*bins*3||middle<1||
       middle>high||high>100000000)return 2;
    const int m=y*z,n=m*x;
    std::vector<unsigned char> label(n);
    Sums sum;
    for(int i=0;i<n;++i){
        if(rho[i]==1.)label[i]=0;
        else if(rho[i]==middle)label[i]=1;
        else if(rho[i]==high)label[i]=2;
        else return 3;
        if(i>=n-m && (u[i]!=0. || f[i]!=0.))return 4;
    }
    for(int i=0;i<n;++i){
        const Scalar a(p[i]);
        sum.square(19,a);
        const int next[3]={i+m,i%m<m-z?i+z:i+z-m,i%z<z-1?i+1:i+1-z};
        for(int d=0;d<3;++d){
            const int j=next[d];
            if(j>=n)continue;
            const int h=std::max(label[i],label[j]);
            const int g=h*(h+1)/2+std::min(label[i],label[j]);
            const Scalar b(p[j]),v(u[d*n+i]),w(f[d*n+i]);
            sum.square(g,v);
            sum.square(6+g,w);
            sum.square(12+g,a);
            sum.square(12+g,b);
            sum.cross(12+g,a,b,true,1);
            sum.cross(18,v,b);
            sum.cross(18,v,a,true);
        }
    }
    sum.store(result);
    return 0;
}
} // namespace work_band

extern "C" int integer_work(int x,int y,int z,work_band::D rho,work_band::D u,work_band::D p,
                            work_band::D f,int middle,int high,work_band::L* result,int slots)try{
    return work_band::run(x,y,z,rho,u,p,f,middle,high,result,slots);
}catch(...){return 1;}
