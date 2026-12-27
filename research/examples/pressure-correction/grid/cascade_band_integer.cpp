// A posteriori hypercircle certificate for a stored pressure and flux.
// Independent of the Krylov/FFT implementation.  No floating arithmetic
// in the witness equations. Inputs are exact binary64 values.
// The witness is 3*N signed 128-bit integers, serialized in low,high
// uint64 pairs. Overflows, unsupported inputs or failed rows reject it.
#include <algorithm>
#include <cstdint>
#include <cstring>
#include <limits>
#include <stdexcept>
#include <vector>
#include <string>

namespace integer_band {
using I=__int128_t;
using U=__uint128_t;
using L=std::uint64_t;
using D=const double*;
static_assert(std::numeric_limits<double>::is_iec559 && sizeof(double)==8);
static_assert(sizeof(I)==16 && sizeof(L)==8);
inline void guard(bool q, const char* why) { if(!q)throw std::domain_error(why); }
inline I add(I a,I b){I v;guard(!__builtin_add_overflow(a,b,&v),"integer addition overflow");return v;}
inline I sub(I a,I b){I v;guard(!__builtin_sub_overflow(a,b,&v),"integer subtraction overflow");return v;}
inline I mul(I a,I b){I v;guard(!__builtin_mul_overflow(a,b,&v),"integer product overflow");return v;}
inline U mag(I v){return v<0?U(0)-U(v):U(v);}
inline int bits(U v){
    const L hi=L(v>>64);
    return hi?128-__builtin_clzll(hi):v?64-__builtin_clzll(L(v)):0;
}
inline void put(L* out,int i,U v){out[2*i]=L(v);out[2*i+1]=L(v>>64);}
inline I get(const L* src,int i){
    const U x=U(src[2*i])|(U(src[2*i+1])<<64);
    I v;
    std::memcpy(&v,&x,16);
    return v;
}
struct Binary {
    L m;
    int e;
    bool negative;
    explicit Binary(double x){
        L u;
        std::memcpy(&u,&x,8);
        int d=int((u>>52)&2047);
        guard(d<2047,"nonfinite input");
        m=(u&((L(1)<<52)-1))+(d?L(1)<<52:0);
        e=d?d-1075:-1074;
        negative=u>>63;
    }
    static I shift(U m,int d,bool negative,bool& clipped){
        if(!m)return 0;
        if(d>=0){
            guard(d<=126 && bits(m)+d<=127,"integer scale overflow");
            m<<=d;
        }else if(d<=-128){clipped=true;return 0;}
        else{
            if(m&((U(1)<<(-d))-1))clipped=true;
            m>>=-d;
        }
        return negative?-I(m):I(m);
    }
    // Q=trunc(2^F*s*p) using the exact product of two significands.
    I product(const Binary& s,int F,bool& clipped)const{
        return shift(U(m)*s.m,e+s.e+F,negative!=s.negative,clipped);
    }
};
inline I lift(double v,int F){
    Binary x(v);
    bool clipped=false;
    I r=Binary::shift(x.m,x.e+F,x.negative,clipped);
    guard(!clipped,"integer scale too small");
    return r;
}
struct Grid{
    int a,b,c,m,n,F;
    Grid(int x,int y,int z,int precision):a(x),b(y),c(z),F(precision){
        guard(x>=2&&x<=4096&&y>=2&&y<=2048&&z>=2&&z<=2048&&
              L(x)*y*z<=32000000&&F>=0&&F<=120,"integer grid");
        m=b*c;n=m*a;
    }
    int index(int x,int y,int z) const{return x*m+y*c+z;}
    // Iterate once over physical oriented faces, excluding x wall slots.
    template<typename Fn> void edges(Fn fn)const{
        for(int x=0;x<a;++x)for(int y=0;y<b;++y)for(int z=0;z<c;++z){
            const int i=index(x,y,z);
            if(x+1<a)fn(i,i+m,i);
            fn(i,(y+1<b)?i+c:i+c-m,n+i);
            fn(i,(z+1<c)?i+1:i+1-c,2*n+i);
        }
    }
};
struct Mass {
    I Q=0;
    int positive=0,clipped=0;
    I include(double s,double p,int F){
        const Binary a(s),b(p);
        guard(!a.negative || !a.m,"negative storage");
        positive+=(a.m!=0);
        bool loss=false;
        I q=b.product(a,F,loss);
        Q=add(Q,q);
        clipped+=loss;
        return q;
    }
    int k()const{return std::max(1,positive);}
};

void generate(Grid g,D sig,D p,D f,int mode,L* h,int count,const std::uint32_t* slots,D seed){
    const int n=g.n,m=g.m;
    guard(sig&&p&&f&&h,"null witness input");
    if(mode==2){
        guard(!count,"reaction seed");
        for(int i=0;i<n;++i)guard(sig[i]>0.,"reaction needs positive storage");
        std::fill_n(h,6*n,L(0));
        return;
    }
    Mass t;
    std::vector<I> r(n);
    for(int i=0;i<n;++i){
        r[i]=sub(0,t.include(sig[i],p[i],g.F));
        if(i>=n-m)guard(f[i]==0.,"nonzero wall");
    }
    g.edges([&](int i,int j,int k){
        I q=lift(f[k],g.F);
        r[i]=sub(r[i],q);r[j]=add(r[j],q);
    });
    guard(count>=0 && count<=3*n && (!count||(slots&&seed&&mode==1)),"witness predictor");
    std::vector<I> initial(count);
    for(int l=0;l<count;++l){
        guard(slots[l]<std::uint32_t(3*n),"predictor face");
        const int i=slots[l]%n,axis=slots[l]/n;
        guard(axis || i<n-m,"wall predictor");
        const int j=axis==0?i+m:axis==1?(i%m<m-g.c?i+g.c:i+g.c-m)
                                      :(i%g.c+1<g.c?i+1:i+1-g.c);
        Binary a(seed[l]);
        bool loss=false;
        const I w=initial[l]=Binary::shift(a.m,a.e+g.F,a.negative,loss);
        r[i]=add(r[i],w);
        r[j]=sub(r[j],w);
    }
    for(int i=0;i<n;++i)r[i]=add(mul(t.k(),r[i]),sig[i]>0.?t.Q:0);
    if(mode==0){
        // Tree directed from the origin. H/(K*2^F).
        std::fill_n(h,6*n,L(0));
        for(int i=n-1;i>0;--i){
            const int d=i%g.c?2:i%m?1:0;
            const int j=i-(d==2?1:d?g.c:m);
            put(h,d*n+j,U(r[i]));
            r[j]=add(r[j],r[i]);
        }
        guard(r[0]==0,"tree root");
        return;
    }
    guard(mode==1,"unknown lift");
    // Spread the correction over parallel paths. H/(K*m*2^F).
    // Prefix differences transport r-rowmean, rowmean-planemean,
    // planemean, respectively. x,y,z do not wrap in this witness.
    std::vector<I> rows(g.b);
    I prefix=0;
    for(int x=0;x<g.a;++x){
        I plane=0;
        for(int y=0;y<g.b;++y){
            const int i=g.index(x,y,0);
            I row=0;
            for(int z=0;z<g.c;++z)row=add(row,r[i+z]);
            rows[y]=row;
            plane=add(plane,row);
        }
        prefix=add(prefix,plane);
        const I Hx=sub(0,prefix);
        I lines=0;
        for(int y=0;y<g.b;++y){
            const int i=g.index(x,y,0);
            lines=add(lines,rows[y]);
            const I Hy=sub(mul(y+1,plane),mul(g.b,lines));
            I terms=0;
            for(int z=0;z<g.c;++z){
                terms=add(terms,r[i+z]);
                const I Hz=sub(mul((z+1)*g.b,rows[y]),mul(m,terms));
                put(h,i+z,U(Hx));
                put(h,n+i+z,U(Hy));
                put(h,2*n+i+z,U(Hz));
            }
        }
    }
    guard(!prefix,"distributed root");
    const I mult=mul(t.k(),m);
    for(int l=0;l<count;++l){
        const int k=slots[l];
        put(h,k,U(add(get(h,k),mul(mult,initial[l]))));
    }
}

// Sum upper bounds by shift, so each entry retains 48 significant bits.
// Each bin has at most 3*32,000,000 terms of at most 2^96.
struct Totals {
    static constexpr int headers=12,groups=19,bins=128;
    U sum[groups][bins]={};
    U maximum[6]={},residual=0;
    void square(int group,U value){
        int j=std::max(0,bits(value)-48);
        U rounded=(value>>j)+U(bool(value&((U(1)<<j)-1)));
        sum[group][j]+=rounded*rounded;
    }
    void output(const Mass& s,I mult,L* out)const{
        put(out,0,s.positive);put(out,1,s.clipped);put(out,2,mag(s.Q));
        put(out,3,residual);put(out,4,U(mult));
        for(int j=0;j<6;++j)put(out,5+j,maximum[j]);
        put(out,11,s.Q<0);
        for(int j=0;j<groups;++j)for(int k=0;k<bins;++k)
            put(out,headers+j*bins+k,sum[j][k]);
    }
};
void verify(Grid g,D rho,D sig,D u,D p,D f,int density,int middle,int mode,const L* h,L* out,int slots){
    guard(rho&&sig&&u&&p&&f&&h&&out,"null verification input");
    guard(slots==2*(Totals::headers+Totals::groups*Totals::bins),"certificate size");
    guard(density>=1 && density<=100000000 && middle>=1 && middle<=density && (mode==0 || mode==1 || mode==2),"certificate model");
    const int n=g.n,m=g.m;
    Mass t;
    Totals stats;
    std::vector<I> mass(n),pressure(n);
    // Re-read the original binary64 fields. Recompute every divergence
    // from the stored incoming and outgoing faces, not from a prefix sum.
    for(int i=0;i<n;++i){
        guard(rho[i]==1. || rho[i]==middle || rho[i]==density,"unlisted density");
        mass[i]=t.include(sig[i],p[i],g.F);
        pressure[i]=lift(p[i],g.F);
    }
    guard(mode!=2 || t.positive==n,"reaction needs positive storage");
    const I factor=mode==1?m:1,mult=mode==2?1:mul(factor,t.k());
    for(int i=0;i<n;++i){
        const int x=i/m,y=(i%m)/g.c,z=i%g.c;
        const int prevY=y?i-g.c:i+m-g.c, prevZ=z?i-1:i+g.c-1;
        if(x+1==g.a)guard(u[i]==0.&&f[i]==0.&&!get(h,i),"wall flux");
        I q=sub(x?lift(f[i-m],g.F):0,lift(f[i],g.F));
        q=add(q,sub(lift(f[n+prevY],g.F),lift(f[n+i],g.F)));
        q=add(q,sub(lift(f[2*n+prevZ],g.F),lift(f[2*n+i],g.F)));
        q=sub(q,mass[i]);
        stats.residual=std::max(stats.residual,mag(q));
        if(mode==2){
            // h=0, t=(B f - Sigma p)/sigma in each positive cell.
            stats.square(18,mag(q)+U(t.clipped>0));
            guard(!get(h,i) && !get(h,n+i) && !get(h,2*n+i),"nonzero reaction witness");
            continue;
        }
        const I rhs=add(mul(mult,q),sig[i]>0.?mul(factor,t.Q):0);
        I check=sub(x?get(h,i-m):0,get(h,i));
        check=add(check,sub(get(h,n+prevY),get(h,n+i)));
        check=add(check,sub(get(h,2*n+prevZ),get(h,2*n+i)));
        guard(rhs==check,"witness row mismatch");
    }
    g.edges([&](int i,int j,int k){
        const int a=rho[i]==1.?0:rho[i]==middle?1:2;
        const int b=rho[j]==1.?0:rho[j]==middle?1:2;
        const int hi=std::max(a,b);
        const int type=(hi*(hi+1))/2+std::min(a,b);
        const int d=int(rho[i])+int(rho[j]);  // W=2/d
        const I H=get(h,k);
        const I diff=sub(lift(f[k],g.F),lift(u[k],g.F));
        const I D0=add(mul(d,diff),mul(2,sub(pressure[j],pressure[i])));
        const I balance=sub(mul(mult,D0),mul(d,H));
        stats.maximum[type]=std::max(stats.maximum[type],mag(D0));
        stats.square(type,mag(balance));
        stats.square(type+6,mag(H));
        stats.square(type+12,mag(D0));
    });
    stats.output(t,mult,out);
}
inline thread_local std::string error;
} // namespace integer_band

extern "C" {
const char* integer_error(){return integer_band::error.c_str();}
int integer_generate(int x,int y,int z,int precision,integer_band::D sig,integer_band::D p,
                     integer_band::D f,int mode,integer_band::L* out,
                     int count,const std::uint32_t* slots,integer_band::D seed)try{
    integer_band::generate({x,y,z,precision},sig,p,f,mode,out,count,slots,seed);
    return 0;
}catch(const std::exception& e){integer_band::error=e.what(); return 1;}
int integer_verify(int x,int y,int z,int precision,integer_band::D rho,integer_band::D sig,
                   integer_band::D u,integer_band::D p,integer_band::D f,int density,int middle,int mode,
                   const integer_band::L* h,integer_band::L* out,int slots)try{
    integer_band::verify({x,y,z,precision},rho,sig,u,p,f,density,middle,mode,h,out,slots);
    return 0;
}catch(const std::exception& e){integer_band::error=e.what();return 1;}
}
