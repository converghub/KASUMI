// Independent of the pressure solver.  Only the original binary64 fields and
// a serialized witness cross the verifier boundary.  The legacy reference
// routines are compiled into the same library for differential tests.
#include "cascade_band_integer.cpp"
#include <array>
#include <exception>
#include <memory>
#include <thread>

namespace adaptive {
using namespace integer_band;

template<class Job>
void partition(int count, int requested, Job job) {
    const int workers=std::min(count,requested);
    if(workers==1){job(0,0,count);return;}
    std::vector<std::thread> pool;
    pool.reserve(workers-1);
    std::vector<std::exception_ptr> errors(workers);
    auto block=[&](int id){
        try{job(id,id*count/workers,(id+1)*count/workers);}
        catch(...){errors[id]=std::current_exception();}
    };
    try{
        for(int i=1;i<workers;++i)pool.emplace_back(block,i);
    }catch(...){for(auto& w:pool)w.join();throw;}
    block(0);
    for(auto& w:pool)w.join();
    for(auto& err:errors)if(err)std::rethrow_exception(err);
}

inline U ceil_shift(U value,int j){
    return (value>>j)+U(bool(value&((U(1)<<j)-1)));
}

// Continuous-density path: compute the exact truncated quotient of
// |2^65 * gradient / D| and retain the nonzero-remainder flag.
// 0 < D <= 2^105, so the doubled remainder always fits in 128 bits.
inline I scaled_gradient(I gradient,U d,bool& rem){
    const U g=mag(gradient),lo=g<<65,hi=g>>63;
    U q=0,r=hi;
    if(!hi){q=lo/d;r=lo%d;}
    else{
        guard(hi<d,"gradient quotient overflow");
        for(int j=127;j>=0;--j){
            r=2*r+((lo>>j)&1);
            const bool carry=r>=d;
            if(carry)r-=d;
            q=q*2+U(carry);
        }
    }
    guard(!(q>>127),"gradient quotient overflow");
    rem=r!=0;
    return gradient<0?-I(q):I(q);
}

struct RealTotals {
    // Edges carry D=(rho_i+rho_j)*2^64.  Both positive factors are
    // rounded UP, leaving 36 bits before squaring and 24 in the weight.
    // Each term <= 2^96; fewer than 2^27 terms.  2*(128-36)+105-24 < 320.
    static constexpr int bins=320;
    U sum[3][bins]={},face=0;
    void square(int group,U value,U d){
        const int j=std::max(0,bits(value)-36),k=std::max(0,bits(d)-24);
        const U v=ceil_shift(value,j);
        sum[group][2*j+k]+=v*v*ceil_shift(d,k);
    }
    void edge(U d,I gradient,I diff,I H,I mult){
        bool remainder;
        const I a=add(diff,scaled_gradient(gradient,d,remainder));
        const U delta=mag(a)+U(remainder);
        const U bal=mag(sub(mul(mult,a),H))+(remainder?U(mult):0);
        face=std::max(face,delta);
        square(0,bal,d);square(1,mag(H),d);square(2,delta,d);
    }
};

// Exact product sums for the signed pressure-work interval.  Keep two
// unsigned totals instead of adding mixed signs into a signed accumulator.
// The largest addend is <= 2^127 * 2^127 * 2^105. There are fewer than
// 2^28 addends, hence 512 bits are ample. No division by a density occurs.
struct Nat {
    U a[4]={};
    static U high(U x,U y){
        const L x0=L(x),x1=L(x>>64),y0=L(y),y1=L(y>>64);
        const U mid=U(x1)*y0+((U(x0)*y0)>>64);
        return U(x1)*y1+(mid>>64)+((L(mid)+U(x0)*y1)>>64);
    }
    void append(U low,U middle,U top){
        a[0]+=low;
        const U carry=a[0]<low;
        a[1]+=middle;
        const U prev=a[1]<middle;
        a[1]+=carry;
        const U next=prev+(a[1]<carry);
        a[2]+=top;
        a[3]+=a[2]<top;
        a[2]+=next;
        a[3]+=a[2]<next;
    }
    void product(U x,U y,U z=1){
        if(!x||!y||!z)return;
        const U lo=x*y,hi=high(x,y);
        if(z==1){append(lo,hi,0);return;}
        const U v=high(lo,z),middle=v+hi*z;
        append(lo*z,middle,high(hi,z)+(middle<v));
    }
    void merge(const Nat& other){
        append(other.a[0],other.a[1],other.a[2]);
        a[3]+=other.a[3];
    }
};

struct Work {
    // Positive and negative parts of -F*D0, q^2 and |q| by color, then
    // squared witness divergence and a reaction endpoint numerator.
    Nat acc[8];
    double maxSigma=0.,maxRho=0.,minRho=std::numeric_limits<double>::infinity();
    void row(int color,I q,U rho){
        const U a=mag(q);
        acc[2+2*color].product(a,a,rho);
        acc[3+2*color].product(a,rho);
    }
    void linear(I f,I x,U factor=1){
        acc[(f<0)==(x<0)].product(mag(f),mag(x),factor);
    }
    void merge(const Work& w){
        for(int j=0;j<8;++j)acc[j].merge(w.acc[j]);
        maxSigma=std::max(w.maxSigma,maxSigma);maxRho=std::max(w.maxRho,maxRho);
        minRho=std::min(w.minRho,minRho);
    }
    void output(L* dest,double* extrema)const{
        for(int j=0;j<8;++j)for(int k=0;k<4;++k)put(dest,4*j+k,acc[j].a[k]);
        extrema[0]=minRho;extrema[1]=maxRho;extrema[2]=maxSigma;
    }
};

struct alignas(128) Part {
    Mass mass;
    Totals total;
    RealTotals real;
    Work work;
    double least=std::numeric_limits<double>::infinity();
};
constexpr int realWords=2*(1+3*RealTotals::bins),extra=realWords+64;
constexpr int words=2*(Totals::headers+Totals::groups*Totals::bins);

struct Workspace {
    Grid g;
    int workers;
    std::unique_ptr<I[]> q,pressure,rows,plane;
    std::unique_ptr<unsigned char[]> label;
    std::unique_ptr<U[]> density;
    std::vector<Part> parts;

    Workspace(Grid grid,int threads):g(grid),workers(std::min(g.a,threads)){
        guard(threads>=1 && threads<=64,"worker count");
        q.reset(new I[g.n]);pressure.reset(new I[g.n]);
        rows.reset(new I[g.a*g.b]);plane.reset(new I[g.a]);
        label.reset(new unsigned char[g.n]);
        parts.resize(workers);
    }
    Mass reduce()const{
        Mass t;
        for(const auto& part:parts){
            t.Q=add(t.Q,part.mass.Q);
            t.clipped+=part.mass.clipped;
            t.positive+=part.mass.positive;
        }
        return t;
    }
    // Construct the same spread or support H as the scalar generator.
    // Parallel slices own their x planes. In-plane contributions are
    // scattered, whereas verification gathers all six incident faces.
    void generate(D sig,D p,D f,L* h,int count,const std::uint32_t* slots,D seed){
        const int m=g.m,n=g.n,b=g.b,c=g.c,F=g.F;
        guard(sig&&p&&f&&h,"null generation input");
        guard(count>=0 && count<=3*n && (!count||(slots&&seed)),"predictor size");
        partition(g.a,workers,[&](int id,int lo,int hi){
            Mass t;
            for(int i=lo*m;i<hi*m;++i){
                const I left=i<m?0:lift(f[i-m],F);
                if(i>=n-m)guard(f[i]==0.,"wall flux");
                q[i]=sub(sub(left,lift(f[i],F)),t.include(sig[i],p[i],F));
            }
            for(int x=lo;x<hi;++x)for(int y=0;y<b;++y){
                int off=y+1<b?c:c-m;
                for(int z=0,i=x*m+y*c;z<c;++z,++i){
                    const int j=i+off,k=i+(z+1<c?1:1-c);
                    const I fy=lift(f[n+i],F),fz=lift(f[2*n+i],F);
                    q[i]=sub(sub(q[i],fy),fz);
                    q[j]=add(q[j],fy);q[k]=add(q[k],fz);
                }
            }
            parts[id].mass=t;
        });
        const Mass t=reduce();
        const I K=t.k(),mult=mul(K,m);
        std::vector<I> initial(count);
        for(int l=0;l<count;++l){
            guard(slots[l]<std::uint32_t(3*n),"predictor face");
            const int i=slots[l]%n,axis=slots[l]/n;
            guard(axis || i<n-m,"wall predictor");
            const int j=axis==0?i+m:axis==1?(i%m<m-c?i+c:i+c-m):(i%c+1<c?i+1:i+1-c);
            Binary a(seed[l]);
            bool loss=false;
            const I w=initial[l]=Binary::shift(a.m,a.e+F,a.negative,loss);
            q[i]=add(q[i],w);q[j]=sub(q[j],w);
        }
        partition(g.a,workers,[&](int,int lo,int hi){
            for(int x=lo;x<hi;++x){
                I sum=0;
                for(int y=0;y<b;++y){
                    I line=0;
                    for(int i=x*m+y*c;i<x*m+(y+1)*c;++i){
                        q[i]=add(mul(K,q[i]),sig[i]>0.?t.Q:0);
                        line=add(line,q[i]);
                    }
                    rows[x*b+y]=line;sum=add(sum,line);
                }
                plane[x]=sum;
            }
        });
        I prefix=0;
        for(int x=0;x<g.a;++x){
            prefix=add(prefix,plane[x]);
            pressure[x]=sub(0,prefix);
        }
        guard(!prefix,"distributed root");
        partition(g.a,workers,[&](int,int lo,int hi){
            for(int x=lo;x<hi;++x){
                I lines=0;
                for(int y=0;y<b;++y){
                    const I row=rows[x*b+y];
                    lines=add(lines,row);
                    const I hy=sub(mul(y+1,plane[x]),mul(b,lines));
                    I terms=0;
                    for(int z=0,i=x*m+y*c;z<c;++z,++i){
                        terms=add(terms,q[i]);
                        put(h,i,U(pressure[x]));
                        put(h,n+i,U(hy));
                        put(h,2*n+i,U(sub(mul((z+1)*b,row),mul(m,terms))));
                    }
                }
            }
        });
        for(int l=0;l<count;++l){
            const int k=slots[l];
            put(h,k,U(add(get(h,k),mul(mult,initial[l]))));
        }
    }

    template<bool continuous>
    void verify(D rho,D sig,D u,D p,D f,int contrast,int middle,int mode,
                const L* h,L* out,int slots,L *var,int vslots,double* least){
        guard(rho&&sig&&u&&p&&f&&h&&out&&least,"null verification input");
        guard(slots==words && var&&vslots==extra,"certificate length");
        guard(mode>=0&&mode<=2 && (continuous || (middle>=1&&middle<=contrast&&contrast<=100000000)),
              "certificate parameters");
        if(continuous && !density)density.reset(new U[g.n]);
        const int m=g.m,n=g.n,b=g.b,c=g.c,F=g.F;
        partition(g.a,workers,[&](int id,int lo,int hi){
            Part& part=parts[id];
            part=Part{};
            for(int i=lo*m;i<hi*m;++i){
                if constexpr(continuous){
                    guard(rho[i]>=0x1p-12 && rho[i]<=1.e12,"density scale");
                    density[i]=U(lift(rho[i],64));
                }else{
                    if(rho[i]==1.)label[i]=0;
                    else if(rho[i]==middle)label[i]=1;
                    else if(rho[i]==contrast)label[i]=2;
                    else guard(false,"unlisted density");
                }
                pressure[i]=lift(p[i],F);
                q[i]=part.mass.include(sig[i],p[i],F);
                if(sig[i]>0.)part.least=std::min(part.least,sig[i]);
                part.work.minRho=std::min(part.work.minRho,rho[i]);
                part.work.maxRho=std::max(part.work.maxRho,rho[i]);
                part.work.maxSigma=std::max(part.work.maxSigma,sig[i]);
            }
        });
        const Mass t=reduce();
        guard(mode!=2 || t.positive==n,"reaction needs positive storage");
        const I factor=mode==1?m:1,mult=mode==2?1:mul(factor,t.k());
        const I offset=mode==2?0:mul(factor,t.Q);
        partition(g.a,workers,[&](int id,int lo,int hi){
            auto& stats=parts[id].total;
            auto& real=parts[id].real;
            auto& work=parts[id].work;
            // Reuse lifted incoming values only within this verification.
            // No prefixes, support slots or provisional loads are read.
            std::unique_ptr<I[]> fx(new I[m]),fy(new I[c]);
            for(int j=0;j<m;++j)fx[j]=lo?lift(f[(lo-1)*m+j],F):0;
            auto edge=[&](int i,int j,int k,I loaded){
                const I H=get(h,k);
                const I diff=sub(loaded,lift(u[k],F));
                const I grad=sub(pressure[j],pressure[i]);
                if constexpr(continuous){
                    const U d=density[i]+density[j];
                    real.edge(d,grad,diff,H,mult);
                    work.linear(loaded,diff,d);
                    work.linear(loaded,grad,U(1)<<65);
                }else{
                    const int a=label[i],v=label[j],hi=std::max(a,v);
                    const int type=(hi*(hi+1))/2+std::min(a,v);
                    const int d=int(rho[i])+int(rho[j]);
                    const I d0=add(mul(d,diff),mul(2,grad));
                    work.linear(loaded,d0);
                    const I bal=sub(mul(mult,d0),mul(d,H));
                    stats.maximum[type]=std::max(stats.maximum[type],mag(d0));
                    stats.square(type,mag(bal));stats.square(type+6,mag(H));stats.square(type+12,mag(d0));
                }
            };
            for(int x=lo;x<hi;++x){
                for(int z=0;z<c;++z)fy[z]=lift(f[n+(x+1)*m-c+z],F);
                for(int y=0;y<b;++y){
                    const int yi=y? -c:m-c;
                    const int yj=y+1<b?c:c-m;
                    I fz=lift(f[2*n+x*m+(y+1)*c-1],F);
                    for(int z=0,i=x*m+y*c;z<c;++z,++i){
                        const int a=y*c+z;
                        const I X=lift(f[i],F),Y=lift(f[n+i],F),Z=lift(f[2*n+i],F);
                        if(x+1==g.a)guard(!X && u[i]==0. && !get(h,i),"wall flux");
                        const I r=sub(add(add(sub(fx[a],X),sub(fy[z],Y)),sub(fz,Z)),q[i]);
                        fx[a]=X;fy[z]=Y;fz=Z;
                        stats.residual=std::max(stats.residual,mag(r));
                        work.row((x+y+z)&1,r,continuous?density[i]:U(int(rho[i])));
                        if(mode==2){
                            stats.square(18,mag(r)+U(t.clipped!=0));
                            guard(!get(h,i)&&!get(h,n+i)&&!get(h,2*n+i),"nonzero reaction witness");
                        }else{
                            I bh=sub(x?get(h,i-m):0,get(h,i));
                            bh=add(bh,sub(get(h,n+i+yi),get(h,n+i)));
                            bh=add(bh,sub(get(h,2*n+i+(z?-1:c-1)),get(h,2*n+i)));
                            guard(bh==add(mul(mult,r),sig[i]>0.?offset:0),"witness row mismatch");
                            if(t.positive==n){
                                work.acc[6].product(mag(bh),mag(bh));
                                const U a=mag(r)+U(t.clipped!=0);
                                work.acc[7].product(a,a);
                            }
                        }
                        if(x+1<g.a)edge(i,i+m,i,X);
                        edge(i,i+yj,n+i,Y);
                        edge(i,i+(z+1<c?1:1-c),2*n+i,Z);
                    }
                }
            }
        });
        Totals stats;
        RealTotals real;
        Work work;
        *least=std::numeric_limits<double>::infinity();
        for(auto& part:parts){
            *least=std::min(*least,part.least);
            work.merge(part.work);
            stats.residual=std::max(stats.residual,part.total.residual);
            for(int i=0;i<6;++i)stats.maximum[i]=std::max(stats.maximum[i],part.total.maximum[i]);
            for(int i=0;i<Totals::groups;++i)for(int j=0;j<Totals::bins;++j)
                stats.sum[i][j]+=part.total.sum[i][j];
            if constexpr(continuous){
                real.face=std::max(real.face,part.real.face);
                for(int i=0;i<3;++i)for(int j=0;j<RealTotals::bins;++j)
                    real.sum[i][j]+=part.real.sum[i][j];
            }
        }
        stats.output(t,mult,out);
        work.output(var+realWords,least+1);
        if constexpr(continuous){
            put(var,0,real.face);
            for(int i=0;i<3;++i)for(int j=0;j<RealTotals::bins;++j)
                put(var,1+i*RealTotals::bins+j,real.sum[i][j]);
        }
    }
};

// Only grid metadata and the current density/storage fields are visible.
// Exterior values are validated by the solver against the fixed profile.
void inspect(Grid g,int first,int width,double contrast,double sigma,D rho,D sig,double* out){
    guard(first>=1 && first<g.a && width>=2 && width<=g.a-first-1 && rho&&sig&&out,"inspection");
    int faces=0,cells=0,changed=0,mixture=0,side=0,backward=0;
    double largest=0.,middle=1.;
    bool triple=contrast>=1.&&contrast<=1.e8&&int(contrast)==contrast;
    const int a=first*g.m,b=(first+width)*g.m;
    for(int x=0;x<g.a;++x){
        const double ref=(x-first<width/2?1.:contrast);
        for(int y=0;y<g.b;++y){
            const int dy=y+1<g.b?g.c:g.c-g.m;
            for(int z=0,i=x*g.m+y*g.c;z<g.c;++z,++i){
                const double v=rho[i],s=sig[i];
                guard(v>=1.e-12&&v<=1.e12&&s>=0.&&s<=1.e12,"nonphysical coefficient");
                if(triple&&v!=1.&&v!=contrast){
                    if(v<1. || v>contrast || int(v)!=v || (middle!=1.&&middle!=v))triple=false;
                    else middle=v;
                }
                if(i<a||i>=b)continue;
                changed+=v!=ref||s!=sigma;
                mixture+=v!=1.&&v!=contrast;
                largest=std::max(largest,v*s);
                cells+=v*s!=ref*sigma;
                const int lateral=int(v!=rho[i+dy])+int(v!=rho[i+(z+1<g.c?1:1-g.c)]);
                side+=lateral;
                backward+=i+g.m<b && v>rho[i+g.m];
                faces+=lateral+int(i+g.m<b&&v!=rho[i+g.m]);
            }
        }
    }
    out[0]=faces;out[1]=cells;out[2]=changed;out[3]=mixture;out[4]=side;
    out[5]=largest;out[6]=triple?middle:0.;out[7]=backward;
}
} // namespace adaptive

extern "C" {
void* adaptive_init(int x,int y,int z,int F,int threads)try{
    return new adaptive::Workspace({x,y,z,F},threads);
}catch(const std::exception& e){integer_band::error=e.what();return nullptr;}
void adaptive_free(void* p){delete static_cast<adaptive::Workspace*>(p);}
int adaptive_inspect(int x,int y,int z,int a,int w,double c,double s,adaptive::D rho,adaptive::D sig,
                     double* out)try{
    adaptive::inspect({x,y,z,96},a,w,c,s,rho,sig,out);return 0;
}catch(const std::exception& e){integer_band::error=e.what();return 1;}
int adaptive_generate(void* ptr,adaptive::D sig,adaptive::D p,adaptive::D f,adaptive::L* h,int count,
                      const std::uint32_t* slots,adaptive::D seed)try{
    adaptive::guard(ptr,"null workspace");
    static_cast<adaptive::Workspace*>(ptr)->generate(sig,p,f,h,count,slots,seed);return 0;
}catch(const std::exception& e){integer_band::error=e.what();return 1;}
int adaptive_verify(void* ptr,adaptive::D rho,adaptive::D sig,adaptive::D u,adaptive::D p,adaptive::D f,
                    int contrast,int middle,int mode,const adaptive::L* h,adaptive::L* out,int slots,
                    adaptive::L* var,int vslots,double* least)try{
    adaptive::guard(ptr,"null workspace");
    auto& w=*static_cast<adaptive::Workspace*>(ptr);
    if(middle==0)w.verify<true>(rho,sig,u,p,f,contrast,middle,mode,h,out,slots,var,vslots,least);
    else w.verify<false>(rho,sig,u,p,f,contrast,middle,mode,h,out,slots,var,vslots,least);
    return 0;
}catch(const std::exception& e){integer_band::error=e.what();return 1;}
}
