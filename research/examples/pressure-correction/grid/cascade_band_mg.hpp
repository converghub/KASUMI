// Independent variable-coefficient geometric multigrid PCG comparator.
// Coarsen by pairs in one direction at a time, using conductances in
// series across pairs and conductances in parallel for transverse faces.
// R=P^T/2 per paired dimension. Rediscretization, two Jacobi weights
// before the coarse correction and in reverse order afterwards.
#pragma once
#include "cascade_band_stencil.hpp"

namespace band {
class PairGrid {
    Layout coarse;
    int axis,step,len;
    V x,y,z,m,low,high;
    static Layout shrink(Layout g,int axis){
        return Layout(axis==0?g.nx/2:g.nx,axis==1?g.ny/2:g.ny,axis==2?g.nz/2:g.nz);
    }
public:
    PairGrid(Layout g,int d): coarse(shrink(g,d)),axis(d),
        step(d==0?g.m:d==1?g.nz:1),len(d==0?g.nx:d==1?g.ny:g.nz),
        x(coarse.size),y(coarse.size),z(coarse.size),m(coarse.size),
        low(coarse.size),high(coarse.size){
        require(len>=4 && len%2==0, "MG pairing");
    }
    Layout shape() const{return coarse;}
    Stencil build(const Stencil& A) {
        Ptr src[]{A.X,A.Y,A.Z};
        R* dst[]{x.data(),y.data(),z.data()};
        const int a=axis,b=(axis+1)%3,c=(axis+2)%3;
        Ptr v=src[a];
        const int s=step,h=len/2;
        // i and i+s are the two children of k. k+q and i+2*q
        // are the next coarse centre and its first child.
        for(int base=0;base<coarse.size;base+=h*s)for(int u=0;u<h;++u){
            const int q=u+1<h?s:-(h-1)*s;
            for(int t=0;t<s;++t){
                const int k=base+u*s+t;
                const int i=2*(base+u*s)+t;
                m[k]=.5*(A.S[i]+A.S[i+s]);
                dst[b][k]=.5*(src[b][i]+src[b][i+s]);
                dst[c][k]=.5*(src[c][i]+src[c][i+s]);
                if(!a && u+1==h){
                    x[k]=high[k]=low[k+q]=0.;
                }else{
                    const R r=.5/v[i],t0=.5/v[i+2*q];
                    const R e=1./(r+1./v[i+s]+t0);
                    dst[a][k]=.5*e;
                    high[k]=r*e; low[k+q]=t0*e;
                }
            }
        }
        return {coarse,x.data(),y.data(),z.data(),m.data()};
    }
    void down(Ptr src,R* __restrict dst)const{
        const int s=step,h=len/2;
        for(int b=0;b<coarse.size;b+=h*s)for(int u=0;u<h;++u){
            const int p=u?-s:(h-1)*s,q=u+1<h?s:-(h-1)*s;
            for(int j=0;j<s;++j){
                const int k=b+u*s+j,i=2*(b+u*s)+j;
                dst[k]=.5*((1.-low[k])*src[i]+(1.-high[k])*src[i+s]
                      +high[k+p]*src[i+2*p+s]+low[k+q]*src[i+2*q]);
            }
        }
    }
    void up(Ptr src,R* __restrict dst,bool add)const{
        const int s=step,h=len/2;
        for(int b=0;b<coarse.size;b+=h*s)for(int u=0;u<h;++u){
            const int p=u?-s:(h-1)*s,q=u+1<h?s:-(h-1)*s;
            for(int j=0;j<s;++j){
                const int k=b+u*s+j,i=2*(b+u*s)+j;
                const R v=src[k],a=v+low[k]*(src[k+p]-v),d=v+high[k]*(src[k+q]-v);
                if(add){dst[i]+=a;dst[i+s]+=d;}
                else{dst[i]=a;dst[i+s]=d;}
            }
        }
    }
};

class MG {
    int n;
    Stencil A;
    V tmp,res,b,x,low,high,chol;
    R total=0.;
    std::vector<PairGrid> planes;
    std::unique_ptr<MG> child;

    void factor() {
        total=0.;
        for(int i=0;i<n;++i)total+=A.S[i];
        // Ground x_0. Eliminate the constant pressure by one scalar
        // complement for positive storage, even if storage is tiny.
        std::fill_n(tmp.data(),n,0.);
        for(int i=1;i<n;++i){
            tmp[i]=1.;
            A.work(tmp.data(),chol.data()+i*n);
            tmp[i]=0.;
        }
        for(int i=1;i<n;++i)for(int j=1;j<=i;++j){
            R v=chol[i*n+j];
            if(total)v-=A.S[i]*(A.S[j]/total);
            for(int k=1;k<j;++k)v-=chol[i*n+k]*chol[j*n+k];
            if(i==j){
                require(v>0 && std::isfinite(v),"MG coarse pivot");
                chol[i*n+i]=1./std::sqrt(v);
            }else chol[i*n+j]=v*chol[j*n+j];
        }
    }
    void solve(Ptr f,R* __restrict y) {
        R sum=0.;
        if(total)for(int i=0;i<n;++i)sum+=f[i];
        y[0]=0.;
        for(int i=1;i<n;++i){
            R v=f[i];
            if(total)v-=sum*(A.S[i]/total);
            for(int j=1;j<i;++j)v-=chol[i*n+j]*y[j];
            y[i]=v*chol[i*n+i];
        }
        for(int i=n-1;i>=1;--i){
            R v=y[i];
            for(int j=i+1;j<n;++j)v-=chol[j*n+i]*y[j];
            y[i]=v*chol[i*n+i];
        }
        if(total){
            R c=(sum-dot(n,A.S,y))/total;
            for(int i=0;i<n;++i)y[i]+=c;
        }
    }
public:
    explicit MG(Layout g):n(g.size),A{g,nullptr,nullptr,nullptr,nullptr},
            tmp(n),res(n),b(n),x(n),low(n),high(n){
        if(n<=96){chol.resize(n*n);return;}
        for(int d=0;d<3;++d){
            const int width=d==0?g.nx:d==1?g.ny:g.nz;
            if(width>=4 && width%2==0){
                planes.emplace_back(g,d);
                g=planes.back().shape();
            }
        }
        require(!planes.empty(),"unsupported MG shape");
        child=std::make_unique<MG>(g);
    }
    void setup(const Stencil& a){
        A=a;
        if(!child){factor();return;}
        A.g.each([&](int i,int l,int r,int s,int,int u,int){
            const R diag=(l?A.X[i+l]:0.)+(r?A.X[i]:0.)+A.Y[i+s]+A.Y[i]+A.Z[i+u]+A.Z[i]+A.S[i];
            const R q=1./diag;
            low[i]=.56*q;high[i]=1.4*q;
        });
        Stencil c=A;
        for(auto& m:planes)c=m.build(c);
        child->setup(c);
    }
    void apply(Ptr f,R* out) {
        if(!child){solve(f,out);return;}
        for(int i=0;i<n;++i)tmp[i]=low[i]*f[i];
        A.relax(tmp.data(),out,f,high.data());
        A.residual(out,res.data(),f);
        Ptr v=res.data();
        int d=int(planes.size());
        for(int i=0;i<d;++i){
            R* z=i+1==d?child->b.data():i&1?res.data():tmp.data();
            planes[i].down(v,z);
            v=z;
        }
        child->apply(child->b.data(),child->x.data());
        v=child->x.data();
        for(int i=d-1;i>=0;--i){
            R* z=i==0?out:i&1?res.data():tmp.data();
            planes[i].up(v,z,i==0);
            v=z;
        }
        A.relax(out,tmp.data(),f,high.data());
        A.relax(tmp.data(),out,f,low.data());
    }
};
// Embed an approximate DtN response only in the preconditioner.
// One auxiliary plane, normal conductance a, transverse conductance
// a/mu, gives the positive Schur response a*lambda/(lambda+mu).
// Match d(0) exactly by a storage on the true boundary; use the
// asymptote kappa-d(0) for a. The operator in PCG is still exact.
class TraceMG {
    Layout g;
    MG mg;
    const int m,n;
    V x,y,z,s,src,dst;
    void exterior(int start,int edge,int link,R a,R dc,R mu) {
        require(a>0. && mu>0., "MG trace scale");
        for(int j=0;j<m;++j){
            x[link+j]=a;
            y[start+j]=z[start+j]=a/mu;
            s[edge+j]+=dc;
        }
    }
public:
    explicit TraceMG(Layout l):g(l.nx+2,l.ny,l.nz),mg(g),m(l.m),n(l.size),
       x(g.size),y(g.size),z(g.size),s(g.size),src(g.size),dst(g.size){}
    void setup(const Stencil& A,R density,R storage,R dc0,R dc1,R gap0,R gap1){
        std::copy_n(A.X,n,x.data()+m);
        std::copy_n(A.Y,n,y.data()+m);
        std::copy_n(A.Z,n,z.data()+m);
        std::copy_n(A.S,n,s.data()+m);
        const R kmin=2.*std::sin(std::acos(-1.)/std::max(g.ny,g.nz));
        exterior(0,m,0,gap0,dc0,std::max(kmin,std::sqrt(storage)));
        exterior(n+m,n,n,gap1,dc1,std::max(kmin,std::sqrt(storage*density)));
        mg.setup({g,x.data(),y.data(),z.data(),s.data()});
    }
    void apply(Ptr f,R* out){
        std::copy_n(f,n,src.data()+m);
        mg.apply(src.data(),dst.data());
        std::copy_n(dst.data()+m,n,out);
    }
};
} // namespace band
