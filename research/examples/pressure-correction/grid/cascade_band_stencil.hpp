#pragma once
#include "cascade_band_fft.hpp"

namespace band {
inline R dot(int n,Ptr x,Ptr y) {
    R s[8]={};
    int i=0;
    for(;i+8<=n;i+=8) for(int j=0;j<8;++j) s[j]+=x[i+j]*y[i+j];
    R a=(s[0]+s[1]+s[2]+s[3])+(s[4]+s[5]+s[6]+s[7]);
    for(;i<n;++i) a+=x[i]*y[i];
    return a;
}

inline bool below(int n,Ptr r,R tol) {
    for(int i=0;i<n;++i) if(!(std::abs(r[i])<=tol))return false;
    return true;
}

struct Layout {
    int nx,ny,nz,m,size;
    Layout(int n,int y,int z):nx(n),ny(y),nz(z),m(y*z),size(n*m){}
    int row(int x,int y)const{return x*m+y*nz;}
    int up(int y)const{return y?-nz:m-nz;}
    int down(int y)const{return y+1<ny?nz:nz-m;}
    // Apply to the central (non-wrap) range with a fixed unit z stride.
    template<class Fn> void each(Fn fn)const {
        for(int x=0;x<nx;++x)for(int y=0;y<ny;++y){
            const int a=row(x,y),l=x?-m:0,r=x+1<nx?m:0;
            const int s=up(y),t=down(y);
            fn(a,l,r,s,t,nz-1,1);
            for(int k=a+1;k<a+nz-1;++k)fn(k,l,r,s,t,-1,1);
            fn(a+nz-1,l,r,s,t,-1,1-nz);
        }
    }
};

struct Stencil {
    Layout g;
    Ptr X,Y,Z,S;
    // Ignore couplings beyond the retained domain. The Schur contribution
    // on either boundary is applied separately as its own Fourier operator.
    template<int Op=0>
    void work(Ptr v,R* __restrict out,Ptr rhs=nullptr,Ptr weight=nullptr)const{
        g.each([&](int i,int l,int r,int s,int t,int u,int w){
            const R p=v[i];
            const R av=(X[i+l]*(p-v[i+l])+X[i]*(p-v[i+r]))
                +(Y[i+s]*(p-v[i+s])+Y[i]*(p-v[i+t]))
                +(Z[i+u]*(p-v[i+u])+Z[i]*(p-v[i+w]))+S[i]*p;
            if constexpr(Op==0) out[i]=av;
            if constexpr(Op==1) out[i]=p+weight[i]*(rhs[i]-av);
            if constexpr(Op==2) out[i]=rhs[i]-av;
        });
    }
    void residual(Ptr v,R *out, Ptr rhs) const { work<2>(v,out,rhs); }
    void relax(Ptr v,R *out, Ptr rhs,Ptr weight) const { work<1>(v,out,rhs,weight); }
};

// The x profile is supplied for exterior planes only. The two outer
// planes of the retained strip are anchors. The interior entries of
// reference are merely a reusable, layered preconditioner.
struct Profile {
    int n,a,b,split;
    R density,sigma;
    V rho,mass;
    Profile(int nx,int anchor,int width,R ratio,R storage,Ptr extRho,Ptr extSig):
      n(nx),a(anchor),b(a+width),split(a+width/2),density(ratio),sigma(storage),rho(n),mass(n){
        for(int i=0;i<n;++i){
            bool outside=i<a || i>=b;
            rho[i]=outside&&extRho?extRho[i]:(i<split?1.:density);
            mass[i]=outside&&extSig?extSig[i]:sigma;
            require(rho[i]>=1.e-12 && rho[i]<=1.e12 && mass[i]>=0. && mass[i]<=1.e12,
                    "invalid layer");
        }
    }
    // The transformed variable uses a *constant* pressure scaling
    // inside each exterior, exactly matching its adjacent anchor.
    R scale(int i)const{return i<split?1.:density;}
    R beta(int i,bool transformed)const{return (transformed?scale(i):1.)/rho[i];}
    R face(int i,int j,bool transformed)const{
        if(transformed && i>=a&&i<b && j>=a&&j<b)return 1.;
        return (transformed?scale(i):1.)*2./(rho[i]+rho[j]);
    }
    R storage(int i,bool transformed)const{return mass[i]*(transformed?scale(i):1.);}
};

struct Material {
    Layout g;
    const Profile &profile;
    int a,b;
    R density,sigma;
    V x,y,z;
    std::vector<unsigned char> tag;
    Material(Layout g_,const Profile& h):
        g(g_),profile(h),a(h.a),b(h.b),density(h.density),sigma(h.sigma),
        x(g.size),y(g.size),z(g.size),tag(g.size){}
    void build(Ptr rho,Ptr sig,Ptr u){
        const R threshold=std::sqrt(density);
        const int left=(a+1)*g.m,right=(b-1)*g.m;
        for(int i=0;i<g.size;++i) {
            const R v=rho[i];
            require(v>=1.e-12 && v<=1.e12 && sig[i]>=0 && sig[i]<=1.e12,"nonphysical data");
            require(std::isfinite(u[i]) && std::isfinite(u[i+g.size]) && std::isfinite(u[i+2*g.size]),"nonfinite face load");
            if(i<left || i>=right){
                const int k=i/g.m;
                require(v==profile.rho[k] && sig[i]==profile.mass[k],"changed exterior");
            }
            tag[i]=(v>threshold);
        }
        g.each([&](int i,int,int r,int,int t,int,int w){
            const R v=rho[i];
            x[i]=r ? 2./(v+rho[i+r]) : 0.;
            y[i]=2./(v+rho[i+t]);
            z[i]=2./(v+rho[i+w]);
        });
    }
    Stencil local(int first,int n,Ptr sig) const {
        int i=first*g.m;
        return {Layout(n,g.ny,g.nz),x.data()+i,y.data()+i,z.data()+i,sig+i};
    }
};

inline void divergence(Layout g,Ptr f,R * __restrict out){
    const int n=g.size;
    g.each([&](int i,int l,int,int s,int,int u,int){
        out[i]=((l ? f[i+l] : 0.)-f[i])+(f[n+i+s]-f[n+i])+(f[2*n+i+u]-f[2*n+i]);
    });
}

inline void faces(const Material &w,Ptr u,Ptr p,R* __restrict f){
    const auto& g=w.g;
    const int n=g.size;
    g.each([&](int i,int,int r,int,int t,int,int d){
        f[i]=u[i]-w.x[i]*(p[i+r]-p[i]);
        f[n+i]=u[n+i]-w.y[i]*(p[i+t]-p[i]);
        f[2*n+i]=u[2*n+i]-w.z[i]*(p[i+d]-p[i]);
    });
}

inline R check(Layout g,Ptr f,Ptr p,Ptr sigma,R* __restrict defect){
    divergence(g,f,defect);
    R ans=0;
    for(int i=0;i<g.size;++i) {
        const R d=defect[i]-sigma[i]*p[i];
        defect[i]=d;
        if(!std::isfinite(d))return std::numeric_limits<R>::infinity();
        ans=std::max(ans,std::abs(d));
    }
    return ans;
}
} // namespace band
