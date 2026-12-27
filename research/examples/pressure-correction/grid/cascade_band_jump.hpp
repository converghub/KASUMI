// Change of unknown w=p/rho moves arbitrary piecewise-constant
// density geometry into face jumps, plus a diagonal storage correction.
// For W_ij=2/(rho_i+rho_j),
// W_ij*(p_j-p_i) = (w_j-w_i) + (rho_j-rho_i)/(rho_j+rho_i)*(w_j+w_i).
// Use the actual signed face incidence D and T w = zeta*(w_i+w_j).
// The diagonal difference is represented by a one-cell incidence.
// The compact residual T w-y maps back to the physical equations by D.
#pragma once
#include "cascade_band_modal.hpp"
#include "cascade_band_stencil.hpp"

namespace band {
struct Jump {
    struct Row { int i, j; R a; };
    std::vector<Row> face,cell;
    struct Share { int i,l,h,u,v; R alpha; };
    std::vector<Share> share;
    V unscale;
    V y,r,basis;
    int rows=0,plane=0;
    static constexpr int restart=20;
    bool project=false;
    V h,eta,tau;
    R denom=0.,target=0.,tauSum=0.;
    static R sum(int n,Ptr x) {
        R s[8]={};
        for(int i=0;i<n;++i)s[i&7]+=x[i];
        R a=0.;
        for(auto z:s)a+=z;
        return a;
    }

    // Keep the first DC plane of the transformed provisional pressure
    // zero, introduce a constant c in physical pressure p=rho*w+c,
    // and enforce the exact integrated equation before every iteration.
    // eta=S^T 1 for changed storage; tau=S0 1 for the modal base.
    void support(Modal& S0,Layout l,Ptr rho,Ptr sig,int start,const Profile& ref,
                 R low,R high,R integrated,R* s){
        const int n=l.size;
        project=true;
        h.resize(n); eta.resize(n); tau.resize(n);
        for(int x=0;x<l.nx;++x){
            const int k=x+start;
            const bool mixed=k>=ref.a && k<ref.b;
            const R edge=x==0?low:x+1==l.nx?high:0.;
            for(int i=x*l.m;i<(x+1)*l.m;++i){
                const R p=mixed?rho[i]:ref.scale(k);
                tau[i]=S0.singular?R(x+1==l.nx):S0.tau[x];
                eta[i]=sig[i]*p+edge;
                s[i]=sig[i]+edge/p;
                if(!share.empty())eta[i]*=unscale[i];
            }
        }
        target=integrated;
        tauSum=sum(n,tau.data());
        const R base=sum(n,s);
        S0.solve(s,h.data(),nullptr);
        denom=base-dot(n,eta.data(),h.data());
        require(std::isfinite(denom)&&std::abs(denom)>1.e-12*base,"singular DC projection");
    }

    R inverse(Modal& S0,int n,Ptr load,R* out,R goal){
        S0.solve(load,out,nullptr);
        if(!project)return 0.;
        const R c=(goal-dot(n,eta.data(),out))/denom;
        for(int i=0;i<n;++i)out[i]-=c*h[i];
        return c;
    }
    void reset(Layout l,Ptr rho,Ptr sig,int origin,int width,R mass,R density,bool balanced){
        plane=l.m; project=false; target=0.;
        face.clear(); cell.clear(); share.clear();
        if(balanced){
            unscale.assign(l.size,1.);
            for(int a=1;a<width-1;++a){
                const int x=origin+a;
                const R base=a<width/2?mass:mass*density;
                for(int j=0;j<l.ny;++j)for(int k=0;k<l.nz;++k){
                    const int i=l.row(x,j)+k;
                    const R q=sig[i]*rho[i];
                    if(q==base)continue;
                    const R scale=(base+6)/(q+6);
                    unscale[i]=scale;
                    share.push_back({i,i+l.up(j),i+l.down(j),i+(k?k-1:l.nz-1)-k,
                                     i+(k+1<l.nz?1:1-l.nz),(q-base)/(q+6)});
                }
            }
        }else unscale.clear();
        // At most one new interface per oriented face. Wall slots stay zero.
        face.reserve(l.m*2);
        auto edge=[&](int i,int j){
            if(rho[i]!=rho[j])
                face.push_back({i,j,(rho[j]-rho[i])/(rho[j]+rho[i])});
        };
        for(int a=0;a<width;++a){
            const int x=origin+a;
            const R base=a<width/2?mass:mass*density;
            for(int j=0;j<l.ny;++j){
                int t=l.down(j);
                const int k=l.row(x,j);
                for(int z=0;z<l.nz;++z){
                    int i=k+z;
                    if(a+1<width)edge(i,i+l.m);
                    edge(i,i+t);
                    edge(i,i+(z+1==l.nz?1-l.nz:1));
                    R d=sig[i]*rho[i]-base;
                    if(!balanced && d)cell.push_back({i,i,d});
                }
            }
        }
        rows=int(face.size()+cell.size()+share.size());
        y.assign(rows,0.);
        r.resize(rows);
        basis.resize(size_t(rows)*(restart+1));
    }
    void scatter(int n,Ptr v,R *dst,R factor=1.,Ptr b=nullptr) const {
        if(b)std::copy_n(b,n,dst);
        else std::fill_n(dst,n,0.);
        for(const Row& e:face){
            const R d=(*v++)*factor;
            dst[e.i]-=d;
            dst[e.j]+=d;
        }
        for(const Row& e:cell)dst[e.i]+=(*v++)*factor;
        for(const Share& e:share){
            const R q=(*v++)*factor;
            dst[e.i-plane]+=q; dst[e.i+plane]+=q;
            dst[e.l]+=q; dst[e.h]+=q;
            dst[e.u]+=q; dst[e.v]+=q;
        }
    }
    void gather(Ptr w,R *dst,Ptr old,R scale) const {
        if(share.empty()){
            for(const Row& e:face)*dst++=e.a*(w[e.i]+w[e.j])+scale*(*old++);
        }else for(const Row& e:face)
            *dst++=e.a*(unscale[e.i]*w[e.i]+unscale[e.j]*w[e.j])+scale*(*old++);
        for(const Row& e:cell)*dst++=e.a*w[e.i]+scale*(*old++);
        for(const Share& e:share)*dst++=e.alpha*w[e.i]+scale*(*old++);
    }

    // Restarted GMRES on I+T*S0^{-1}D. An iterate is accepted only
    // after checking D(Tw-y) in every reduced row. The caller checks
    // all original faces, all exterior cells and the operator scaling.
    int solve(Modal& S0,int n,Ptr b,R* w,R* s,R* v,R tol,int cap,int& resets,R& shift){
        int count=0;
        R H[restart][restart+1],c[restart],d[restart],g[restart+1];
        const int m=rows;
        for(;;){
            scatter(n,y.data(),s,-1.,b);
            shift=inverse(S0,n,s,w,target);
            if(!m)return 0;
            gather(w,r.data(),y.data(),-1.);
            scatter(n,r.data(),s);
            if(project){
                const R a=sum(n,s)/tauSum;
                for(int i=0;i<n;++i)s[i]-=a*tau[i];
            }
            if(below(n,s,tol))return count;
            if(count>=cap)return -cap;
            if(count)++resets;
            g[0]=std::sqrt(dot(m,r.data(),r.data()));
            require(g[0]>0 && std::isfinite(g[0]),"GMRES norm");
            const R inv=1./g[0];
            for(int i=0;i<m;++i) basis[i]=r[i]*inv;
            int last=-1;
            for(int j=0;j<restart && count<cap;++j){
                ++count; last=j;
                R* q=basis.data()+size_t(j)*m;
                R* t=q+m;
                scatter(n,q,s);
                inverse(S0,n,s,v,0.);
                gather(v,t,q,1.);
                R* h=H[j];
                for(int i=0;i<=j;++i){
                    Ptr b0=basis.data()+size_t(i)*m;
                    const R beta=h[i]=dot(m,b0,t);
                    for(int k=0;k<m;++k)t[k]-=beta*b0[k];
                }
                const R norm=h[j+1]=std::sqrt(dot(m,t,t));
                for(int i=0;i<j;++i){
                    const R a=h[i],u=h[i+1];
                    h[i]=c[i]*a+d[i]*u;
                    h[i+1]=c[i]*u-d[i]*a;
                }
                const R z=std::hypot(h[j],norm);
                require(z>0 && std::isfinite(z),"GMRES breakdown");
                c[j]=h[j]/z; d[j]=norm/z;
                h[j]=z;
                g[j+1]=-d[j]*g[j]; g[j]*=c[j];
                if(std::abs(g[j+1])<=tol*.35 || norm==0.)break;
                const R s0=1./norm;
                for(int k=0;k<m;++k)t[k]*=s0;
            }
            for(int i=last;i>=0;--i){
                for(int j=i+1;j<=last;++j)g[i]-=H[j][i]*g[j];
                const R a=g[i]/=H[i][i];
                Ptr t=basis.data()+size_t(i)*m;
                for(int k=0;k<m;++k)y[k]+=a*t[k];
            }
        }
    }
};
} // namespace band
