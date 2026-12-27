// Exact condensation and recovery for the two layered portions.
// The x profile may be arbitrary outside, but is constant across y,z.
// x j=0 always starts at the Neumann wall. c is the Schur diagonal
// including the coupling face adjacent to the retained block.
#pragma once
#include "cascade_band_stencil.hpp"

namespace band {
class Wing {
    PlaneFFT &fft;
    const int m, depth, direction, last;
    V inv, rhs, scratch,face,mass;
public:
    V dtn;
    R gap=0.;
    Wing(PlaneFFT& f,int width,bool right,const Profile& h,bool transformed):
        fft(f), m(f.m), depth(width),direction(right?-m:m),last((depth-1)*m),
        inv(depth*m),rhs(depth*m),scratch(m),face(width),mass(width),dtn(m,0.){
        for(int i=0;i<depth;++i){
            const int j=right?h.n-1-i:i;
            const R beta=face[i]=h.face(j,j+(right?-1:1),transformed);
            const R kappa=h.beta(j,transformed);
            mass[i]=h.storage(j,transformed);
            for(int k=0;k<m;++k){
                const R diag=kappa*fft.eigen[k]+mass[i]+dtn[k];
                const R t=1/(diag+beta);
                inv[i*m+k]=t;
                dtn[k]=(diag*t)*beta;
                if(!k)gap=(beta*t)*beta;
            }
        }
    }
    // For a physical load Bu the sum on the full domain is exactly
    // zero. Compute the sum left on the strip from exterior losses
    // rather than subtracting nearly equal loads at small storage.
    R integrated()const{
        R z=0.,loss=0.;
        for(int i=depth-1;i>=0;--i){
            z=rhs[i*m]+face[i]*inv[i*m]*z;
            loss+=mass[i]*z;
        }
        return -.5*loss;  // DC coefficient is twice the plane sum
    }
    void condense(Ptr wall_rhs,R* edge_rhs){
        for(int i=0;i<depth;++i){
            R *u=rhs.data()+i*m;
            fft.forward(wall_rhs+i*direction,u);
            if(i) for(int k=0;k<m;++k) u[k]=(u[k]+face[i-1]*u[k-m])*inv[i*m+k];
            else  for(int k=0;k<m;++k) u[k]*=inv[k];
        }
        if(depth){
            std::copy_n(rhs.data()+last,m,scratch.data());
            fft.inverse(scratch.data(),edge_rhs,face.back(),true);
        }
    }
    void apply(Ptr edge,R *q){
        if(!depth)return;
        fft.forward(edge,scratch.data());
        for(int k=0;k<m;++k) scratch[k]*=dtn[k];
        fft.inverse(scratch.data(),q,1.,true);
    }
    // The inputs and work buffers remain separate until the last use
    // of each plane. The FFT inverse is destructive on its first argument.
    void recover(Ptr edge,R *wall){
        if(!depth)return;
        fft.forward(edge,scratch.data());
        R* prev=scratch.data();
        for(int i=depth-1;i>=0;--i){
            R* u=rhs.data()+i*m;
            for(int k=0;k<m;++k)u[k]+=face[i]*inv[i*m+k]*prev[k];
            if(i<depth-1)fft.inverse(prev,wall+(i+1)*direction);
            prev=u;
        }
        fft.inverse(prev,wall);
    }
};

// Optional virtual overlap. For e=0: solve an ordinary layered problem.
// For e>0: duplicate the e mixed planes, extending the light material as
// far as the last possible light cell, and similarly for the heavy one.
// The two extensions meet through the same harmonic face. Scatter residual
// with P^T and gather pressure with P. Both maps depend on cell labels.
class Modal {
    PlaneFFT& fft;
    const int m, physical, extra, first, total;
    V b, inv, work, buffer;
    bool shiftGauge=false;
    bool centered=false;
    V cancel;
public:
    bool singular=false;
    V tau;
    Modal(PlaneFFT& fft_,int nx,int origin,int dup,int global,
          const Profile& ref,const V& dtn0,const V& dtn1,bool scaled=false,bool center=false):
          fft(fft_),m(fft.m),physical(nx),extra(dup),first(origin+1),total(nx+dup),
          b(total),inv(total*m),work(total*m),buffer(m),cancel(total),tau(total){
        require(first>=0 && first+extra<=physical,"invalid modal layout");
        V carry=dtn0;
        const auto plane=[&](int i){return global+i-(i>=first+extra?extra:0);};
        const auto rho=[&](int i){
            if(extra && i>=first && i<first+2*extra)return i<first+extra ? 1.:ref.density;
            return ref.rho[plane(i)];
        };
        for(int i=0;i<total;++i){
            const int x=plane(i);
            const R k=scaled?ref.beta(x,true):1./rho(i),mass=ref.storage(x,scaled);
            const R next=i==total-1?0.:scaled?ref.face(x,x+1,true):2./(rho(i)+rho(i+1));
            b[i]=next;
            tau[i]=mass+(i==0?dtn0[0]:0.)+(i+1==total?dtn1[0]:0.);
            for(int j=0;j<m;++j){
                const R d=k*fft.eigen[j]+mass+carry[j]+(i+1==total ? dtn1[j] : 0.);
                const R v=next+d;
                if(i==total-1 && !j){
                    singular=v==0.;
                    shiftGauge=scaled && (singular||center);
                    centered=center && !singular;
                    if(centered){
                        for(int l=0;l<i;++l)cancel[l]/=v;
                        inv[i*m]=1.; // retain numerator, never form 1/v
                        continue;
                    }
                    if(singular){inv[i*m]=0.; continue;}
                }
                require(v>0 && std::isfinite(1./v),"modal pivot");
                inv[i*m+j]=1./v;
                carry[j]=(d*inv[i*m+j])*next;
                if(j==0)cancel[i]=d*inv[i*m];
            }
        }
    }
    // tag==1 maps to the right-hand material branch.
    void solve(Ptr r,R* z,const unsigned char* tag){
        const int a=first, c=first+extra;
        for(int i=0;i<total;++i){
            R* t=work.data()+i*m;
            if(i<a || i>=c+extra){
                fft.forward(r+(i<a?i:i-extra)*m,t);
            }else{
                const bool heavy=i>=c;
                int k=(heavy?i-extra:i)*m;
                for(int j=0;j<m;++j)buffer[j]=(bool(tag[k+j])==heavy)?r[k+j]:0.;
                fft.forward(buffer.data(),t);
            }
            const R *d=inv.data()+i*m;
            if(i){
                const R left=b[i-1];
                for(int j=0;j<m;++j)t[j]=(t[j]+left*t[j-m])*d[j];
            }else for(int j=0;j<m;++j)t[j]*=d[j];
        }
        // Store v_i-v_last, not v_i, for the DC mode of an almost
        // Neumann system. The last numerator is multiplied by the
        // precomputed ratio (pivot-b)/(pivot*last_pivot).
        const R dc=work[(total-1)*m];
        if(centered)work[(total-1)*m]=0.;
        for(int i=total-2;i>=0;--i){
            R* t=work.data()+i*m;
            const R* d=inv.data()+i*m;
            const R q=b[i];
            for(int j=0;j<m;++j)t[j]+=q*d[j]*t[j+m];
            if(centered)t[0]-=cancel[i]*dc;
        }
        if(shiftGauge){
            const R v=work[0];
            for(int i=0;i<total;++i)work[i*m]-=v;
        }
        for(int i=0;i<physical;++i){
            R* t=work.data()+(i<c?i:i+extra)*m;
            fft.inverse(t,z+i*m);
            if(i>=a && i<c){
                fft.inverse(t+extra*m,buffer.data());
                for(int j=0;j<m;++j)if(tag[i*m+j])z[i*m+j]=buffer[j];
            }
        }
    }
};
} // namespace band
