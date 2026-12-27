// x walls, periodic y,z. All pressures and corrected faces are returned.
// The physical check is always on the stored real-space arrays.
#include "cascade_band_modal.hpp"
#include "cascade_band_stencil.hpp"
#include "cascade_band_jump.hpp"
#include "cascade_band_mg.hpp"
#include <chrono>
#include <cstdint>
#include <string>

namespace band {
using Clock=std::chrono::steady_clock;
inline R ms(Clock::time_point t){return std::chrono::duration<R,std::milli>(Clock::now()-t).count();}

struct Stats {
    R prep,condense,inner,restore,check,max_defect,iterations,restarts,faces,cells,update;
};

class Solver {
    Layout g;
    int kind,a,b,w,off,rows;
    bool jump,canSeed=false;
    Profile profile;
    R freeMass=0.;
    Material material;
    Jump compact;
    PlaneFFT fft;
    Wing left,right;
    std::unique_ptr<Modal> modal;
    std::unique_ptr<MG> mg;
    std::unique_ptr<TraceMG> trace;
    V full,r,p,q,z;
public:
    Solver(Layout g_,int anchor,int width,R density,R sigma,int method,Ptr layerRho,Ptr layerSig):
        g(g_),kind(method),a(kind&1?anchor:0),b(kind&1?anchor+width:g.nx),w(b-a),
        off(a*g.m),rows(w*g.m),
        jump(kind>=4 && kind<=9),profile(g.nx,anchor,width,density,sigma,layerRho,layerSig),
        material(g_,profile),fft(g.ny,g.nz),
        left(fft,a,false,profile,jump),right(fft,g.nx-b,true,profile,jump),
        full(g.size),r(rows),p(rows),q(rows),z(rows){
        require(kind>=0&&kind<12,"unknown mode");
        if(kind==10){ mg=std::make_unique<MG>(g); return; }
        if(kind==11){ trace=std::make_unique<TraceMG>(Layout(w,g.ny,g.nz)); return; }
        const bool copy=(kind==2 || kind==3);
        const int dupe=copy?width-2:0;
        const int origin=anchor-a;
        modal=std::make_unique<Modal>(fft,w,origin,dupe,a,
                profile,left.dtn,right.dtn,jump,kind>=8);
    }
    void op(const Stencil& A,Ptr v,R* out){
        A.work(v,out);
        left.apply(v,out);
        right.apply(v+rows-g.m,out+rows-g.m);
    }
    // On the Neumann quotient all residuals are compatible up to roundoff.
    // Pin the last transformed DC coefficient in the preconditioner only.
    // The a posteriori physical residual check still includes every row.
    int pcg(const Stencil& A,Ptr load,R* x,R tol,int cap,int& restarts){
        std::fill_n(x,rows,0.);
        std::copy_n(load,rows,r.data());
        if(below(rows,r.data(),tol))return 0;
        R old=0;
        for(int it=1;it<=cap;++it){
            if(mg)mg->apply(r.data(),z.data());
            else if(trace)trace->apply(r.data(),z.data());
            else modal->solve(r.data(),z.data(),material.tag.data()+off);
            if(freeMass){
                const R c=Jump::sum(rows,r.data())/freeMass;
                for(int i=0;i<rows;++i)z[i]+=c;
            }
            const R rho=dot(rows,r.data(),z.data());
            require(rho>0 && std::isfinite(rho),"preconditioner breakdown");
            if(!old)std::copy_n(z.data(),rows,p.data());
            else {
                const R scale=rho/old;
                for(int i=0;i<rows;++i)p[i]=z[i]+scale*p[i];
            }
            op(A,p.data(),q.data());
            const R den=dot(rows,p.data(),q.data());
            require(den>0 && std::isfinite(den),"curvature breakdown");
            const R step=rho/den;
            for(int i=0;i<rows;++i){
                x[i]+=step*p[i];r[i]-=step*q[i];
            }
            old=rho;
            if(below(rows,r.data(),tol)||it==cap){
                op(A,x,q.data());
                for(int i=0;i<rows;++i)r[i]=load[i]-q[i];
                if(below(rows,r.data(),tol))return it;
                old=0;
                ++restarts;
            }
        }
        return -cap;
    }

    // Optional witness predictor. It is never trusted by the verifier.
    // The remaining physical residual is reconstructed from stored p,f.
    void seed(std::uint32_t *slot,R* value,int length)const{
        require(canSeed && jump && length>=0 && size_t(length)==compact.face.size(),"support length");
        require(!length || (slot&&value),"support output");
        for(int j=0;j<length;++j){
            const auto& e=compact.face[j];
            const int d=e.i/g.m!=e.j/g.m ? 0 : e.i/g.nz!=e.j/g.nz ? 1 : 2;
            slot[j]=d*g.size+off+e.i;
            value[j]=-compact.r[j];
        }
    }
    int run(Ptr rho,Ptr sigma,Ptr u,R* x,R* f,Stats& stats,R eps,int cap){
        canSeed=false;
        require(rho && sigma && u && x && f && eps>0 && std::isfinite(eps) && cap>0 && cap<2147483647,"input");
        auto t=Clock::now();
        for(int i=g.size-g.m;i<g.size;++i) require(u[i]==0.,"nonzero wall");
        material.build(rho,sigma,u);
        freeMass=modal && modal->singular?Jump::sum(rows,sigma+off):0.;
        require(!(jump && kind<8 && freeMass),"unprojected volume storage needs positive reference");
        divergence(g,u,full.data());
        stats.prep=ms(t);
        t=Clock::now();
        left.condense(full.data(),full.data()+off);
        right.condense(full.data()+g.size-g.m,full.data()+off+rows-g.m);
        stats.condense=ms(t);
        t=Clock::now();
        const Stencil A=material.local(a,w,sigma);
        if(mg)mg->setup(A);
        if(trace)trace->setup(A,material.density,material.sigma,left.dtn[0],right.dtn[0],left.gap,right.gap);
        int resets=0;
        int count=0;
        if(jump){
            compact.reset(A.g,rho+off,sigma+off,material.a-a,material.b-material.a,
                          material.sigma,material.density,kind>=6);
            stats.faces=R(compact.face.size()); stats.cells=R(compact.cell.size()+compact.share.size());
            R shift=0.;
            if(kind>=8 && (!modal->singular || freeMass))
                compact.support(*modal,A.g,rho+off,sigma+off,a,profile,left.dtn[0],right.dtn[0],
                                left.integrated()+right.integrated(),r.data());
            stats.update=ms(t);
            t=Clock::now();
            count=compact.solve(*modal,rows,full.data()+off,x+off,
                                r.data(),p.data(),.5*eps,cap,resets,shift);
            for(auto& e:compact.share)x[e.i+off]*=compact.unscale[e.i];
            if(shift)for(int k=a;k<b;++k){
                const bool mixed=k>=profile.a && k<profile.b;
                for(int i=k*g.m;i<(k+1)*g.m;++i)
                    x[i]+=shift/(mixed?rho[i]:profile.scale(k));
            }
        }else{
            stats.update=ms(t);
            t=Clock::now();
            count=pcg(A,full.data()+off,x+off,.5*eps,cap,resets);
        }
        stats.iterations=std::abs(count); stats.restarts=resets;
        stats.inner=ms(t);
        t=Clock::now();
        left.recover(x+off,x);
        right.recover(x+off+rows-g.m,x+g.size-g.m);
        if(jump)for(int k=0;k<g.nx;++k){
            const bool mixed=k>=profile.a && k<profile.b;
            for(int i=k*g.m;i<(k+1)*g.m;++i)x[i]*=mixed?rho[i]:profile.scale(k);
        }
        stats.restore=ms(t);
        t=Clock::now();
        faces(material,u,x,f);
        stats.max_defect=check(g,f,x,sigma,full.data());
        stats.check=ms(t);
        canSeed=jump && count>=0 && stats.max_defect<=eps;
        return count<0 ? 1 : stats.max_defect<=eps?0:2;
    }
};
inline thread_local std::string message;
} // namespace band

extern "C" {
const char* band_message(){return band::message.c_str();}
int band_accelerate(){return KASUMI_VDSP;}
void* band_setup(int n,int y,int z,int a,int w,double contrast,double sigma,int kind,
                 const double* layerRho,const double* layerSig) try{
    using namespace band;
    ilog2(y); ilog2(z);
    require(n>=4 && n<=4096 && a>=1 && a<n && w>=2 && w<=n-a-1
        && 1.*n*y*z<=32000000.,"grid or strip bounds");
    require(contrast>=1. && contrast<=1e12 && sigma>=0 && sigma<=1e12,"density or storage");
    return new Solver(Layout(n,y,z),a,w,contrast,sigma,kind,layerRho,layerSig);
}catch(const std::exception& e){band::message=e.what();return nullptr;}
void band_destroy(void* ptr){delete static_cast<band::Solver*>(ptr);}
int band_seed(void* ptr,std::uint32_t* slot,double* value,int length)try{
    band::require(ptr,"null handle");
    static_cast<band::Solver*>(ptr)->seed(slot,value,length);
    return 0;
}catch(const std::exception& e){band::message=e.what();return -1;}
int band_run(void* ptr,const double* rho,const double* sigma,const double* u,
        double* p,double* f,double* out,double tol,int cap)try{
    band::require(ptr && out,"null handle");
    band::Stats s{};
    int code=static_cast<band::Solver*>(ptr)->run(rho,sigma,u,p,f,s,tol,cap);
    out[0]=s.prep; out[1]=s.condense; out[2]=s.inner; out[3]=s.restore; out[4]=s.check;
    out[5]=s.max_defect; out[6]=s.iterations; out[7]=s.restarts;
    out[8]=s.faces; out[9]=s.cells; out[10]=s.update;
    return code;
}catch(const std::exception& e){band::message=e.what();return -1;}
}
