#pragma once
// Axisymmetric pre-contact model. All internal quantities in SI.
// Gas unknowns are rho, rho*T and rho*u. The same signed face volume
// flux enters all three increments and the reversible compression work.
#include <algorithm>
#include <cmath>
#include <limits>
#include <numbers>
#include <stdexcept>
#include <vector>
namespace film {
using V = std::vector<double>;
constexpr double pi=std::numbers::pi, patm=101325., ambient=300.5, gm=.4, cv=717.;
constexpr double gasR=gm*cv, rhoAir=patm/(gasR*ambient), water=998., sigma=.072;
constexpr double viscosity=1.862e-5, conductivity=.02614;
inline double sq(double x){return x*x;}
inline void check(bool ok,const char* msg){if(!ok)throw std::runtime_error(msg);}
struct Input {
    int n=96, steps=2000;
    double lateral=.00048, speed=3.65, radius=.0015, sheet=.00054;
    double initial=21e-6, stop=1e-6;
    bool constantDensity=false;
    bool deflect=true, isothermal=false, transport=true, high=true;
    bool precondition=true, implicitPressure=true, sealedFlat=false, startingFlow=true;
    double h(int j) const {return initial+(stop-initial)*(double(j)/steps);}
    double dt() const {return (initial-stop)/speed/steps;}
    double dr() const {return lateral/n;}
    double r(int i) const {return (i+.5)*dr();}
};

// Linear liquid response. J0 radial eigenmodes satisfy zero radial
// derivative at the patch edge. Exact annulus averages for projection
// and reconstruction. Both liquid volumes exclude the uniform mode.
struct Surfaces {
    int n, modes;
    V basis, project, kd, ks, k2, xd, xs, vd, vs, drop, sheet;
    explicit Surfaces(const Input& c):n(c.n),modes(c.deflect?n-1:0),
        basis(modes*n),project(modes*n),kd(modes),ks(modes),k2(modes),
        xd(modes),xs(modes),vd(modes),vs(modes),drop(n),sheet(n) {
        for(int m=0;m<modes;++m){
            double z=(m+1.25)*pi;
            for(int u=0;u<6;++u) z-=j1(z)/(j0(z)-j1(z)/z);
            check(std::abs(j1(z))<1e-11,"Bessel root");
            const double k=z/c.lateral;
            kd[m]=k/water; ks[m]=kd[m]*std::tanh(k*c.sheet); k2[m]=k*k;
            double last=0;
            for(int i=0;i<n;++i){
                double right=(i+1)*c.dr();
                double next=(i+1==n)?0:right*j1(k*right)/k;
                basis[m*n+i]=(next-last)/(c.r(i)*c.dr());
                project[m*n+i]=2*(next-last)/sq(c.lateral*j0(z));
                last=next;
            }
        }
    }
    void advance(const V& Q,double dt){
        if(!modes)return;
        std::fill(drop.begin(),drop.end(),0);
        std::fill(sheet.begin(),sheet.end(),0);
        for(int m=0;m<modes;++m){
            const double* b=basis.data()+n*m;
            const double* w=project.data()+n*m;
            double p=0;
            for(int i=0;i<n;i++)p+=w[i]*(gasR*Q[i]-patm);
            // Outward into each liquid is positive. Symplectic Euler.
            vd[m]+=dt*kd[m]*(p-sigma*k2[m]*xd[m]);
            vs[m]+=dt*ks[m]*(p-sigma*k2[m]*xs[m]);
            xd[m]+=dt*vd[m]; xs[m]+=dt*vs[m];
            for(int i=0;i<n;i++){
                drop[i]+=xd[m]*b[i]; sheet[i]+=xs[m]*b[i];
            }
        }
    }
};
struct Gas {
    Input c;
    int n,step=0,peakIter=0,faceSolves=0;
    double dr,dt,mu,lambda,initialMass=0,outflow=0,maxBalance=0;
    double minGap=1.,maxMach=0,maxCa=0,maxMismatch=0,maxStepBalance=0;
    V h, hn, shape, rho, Q, mom, rn, Qn, mn, vel, vp, pGuess;
    V freeFlux, conductance, area, flux, baseFlux, left, diag, right, src, loss, impulse;
    Surfaces surface;
    explicit Gas(const Input& cfg):c(cfg),n(c.n),dr(c.dr()),dt(c.dt()),
        mu(c.transport?viscosity:0),lambda(c.transport?conductivity:0),
        h(n),hn(n),shape(n),rho(n,rhoAir),Q(n,patm/gasR),mom(n),rn(n),Qn(n),mn(n),
        vel(n),vp(n),pGuess(n),freeFlux(n+1),conductance(n+1),area(n),flux(n+1),baseFlux(n+1),left(n),diag(n),
        right(n),src(n),loss(n),impulse(n),surface(c) {
        check(c.lateral<c.radius && n>=4 && c.stop>0 && dt>0,"film configuration");
        for(int i=0;i<n;++i){
            double r=c.r(i);
            area[i]=r*dr;
            shape[i]=c.sealedFlat?0:sq(r)/(c.radius+std::sqrt(sq(c.radius)-sq(r)));
            h[i]=c.initial+shape[i];
            if(!c.sealedFlat&&c.startingFlow)mom[i]=rho[i]*c.speed*r/(2*h[i]);
        }
        initialMass=mass();
    }
    // Mass and face fluxes per radian.
    double mass() const {
        double m=0;
        for(int i=0;i<n;++i)m+=area[i]*rho[i]*h[i];
        return m;
    }
    double totalImpulse() const {
        double J=0;
        for(int i=0;i<n;++i) J+=area[i]*impulse[i];
        return 2*pi*J;
    }
    static double mm(double a,double b){
        return a*b<=0?0:std::copysign(std::min(std::abs(a),std::abs(b)),a);
    }
    // Reuse the reconstruction chosen in benard/source_model/step.cpp.
    static double muscl(double q,double a,double b){
        return q+(mm(a,4*b)+2*mm(b,4*a))/6.;
    }
    void predict(){
        for(int i=0;i<n;i++){
            vel[i]=mom[i]/rho[i]; pGuess[i]=gasR*Q[i];
        }
        for(int i=0;i<n;i++){
            const double w=vel[i];
            const double dl=w-(i?vel[i-1]:-w),du=i+1<n?vel[i+1]-w:dl;
            vp[i]=w-dt*w*(w>=0?dl:du)/dr;
        }
        for(int f=1;f<=n;++f){
            int i=f-1;
            bool outer=f==n;
            if(outer&&c.sealedFlat)continue;
            double hf=outer?1.5*hn[i]-.5*hn[i-1]:.5*(hn[i]+hn[f]);
            double rh=outer?rho[i]:.5*(rho[i]+rho[f]);
            double up=outer?1.5*vp[i]-.5*vp[i-1]:.5*(vp[i]+vp[f]);
            double fac=f*hf/(rh+12*dt*mu/sq(hf));
            freeFlux[f]=dr*fac*rh*up;
            conductance[f]=(outer?2:1)*fac;
        }
    }
    void faceFlux(){
        ++faceSolves;
        for(int f=1;f<=n;f++){
            double dp=(f==n?patm:pGuess[f])-pGuess[f-1];
            flux[f]=freeFlux[f]-dt*conductance[f]*dp;
        }
    }
    void solveTridiagonal(V& rhs){
        for(int i=0;i<n;++i){
            if(i){
                double w=left[i]/diag[i-1];
                diag[i]-=w*right[i-1]; rhs[i]-=w*rhs[i-1];
            }
            check(diag[i]>0,"singular film increment");
        }
        for(int i=n-1;i>=0;--i)
            rhs[i]=(rhs[i]-(i+1<n?right[i]*rhs[i+1]:0.))/diag[i];
    }
    // Frozen acoustic operator for a pressure defect. The actual
    // nonlinear mismatch is checked before any preconditioning.
    void pressureCorrection(){
        if(!c.precondition){
            for(int i=0;i<n;i++)pGuess[i]=gasR*Qn[i];
            return;
        }
        for(int i=0;i<n;i++){
            double b=(c.isothermal?1:1+gm)*gasR*Qn[i]*sq(dt)/(area[i]*hn[i]);
            left[i]=-b*conductance[i]; right[i]=-b*conductance[i+1];
            diag[i]=1.-left[i]-right[i];
            src[i]=gasR*Qn[i]-pGuess[i];
        }
        solveTridiagonal(src);
        for(int i=0;i<n;i++)pGuess[i]+=src[i];
    }
    // Implicit increment on moving annular control volumes.
    // q(face) = MUSCL(q^n) + upwind(q^{n+1}-q^n). The Thomas solve
    // includes implicit sink terms and the thickness change exactly.
    double increment(const V& old,V& dest,double inlet,bool momentum=false){
        for(int f=1;f<=n;f++){
            double F=flux[f];
            if(f==n){
                baseFlux[f]=F*(F>=0?old[n-1]:inlet);
            }else{
                int i=F>=0?f-1:f, s=F>=0?1:-1;
                double q=old[i];
                double back=i-s<0?(momentum?-q:q):i-s==n?q:old[i-s];
                double up=c.high?muscl(q,q-back,old[i+s]-q):q;
                baseFlux[f]=F*up;
            }
        }
        for(int i=0;i<n;++i){
            double z=dt/area[i], a=flux[i], b=flux[i+1];
            left[i]=-z*std::max(0.,a);
            right[i]=i+1<n?z*std::min(0.,b):0.;
            diag[i]=hn[i]+loss[i]+z*(std::max(0.,b)-std::min(0.,a));
            dest[i]=src[i]-(hn[i]-h[i]+loss[i])*old[i]-z*(baseFlux[i+1]-baseFlux[i]);
        }
        solveTridiagonal(dest);
        double out=baseFlux[n]+std::max(flux[n],0.)*dest[n-1];
        for(int i=0;i<n;++i)dest[i]+=old[i];
        return out;
    }
    double thermo(){
        std::fill(src.begin(),src.end(),0); std::fill(loss.begin(),loss.end(),0);
        double out=increment(rho,rn,rhoAir);
        for(int i=0;i<n;++i){
            check(rn[i]>0,"negative gas density");
            double dil=hn[i]-h[i]+dt*(flux[i+1]-flux[i])/area[i];
            // Parallel-gap closure with isothermal walls. In the energy
            // equation, p div u uses the same swept volume as mass.
            loss[i]=gm*dil+12*dt*lambda/(cv*hn[i]*rn[i]);
            src[i]=12*dt*(lambda*ambient+mu*sq(vel[i]))/(cv*hn[i]);
        }
        if(c.isothermal)for(int i=0;i<n;++i)Qn[i]=rn[i]*ambient;
        else increment(Q,Qn,patm/gasR);
        return out;
    }
    // Control only. With constant density, continuity gives all face
    // fluxes by summing swept annular volumes. Recover the pressure
    // backwards from the same predictor and drag with p(R)=patm.
    // Here Q is only a pressure proxy, not a temperature variable.
    double fixedDensity(){
        for(int i=0;i<n;++i){
            rn[i]=rhoAir;
            flux[i+1]=flux[i]+area[i]*(h[i]-hn[i])/dt;
        }
        double p=patm;
        for(int f=n;f>0;--f){
            int i=f-1;
            double hf=f==n?1.5*hn[i]-.5*hn[i-1]:.5*(hn[i]+hn[f]);
            double up=f==n?1.5*vp[i]-.5*vp[i-1]:.5*(vp[i]+vp[f]);
            double uf=flux[f]/(f*dr*hf);
            p+=(f==n?.5:1.)*dr*(rhoAir*(uf-up)/dt+12*mu*uf/sq(hf));
            pGuess[i]=p; Qn[i]=p/gasR;
        }
        return rhoAir*flux[n];
    }
    void advance(){
        check(step<c.steps,"beyond film window");
        surface.advance(Q,dt);
        for(int i=0;i<n;i++){
            hn[i]=c.h(step+1)+shape[i]+surface.drop[i]+surface.sheet[i];
            check(hn[i]>0,"contact before end of window");
            minGap=std::min(minGap,hn[i]);
        }
        predict();
        double outlet=0;
        if(c.constantDensity)outlet=fixedDensity();
        else for(int it=1;;++it){
            faceFlux();
            outlet=thermo();
            double err=0;
            for(int i=0;i<n;++i){
                check(Qn[i]>0 && std::isfinite(Qn[i]+rn[i]),"invalid gas state");
                err=std::max(err,std::abs(gasR*Qn[i]-pGuess[i]));
            }
            if(!c.implicitPressure || err<1.e-6){
                for(int i=0;i<n;++i)pGuess[i]=gasR*Qn[i];
                peakIter=std::max(peakIter,it);maxMismatch=std::max(maxMismatch,err);
                break;
            }
            check(it<60,"implicit face pressure failed");
            pressureCorrection();
        }
        for(int i=0;i<n;++i){
            double l=i?.5*(pGuess[i]+pGuess[i-1]):pGuess[i];
            double r=i+1<n?.5*(pGuess[i]+pGuess[i+1]):(c.sealedFlat?pGuess[i]:patm);
            src[i]=-dt*hn[i]*(r-l)/dr;
            loss[i]=dt*12*mu/(rn[i]*hn[i]);
            impulse[i]+=dt*(gasR*Q[i]-patm); // same left endpoint as the liquid response
        }
        increment(mom,mn,0,true);
        double before=mass();
        rho.swap(rn); Q.swap(Qn); mom.swap(mn); h.swap(hn); step++;
        outflow+=dt*outlet;
        double m=mass();
        maxBalance=std::max(maxBalance,std::abs(m+outflow-initialMass)/initialMass);
        maxStepBalance=std::max(maxStepBalance,std::abs(m+dt*outlet-before)/initialMass);
        for(int i=0;i<n;++i){
            double cs=std::sqrt((1+gm)*gasR*(c.constantDensity?ambient:Q[i]/rho[i]));
            check(std::isfinite(mom[i]+cs),"non-finite gas velocity");
            maxMach=std::max(maxMach,std::abs(mom[i]/rho[i])/cs);
            maxCa=std::max(maxCa,dt*cs/dr);
        }
    }
    void finish(){while(step<c.steps)advance();}
};
} // namespace film
