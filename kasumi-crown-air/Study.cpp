#include "AirFilm.hpp"
#include <iomanip>
#include <iostream>
#include <fstream>
#include <string>
#include <chrono>
namespace {
using namespace film;
void writeProfile(std::ostream& f,const std::string& name,const Gas& a) {
    for(int i=0;i<a.n;++i){
        double bottom=-a.surface.sheet[i];
        f<<name<<','<<a.step*100/a.c.steps<<','<<-a.c.h(a.step)/a.c.speed*1e6<<','
         <<a.c.r(i)*1e6<<','<<a.h[i]*1e6<<','<<(a.h[i]+bottom)*1e6<<','<<bottom*1e6
         <<','<<(a.Q[i]*gasR-patm)*1e-3<<','<<a.rho[i]/rhoAir<<',';
        if(!a.c.constantDensity)f<<a.Q[i]/a.rho[i];
        f<<','<<a.mom[i]/a.rho[i]<<'\n';
    }
}
double validatePiston(int count,bool fixedTemp){
    Input c;c.n=24;c.steps=count;c.initial=10e-6;c.stop=5e-6;
    c.transport=false;c.deflect=false;c.sealedFlat=true;c.isothermal=fixedTemp;
    Gas a(c);a.finish();
    double expected=patm*std::pow(c.initial/c.stop,fixedTemp?1:1+gm);
    double err=0;
    for(int i=0;i<c.n;++i){
        err=std::max(err,std::abs(a.Q[i]*gasR/expected-1));
        check(std::abs(a.mom[i])<1e-10,"piston has radial velocity");
        check(std::abs(a.rho[i]/rhoAir-2)<1e-11,"sealed cylinder mass");
    }
    std::cout<<(fixedTemp?"isothermal":"adiabatic")<<" piston nSteps="<<count
             <<" p="<<a.Q[0]*gasR<<" expected="<<expected<<" error="<<err<<'\n';
    return err;
}
void invariants(){
    check(validatePiston(500,true)<1.e-11,"isothermal piston error");
    double initial=validatePiston(500,false),coarse=validatePiston(1000,false);
    double fine=validatePiston(2000,false);
    check(coarse<.52*initial,"adiabatic first-order 500 to 1000");
    check(fine<1.1e-4 && fine<.52*coarse,"adiabatic first-order convergence");
    Input c;c.n=48;c.steps=1000;
    Surfaces s(c);V uniform(c.n,1.4*patm/gasR);
    s.advance(uniform,c.dt());
    for(double v:s.drop)check(std::abs(v)<1.e-17,"liquid constant mode");
    for(int i=0;i<c.n;i++)uniform[i]+=1000*std::cos(i*.082)/gasR;
    s.advance(uniform,c.dt());
    double vol=0;
    for(int i=0;i<c.n;i++)vol+=(s.drop[i]+s.sheet[i])*c.r(i)*c.dr();
    check(std::abs(vol)<1.e-25 && s.drop[0]>0 && s.sheet[0]>0,"liquid response");
    check(Gas::muscl(0,-1,1)==0 && Gas::muscl(2,1,1)==2.5,"MUSCL");
    std::cout<<"linear liquid modal displaced volume per radian (m3) "<<vol<<'\n';
}
void run(std::ostream& out,std::ostream* prof,const std::string& label,Input c){
    auto t=std::chrono::steady_clock::now();
    Gas a(c);
    if(prof)writeProfile(*prof,label,a);
    double peak=0,peakT=0,liquidVol=0,energyBalance=0;
    V oldQ(a.n),oldH(a.n);
    for(int j=1;j<=c.steps;++j){
        oldQ=a.Q;oldH=a.h;
        a.advance();
        if(!c.constantDensity&&!c.isothermal){
            double bal=a.dt*cv*a.flux.back()*(a.flux.back()<0?patm/gasR:a.Q.back());
            for(int i=0;i<a.n;i++){
                double dV=a.area[i]*(a.h[i]-oldH[i])+a.dt*(a.flux[i+1]-a.flux[i]);
                double dE=cv*a.area[i]*(a.h[i]*a.Q[i]-oldH[i]*oldQ[i]);
                double heat=12*a.area[i]*a.dt*(a.lambda*(ambient-a.Q[i]/a.rho[i])+a.mu*sq(a.vel[i]))/a.h[i];
                bal+=dE+dV*gasR*a.Q[i]-heat;
            }
            energyBalance=std::max(energyBalance,std::abs(bal)/(a.initialMass*ambient*cv));
        }
        if(prof && j%(c.steps/100)==0)writeProfile(*prof,label,a);
        double vol=0;
        for(int i=0;i<c.n;++i){
            peak=std::max(peak,gasR*a.Q[i]-patm);
            peakT=std::max(peakT,a.Q[i]/a.rho[i]);
            vol+=a.area[i]*(a.surface.drop[i]+a.surface.sheet[i]);
        }
        liquidVol=std::max(liquidVol,std::abs(vol));
    }
    const double time=std::chrono::duration<double,std::milli>(std::chrono::steady_clock::now()-t).count();
    double p=(gasR*a.Q[0]-patm)*.001;
    out<<label<<','<<c.n<<','<<c.steps<<','<<c.lateral*1e6<<','<<c.initial*1e6<<','<<c.stop*1e6
       <<','<<c.dr()*1e6<<','<<c.dt()*1e9<<','<<a.h[0]*1e6<<','<<a.minGap*1e6
       <<','<<a.surface.drop[0]*1e6<<','<<a.surface.sheet[0]*1e6<<','<<p<<','<<peak*.001
       <<','<<a.rho[0]/rhoAir<<',';
    if(c.constantDensity)out<<",";
    else out<<a.Q[0]/a.rho[0]<<','<<peakT;
    out<<','<<a.totalImpulse()*1.e9<<','<<a.impulse[0]<<','<<a.maxMach<<','<<a.maxCa
       <<','<<a.maxBalance<<','<<a.maxStepBalance<<','<<a.peakIter<<','<<a.maxMismatch
       <<','<<liquidVol<<',';
    if(!c.constantDensity&&!c.isothermal)out<<energyBalance;
    out<<'\n';
    std::cout<<std::setw(17)<<label<<" center_kPa="<<p<<" Hmin_um="<<1e6*a.minGap
             <<" J_nNs="<<a.totalImpulse()*1.e9<<" runtime_including_IO_ms="<<time<<'\n';
    check(energyBalance<1.e-11 && a.maxBalance<1.e-11 && a.minGap>0 && a.maxMach<1 && liquidVol<1.e-23,"film checks");
}
}
int main(int argc,char**argv){
try{
    std::cout<<std::setprecision(10);invariants();
    std::string dir=argc>1?argv[1]:"data";
    std::ofstream out(dir+"/study.csv"),prof(dir+"/profiles.csv");
    out.exceptions(std::ios::failbit|std::ios::badbit);prof.exceptions(std::ios::failbit|std::ios::badbit);
    out<<std::setprecision(12)<<"case,n,steps,L_um,h0_um,stop_um,dr_um,dt_ns,center_gap_um,min_gap_um,drop_lift_um,sheet_depression_um,center_kPa,peak_kPa,center_rho_ratio,center_T_K,peak_T_K,impulse_nNs,center_Pas,max_mach,max_acoustic_cfl,mass_balance_error,step_mass_error,max_p_iterations,max_p_change_Pa,max_liquid_displaced_m3_per_rad,max_internal_energy_error\n";
    prof<<std::setprecision(10)<<"case,frame,t_us,r_um,h_um,upper_um,lower_um,gauge_kPa,rho_ratio,T_K,u_ms\n";
    Input c;
    run(out,&prof,"coupled",c);
    c.deflect=false;run(out,&prof,"rigid",c);
    c={};c.isothermal=true;run(out,&prof,"isothermal",c);
    c={};c.constantDensity=true;run(out,&prof,"constant_rho",c);
    prof.close();
    c={};c.implicitPressure=false;run(out,nullptr,"old_face_p",c);
    c={};c.high=false;run(out,nullptr,"first_order",c);
    c={};c.startingFlow=false;run(out,nullptr,"rest_start",c);
    c={};c.n=48;c.steps=1000;run(out,nullptr,"coarse",c);
    c={};c.steps=4000;run(out,nullptr,"half_dt",c);
    c.n=192;run(out,nullptr,"fine",c);
    c.steps=8000;run(out,nullptr,"fine_half_dt",c);
    c={};c.n=72;c.lateral=.00036;run(out,nullptr,"narrow",c);
    c={};c.n=120;c.lateral=.00060;run(out,nullptr,"wide",c);
    c={};c.initial=11e-6;c.steps=1000;run(out,nullptr,"short_start",c);
    c={};c.initial=31e-6;c.steps=3000;run(out,nullptr,"early_start",c);
    c={};c.stop=2e-6;c.steps=1900;run(out,nullptr,"stop_2",c);
    out.close();
    std::ofstream pair(dir+"/pairs.csv");
    pair.exceptions(std::ios::failbit|std::ios::badbit);
    pair<<std::setprecision(12)<<"series,start_um,L_um,n,steps,air_kPa,const_kPa,reduction_pct,air_nNs,const_nNs,air_gap_um,const_gap_um\n";
    for(int h0:{11,21,31,41,61,81,101})for(int n:{72,96,120}){
        if(h0>31&&n!=96)continue;
        Input cond;cond.initial=h0*1e-6;cond.steps=100*(h0-1);cond.n=n;cond.lateral=n*5.e-6;
        Gas gas(cond);gas.finish();
        cond.constantDensity=true;
        Gas control(cond);control.finish();
        double p=(gasR*gas.Q[0]-patm)*.001,p0=(gasR*control.Q[0]-patm)*.001;
        check(gas.maxBalance<1.e-11&&control.maxBalance<1.e-11,"pair mass balance");
        pair<<(h0<=31?"sweep":"longer_start")<<','<<h0<<','<<cond.lateral*1e6<<','<<n<<','<<cond.steps
            <<','<<p<<','<<p0<<','<<100*(1-p/p0)<<','<<gas.totalImpulse()*1e9<<','<<control.totalImpulse()*1e9
            <<','<<gas.minGap*1e6<<','<<control.minGap*1e6<<'\n';
    }
    pair.close();std::cout<<"PASS\n";
}catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 1;}
}
