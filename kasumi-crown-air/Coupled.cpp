#include "Profile.hpp"
#include <iostream>
#include <fstream>
#include <iomanip>
#include <string>
using Mode=film::Bridge::Mode;
void test(std::ostream& trace,std::ostream& summary,const char* name,Mode m,double thickness=.18,int parts=1,int n=96){
    Crown a(3.65,thickness);
    auto& b=a.cushion;
    b.mode=m;b.segments=parts;b.input.n=n;b.input.steps=2000*n/96;
    a.reset();ks::Profile p;
    double err=0,div=0,drift=0;
    for(int step=0;step<300;step++){
        a.advance();p.extract(a);
        err=std::max(err,a.res);div=std::max(div,a.maxdiv);
        drift=std::max(drift,std::abs(a.volume()/a.volume0-1));
        int j=0;while(j<a.ny&&a.wet[a.at(0,j)])++j;
        double vf=a.v[a.at(0,j)]*a.speed;
        trace<<name<<','<<step<<','<<1000*a.time*a.diameter/a.speed<<','<<a.substeps<<','<<a.it
             <<','<<a.res<<','<<a.maxdiv<<','<<a.volume()<<','<<3*p.r<<','<<3*p.h
             <<','<<vf<<','<<b.impulseMapped*1e9<<','<<b.loadedSteps<<'\n';
    }
    double goal=b.gas?b.gas->totalImpulse():0.;
    summary<<name<<','<<thickness*3<<','<<n<<','<<parts<<','<<b.loadedSteps<<','<<goal*1.e9<<','
           <<b.impulseMapped*1.e9<<','<<err<<','<<div<<','<<drift<<','<<3*p.r<<','<<3*p.h<<'\n';
    std::cout<<name<<" mapped_nNs="<<b.impulseMapped*1.e9<<" steps="<<b.loadedSteps
             <<" peak_relative_residual="<<err<<" R="<<3*p.r<<" H="<<3*p.h<<std::endl;
    film::check(err<1.e-5&&div<1.e-5&&drift<1.e-5&&p.h>1.,"Crown projection/geometry");
    if(b.loaded())film::check(b.loadedSteps>=2&&b.transferred==b.bins&&goal>0&&
        std::abs(goal-b.impulseMapped)<1e-7*goal,"lost annular pressure impulse");
    else film::check(b.loadedSteps==0&&b.impulseMapped==0.,"control got pressure");
}
int main(int argc,char**argv){
try{
    std::string root=argc>1?argv[1]:"data";
    std::ofstream f(root+"/coupled.csv"),s(root+"/endpoints.csv");
    f.exceptions(std::ios::badbit|std::ios::failbit);s.exceptions(std::ios::badbit|std::ios::failbit);
    f<<std::setprecision(12)<<"case,frame,time_ms,substeps,it,true_rel,max_div,volume,rimR_mm,rimH_mm,axis_first_surface_v_ms,impulse_nNs,loaded_steps\n";
    s<<std::setprecision(12)<<"case,H_mm,air_cells,parts,loaded_steps,source_nNs,mapped_nNs,peak_res,peak_div,peak_volume_error,rimR_mm,rimH_mm\n";
    test(f,s,"original",Mode::original);
    test(f,s,"no_load",Mode::unloaded);
    test(f,s,"air",Mode::compressible);
    test(f,s,"constant_rho",Mode::constant);
    test(f,s,"fine_air",Mode::compressible,.18,1,192);
    test(f,s,"split_no_load",Mode::unloaded,.18,4);
    test(f,s,"split_air",Mode::compressible,.18,4);
    test(f,s,"thin",Mode::compressible,.16);
    test(f,s,"thick",Mode::compressible,.20);
    f.close();s.close();
    std::cout<<"PASS\n";
}catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 1;}}
