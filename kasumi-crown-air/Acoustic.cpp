#include "AirFilm.hpp"
#include <chrono>
#include <iostream>
#include <iomanip>
#include <string>
using namespace film;
int main(){
    std::cout<<"steps,method,rep,status,completed,dt_ns,initial_C,max_it,face_solves,worst_accepted_Pa,center_kPa,impulse_nNs,elapsed_ms\n"<<std::setprecision(12);
    for(int count:{2000,1000,800,500,400,200}){
        for(int k=0;k<7;k++)for(int pass=0;pass<2;pass++){
            Input c;c.steps=count;c.precondition=(pass+k)%2;
            auto t=std::chrono::steady_clock::now();
            Gas a(c);
            std::string status="ok";
            try{a.finish();}
            catch(const std::runtime_error& ex){status=ex.what();}
            double wall=std::chrono::duration<double,std::milli>(std::chrono::steady_clock::now()-t).count();
            std::cout<<count<<','<<(c.precondition?"acoustic":"plain")<<','<<k<<','<<status<<','<<a.step<<','
                     <<a.dt*1.e9<<','<<a.dt*std::sqrt((1+gm)*gasR*ambient)/a.dr
                     <<','<<a.peakIter<<','<<a.faceSolves<<','<<a.maxMismatch<<',';
            if(status=="ok")std::cout<<(gasR*a.Q[0]-patm)*.001<<','<<a.totalImpulse()*1.e9;
            else std::cout<<',';
            std::cout<<','<<wall<<'\n';
        }
    }
}
