#include "Crown.hpp"
#include <chrono>
#include <cstdlib>
int main(int argc,char**argv){
    int N=argc>1?atoi(argv[1]):480;
    Crown c(argc>2?atof(argv[2]):3.65,argc>3?atof(argv[3]):.20);
    puts("step,tU_D,ms,substeps,iterations,relative,max_div,volume,umax,rimR,rimH,offset_cells,raw_drift_sum");
    for(int n=0;n<=N;n++){
        auto t=std::chrono::steady_clock::now();
        c.advance();
        double wall=std::chrono::duration<double,std::milli>(std::chrono::steady_clock::now()-t).count();
        double R=0,H=0;
        for(int j=0;j<c.ny;j++)for(int i=0;i<c.nx;i++){
            int k=c.at(i,j);if(c.phi[k]<0&&c.phi[k+c.stride]>=0){
                double h=(j+.5-c.phi[k]/(c.phi[k+c.stride]-c.phi[k]))/c.D-c.film;
                if(h>H){H=h;R=(i+.5)/c.D;}
            }
        }
        printf("%d,%.7f,%.5f,%d,%d,%.6g,%.6g,%.8f,%.5f,%.4f,%.4f,%.5g,%.6g\n",n,c.time,wall,c.substeps,c.it,c.res,c.maxdiv,c.volume(),c.umax,R,H,c.volumeShift,c.rawError);
        if(n%20==0){char path[200];snprintf(path,sizeof(path),"build/m%04d.pgm",n);
            FILE*f=fopen(path,"wb");fprintf(f,"P5\n%d %d\n255\n",c.nx*2,c.ny);
            for(int j=c.ny-1;j>=0;j--)for(int i=-c.nx;i<c.nx;i++)
                fputc(int(std::clamp(128.f-150*c.phi[c.at(i<0?-i-1:i,j)],0.f,255.f)),f);
            fclose(f);
        }
    }
}
