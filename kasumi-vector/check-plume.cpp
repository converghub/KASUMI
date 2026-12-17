#include "Plume.hpp"
#include <algorithm>
#include <chrono>
#include <cstdio>
#include <limits>
#include <numeric>
#include <random>

namespace {
constexpr int nx=12,ny=8,nz=6,count=nx*ny*nz;
using Field=std::array<double,count>;
constexpr int at(int x,int y,int z){return x+nx*(y+ny*z);}

// Accumulate the two fluxes of each interior edge once. Boundary fluxes vanish.
Field laplace(const Field& p) {
    Field result{};
    auto edge=[&](int i,int j){
        result[i]+=p[i]-p[j];
        result[j]+=p[j]-p[i];
    };
    for(int z=0;z<nz;++z)for(int y=0;y<ny;++y)for(int x=0;x<nx;++x){
        int i=at(x,y,z);
        if(x)edge(i,at(x-1,y,z));
        if(y)edge(i,at(x,y-1,z));
        if(z)edge(i,at(x,y,z-1));
    }
    return result;
}

Field sample(const std::vector<float>& table,float x,float z) {
    float u=std::clamp((x+.75f)*8-.5f,0.f,11.f),v=std::clamp((z+.375f)*8-.5f,0.f,5.f);
    int x0=int(u),x1=std::min(x0+1,11),z0=int(v),z1=std::min(z0+1,5);
    Field w{};
    for(int i=0;i<count;++i){
        auto row=[&](int ix,int iz){return table[(iz*nx+ix)*count+i];};
        auto pair=[&](int iz){return std::lerp(row(x0,iz),row(x1,iz),u-x0);};
        w[i]=std::lerp(pair(z0),pair(z1),v-z0);
    }
    return w;
}

// Independently evaluate piecewise-linear basis functions at every column
// centre. Renormalizing at the domain walls implements a constant extension.
Field target(double x,double z) {
    Field j{};
    double sum=0;
    for(int k=0;k<nz;++k)for(int i=0;i<nx;++i){
        double wx=std::max(0.,1.-std::abs(x-((i+.5)/8-.75))*8);
        double wz=std::max(0.,1.-std::abs(z-((k+.5)/8-.375))*8);
        j[at(i,0,k)]=wx*wz;
        j[at(i,4,k)]=-wx*wz;
        sum+=wx*wz;
    }
    for(auto& a:j)a/=sum;
    return j;
}
}

int main(){
    auto start=std::chrono::steady_clock::now();
    auto table=plume::makeTable();
    double ms=std::chrono::duration<double,std::milli>(std::chrono::steady_clock::now()-start).count();
    if(table.size()!=72*576)return 1;
    std::mt19937 rng(20261216);
    std::array<Field,5> p{};
    for(int z=0;z<nz;++z)for(int y=0;y<ny;++y)for(int x=0;x<nx;++x){
        int i=at(x,y,z);
        p[0][i]=1.;
        p[1][i]=y/7.;
        p[2][i]=std::sin(.43*x+.31*y-.79*z);
        p[3][i]=(x+y+z)%2?1.:-1.;
        p[4][i]=2.*rng()/rng.max()-1.;
    }
    auto rhs=p;
    for(auto& r:rhs)r=laplace(r);

    double maxMean=0,maxDefect=0,maxGoal=0;
    int checks=0;
    auto measure=[](double& peak,double x){
        peak=std::isfinite(x)?std::max(peak,std::abs(x)):std::numeric_limits<double>::infinity();
    };
    auto check=[&](const Field& w,const Field& j){
        ++checks;
        measure(maxMean,std::accumulate(w.begin(),w.end(),0.)/count);
        auto b=laplace(w);
        for(int i=0;i<count;++i)measure(maxDefect,b[i]-j[i]);
        for(std::size_t s=0;s<p.size();++s){
            double flux=0;
            for(int z=0;z<nz;++z)for(int x=0;x<nx;++x)for(int y=0;y<4;++y)
                flux+=j[at(x,0,z)]*(p[s][at(x,y,z)]-p[s][at(x,y+1,z)]);
            measure(maxGoal,std::inner_product(w.begin(),w.end(),rhs[s].begin(),0.)-flux);
        }
    };
    for(int k=0;k<72;++k){
        Field w{},j{};
        std::copy_n(table.begin()+k*count,count,w.begin());
        j[at(k%nx,0,k/nx)]=1;
        j[at(k%nx,4,k/nx)]=-1;
        check(w,j);
    }
    for(int a=-24;a<=24;++a)for(int b=-12;b<=12;++b){
        float x=a/32.f,z=b/32.f;
        check(sample(table,x,z),target(x,z));
    }
    for(int a=0;a<256;++a){
        float x=float(1.5*rng()/rng.max()-.75),z=float(.75*rng()/rng.max()-.375);
        check(sample(table,x,z),target(x,z));
    }
    std::printf("Plume LUT %zu floats, %.4f ms. 72 rows, %d interpolations, %zu pressure fields.\n",
                table.size(),ms,checks-72,p.size());
    std::printf("Max |mean| %.9g, max |Lw-j| %.9g, max |w^T Lp-j^T p| %.9g\n",
                maxMean,maxDefect,maxGoal);
    constexpr double eps=std::numeric_limits<float>::epsilon();
    return maxMean<1.e-8&&maxDefect<8*eps&&maxGoal<32*eps?0:1;
}
