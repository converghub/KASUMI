#pragma once

#include <array>
#include <fstream>
#include <string>
#include <stdexcept>
#include <cmath>
#include <numbers>
#include <vector>

namespace plume {
namespace detail {
// Orthonormal eigenvectors of the cell-centred 1D Neumann Laplacian.
template<int N> struct Cosines {
    double phi[N][N], lambda[N];
    Cosines() {
        for(int k=0;k<N;++k){
            const double a=std::numbers::pi*k/N;
            lambda[k]=2.0-2.0*std::cos(a);
            const double scale=std::sqrt((k?2.0:1.0)/N);
            for(int i=0;i<N;++i)phi[k][i]=scale*std::cos(a*(i+0.5));
        }
    }
};
}

// For each heater column (x,z), the sum of its first four upward pressure
// corrections telescopes to p(x,0,z)-p(x,4,z). Solve Lw=e(x,0,z)-e(x,4,z)
// on the 12x8x6 coarse grid. Then w^T r measures this observable's error.
// Rows are indexed by z*12+x, and each row uses flowLaplace's x-fast layout.
inline std::vector<float> makeTable() {
    constexpr int nx=12,ny=8,nz=6,cells=nx*ny*nz;
    const detail::Cosines<nx> X;
    const detail::Cosines<ny> Y;
    const detail::Cosines<nz> Z;
    // The vertical source is identical for all columns. Its ky=0 coefficient
    // is zero, so omitting that band also fixes the constant null mode.
    double response[nz][nx][ny]={};
    for(int kz=0;kz<nz;++kz)for(int kx=0;kx<nx;++kx){
        for(int ky=1;ky<ny;++ky){
            const double eigen=X.lambda[kx]+Y.lambda[ky]+Z.lambda[kz];
            const double weight=(Y.phi[ky][0]-Y.phi[ky][4])/eigen;
            for(int y=0;y<ny;++y)response[kz][kx][y]+=weight*Y.phi[ky][y];
        }
    }
    std::vector<float> table(nx*nz*cells);
    for(int z=0;z<nz;++z)for(int x=0;x<nx;++x){
        std::array<double,cells> row{};
        for(int kz=0;kz<nz;++kz)for(int kx=0;kx<nx;++kx){
            const double source=X.phi[kx][x]*Z.phi[kz][z];
            for(int iz=0;iz<nz;++iz)for(int iy=0;iy<ny;++iy){
                const double a=source*Z.phi[kz][iz]*response[kz][kx][iy];
                for(int ix=0;ix<nx;++ix)row[(iz*ny+iy)*nx+ix]+=a*X.phi[kx][ix];
            }
        }
        for(int i=0;i<cells;++i)table[(z*nx+x)*cells+i]=static_cast<float>(row[i]);
    }
    return table;
}
// Extend the analytic coarse adjoint only in two-observation mode.
inline void appendFine(std::vector<float>& table,const std::string& dir){
    table.reserve((144+2*192*96)*576);
    auto append=[&](const char* file,size_t columns){
        size_t n=table.size(),count=columns*576;
        table.resize(n+count);
        std::ifstream in(dir+"/"+file,std::ios::binary);
        if(!in.read(reinterpret_cast<char*>(table.data()+n),count*sizeof(float)) || in.peek()!=EOF)
            throw std::runtime_error(std::string("Missing or invalid ")+file+" (run make tables)");
    };
    append("coarse2.f32",72);append("fine.f32",192*96);append("fine2.f32",192*96);
}
} // namespace plume
