// Real two-dimensional Fourier planes. Pack exactly m=ny*nz doubles so
// all scalar spectral operators act by simple elementwise multiplication.
// Accelerate and portable kernels use identical packing and normalization.
#pragma once
#include <algorithm>
#include <cmath>
#include <complex>
#include <limits>
#include <memory>
#include <stdexcept>
#include <vector>
#if defined(__APPLE__) && !defined(KASUMI_PORTABLE)
#include <Accelerate/Accelerate.h>
#define KASUMI_VDSP 1
#else
#define KASUMI_VDSP 0
#endif

namespace band {
using R = double;
using V = std::vector<R>;
using Ptr = const R*;
inline void require(bool b, const char* e) { if (!b) throw std::invalid_argument(e); }
inline int ilog2(int n){
    require(n >= 4 && n <= 2048 && !(n & (n-1)), "FFT length must be 4..2048, power of 2");
    int k=0;
    while (n>1) { n/=2; ++k; }
    return k;
}

class PlaneFFT {
    [[maybe_unused]] int ly,lz;
    V buf;
#if KASUMI_VDSP
    FFTSetupD plan;
#else
    using C = std::complex<R>;
    std::vector<C> wave, work;
    void fft(C* p,int n,int inc,bool inv){
        for (int i=1,j=0;i<n;++i){
            int bit=n>>1;
            for (;j&bit;bit>>=1) j^=bit;
            j^=bit;
            if(i<j)std::swap(p[i*inc],p[j*inc]);
        }
        for (int k=1;k<n;k*=2){
            const int step=int(wave.size())/(2*k);
            for(int i=0;i<n;i+=2*k) for(int j=0;j<k;++j){
                const C w=inv?std::conj(wave[j*step]):wave[j*step];
                const C a=p[(i+j)*inc],b=p[(i+j+k)*inc]*w;
                p[(i+j)*inc]=a+b;
                p[(i+j+k)*inc]=a-b;
            }
        }
    }
    void fft2(bool inv){
        for(int y=0;y<ny;++y)fft(work.data()+y*nz,nz,1,inv);
        for(int z=0;z<nz;++z)fft(work.data()+z,ny,nz,inv);
    }
#endif
    // Logical frequency and component in the split real transform.
    struct Slot { int row,col; bool im; };
    Slot slot(int k) const{
        const int half=m/2;
        const int p=k%half;
        const int j=p/(nz/2), u=p%(nz/2);
        if(u) return {j,u,k>=half};
        return {j==1 ? ny/2 : j/2, k>=half ? nz/2 : 0, j>=2 && bool(j&1)};
    }
public:
    const int ny,nz,m;
    V eigen;
    PlaneFFT(int a,int b):ly(ilog2(a)),lz(ilog2(b)),buf(2*std::max(a,b/2)),
        ny(a),nz(b),m(a*b),eigen(m){
#if KASUMI_VDSP
        plan=vDSP_create_fftsetupD(std::max(ly,lz),kFFTRadix2);
        require(plan,"FFT setup failed");
#else
        wave.resize(std::max(a,b)); work.resize(m);
        for(size_t i=0;i<wave.size();++i)
            wave[i]=std::polar(R(1),-2*std::acos(-1.)*R(i)/wave.size());
#endif
        const auto lam=[](int i,int n){
            const R s=std::sin(std::acos(-1.)*std::min(i,n-i)/n);
            return 4*s*s;
        };
        for(int k=0;k<m;++k){
            const auto f=slot(k);
            eigen[k]=lam(f.row,ny)+lam(f.col,nz);
        }
    }
    PlaneFFT(const PlaneFFT&)=delete;
    PlaneFFT& operator=(const PlaneFFT&)=delete;
    ~PlaneFFT(){
#if KASUMI_VDSP
        vDSP_destroy_fftsetupD(plan);
#endif
    }
    void forward(Ptr src, R* dst){
#if KASUMI_VDSP
        // No type-punning: src and dst are disjoint double arrays.
        R* a=dst;
        R* b=dst+m/2;
        for(int k=0;k<m/2;++k){a[k]=src[2*k]; b[k]=src[2*k+1];}
        DSPDoubleSplitComplex c{a,b},tmp{buf.data(),buf.data()+buf.size()/2};
        vDSP_fft2d_zriptD(plan,&c,1,nz/2,&tmp,lz,ly,FFT_FORWARD);
#else
        for(int k=0;k<m;++k) work[k]=2*src[k];
        fft2(false);
        for(int k=0;k<m;++k){
            const auto f=slot(k);
            const auto x=work[f.row*nz+f.col];
            dst[k]=f.im?x.imag():x.real();
        }
#endif
    }
    void inverse(R* src,R* dst,R factor=1,bool add=false){
        const R scale=factor/(2*m);
#if KASUMI_VDSP
        R* a=src;
        R* b=src+m/2;
        DSPDoubleSplitComplex c{a,b},tmp{buf.data(),buf.data()+buf.size()/2};
        vDSP_fft2d_zriptD(plan,&c,1,nz/2,&tmp,lz,ly,FFT_INVERSE);
        if(add){
            for(int k=0;k<m/2;++k){dst[2*k]+=scale*a[k]; dst[2*k+1]+=scale*b[k];}
        }else{
            for(int k=0;k<m/2;++k){dst[2*k]=scale*a[k]; dst[2*k+1]=scale*b[k];}
        }
#else
        std::fill(work.begin(),work.end(),C(0,0));
        for(int k=0;k<m;++k){
            const auto f=slot(k);
            const int j=f.row*nz+f.col;
            if(f.im) work[j].imag(src[k]); else work[j].real(src[k]);
        }
        for(int i=0;i<ny;++i)for(int j=0;j<nz;++j){
            if(j>nz/2 || ((j==0 || j==nz/2) && i>ny/2))
                work[i*nz+j]=std::conj(work[((ny-i)%ny)*nz+(nz-j)%nz]);
        }
        fft2(true);
        for(int k=0;k<m;++k)dst[k]=(add?dst[k]:0)+work[k].real()*scale;
#endif
    }
};
} // namespace band
