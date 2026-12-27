// Standalone address/undefined-behaviour smoke test for every verifier mode.
#include "cascade_adaptive.cpp"
#include <iostream>

int main(){
    using namespace adaptive;
    for(int k=0;k<12;++k){
        Grid g(2+k%6,2+(k*3)%7,2+(k*5)%8,64);
        Workspace w(g,1+k%4);
        const int n=g.n;
        std::vector<double> p(n),rho(n),real(n),s(n),u(3*n),f(3*n);
        // Small values keep both valid and deliberately invalid examples
        // away from the checked arithmetic limits of the reference.
        for(int i=0;i<n;++i){
            p[i]=((i+3*k)%17-8)*0x1p-12;
            rho[i]=i%3==0?1.:i%3==1?11.:100.;
            real[i]=.501+(i%11)*.179;
            s[i]=(i%4+1)*0x1p-19;
        }
        for(int i=0;i<3*n;++i){
            f[i]=(i*7%13-6)*0x1p-12;
            u[i]=(i*3%17-8)*0x1p-11;
            if(i>=n-g.m&&i<n)u[i]=f[i]=0.;
        }
        std::vector<L> h(6*n),h0(6*n),out(words),old(words),var(extra);
        double ex[4],a[8];
        if(g.a>=4)inspect(g,1,g.a-2,100.,0.,rho.data(),s.data(),a);
        for(int mode=0;mode<3;++mode){
            generate(g,s.data(),p.data(),f.data(),mode,h0.data(),0,nullptr,nullptr);
            if(mode==1)w.generate(s.data(),p.data(),f.data(),h.data(),0,nullptr,nullptr);
            else h=h0;
            guard(h==h0,"witness differed");
            verify(g,rho.data(),s.data(),u.data(),p.data(),f.data(),100,11,mode,
                   h.data(),old.data(),words);
            w.verify<false>(rho.data(),s.data(),u.data(),p.data(),f.data(),100,11,mode,
                            h.data(),out.data(),words,var.data(),extra,ex);
            guard(out==old,"integer logs differed");
            w.verify<true>(real.data(),s.data(),u.data(),p.data(),f.data(),100,0,mode,
                           h.data(),out.data(),words,var.data(),extra,ex);
            h[0]^=1;
            bool caught=false;
            try{
                w.verify<true>(real.data(),s.data(),u.data(),p.data(),f.data(),100,0,mode,
                               h.data(),out.data(),words,var.data(),extra,ex);
            }catch(const std::domain_error&){caught=true;}
            guard(caught,"invalid witness accepted");
        }
    }
    std::cout<<"ASan/UBSan: 12 grids x 3 modes x 2 density paths, 36 forged witnesses rejected\n";
}
