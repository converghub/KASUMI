// Exercise the changed DC paths in the same solver before and after
// failure, including non-planar storage and a singular reference.
#include "cascade_band.cpp"
#include <iostream>

int main(){
    using namespace band;
    int passed=0;
    for(int k : {8,9})for(int ny : {4,8})for(int nz : {4,16}){
        const Layout grid(5,ny,nz);
        const int n=grid.size,m=grid.m;
        V exterior(5,0.),rho(n,1.),s(n,0.),p(n),f(3*n),u(3*n);
        for(int i=0;i<3*n;++i)
            if(i<n-m || i>=n)u[i]=(((i*3+7)%37)-18)*0x1p-7;
        for(R mass : {0.,0.75,0x1p-60}){
            Solver solver(grid,1,3,1.,mass,k,nullptr,exterior.data());
            Stats stats{};
            for(int frame=0;frame<8;++frame){
                for(int i=0;i<m;++i){
                    s[m+i]=s[3*m+i]=mass;
                    rho[2*m+i]=frame%3==1&&i%5==0?2.:1.;
                    s[2*m+i]=frame%4==1?mass:frame%4==2?12.:frame%4==3&&i%3==2?0.:2.;
                }
                int status=solver.run(rho.data(),s.data(),u.data(),p.data(),f.data(),stats,1.e-9,3000);
                require(status==0 && stats.max_defect<=1.e-9,"physical pressure check");
                V values(size_t(stats.faces),0.);
                std::vector<std::uint32_t> slots(size_t(stats.faces),0);
                solver.seed(slots.data(),values.data(),int(slots.size()));
                for(size_t i=0;i<slots.size();++i)
                    require(slots[i]<3u*unsigned(n) && std::isfinite(values[i]),"support witness");
                ++passed;
            }
            auto reject=[&](R& field){
                bool caught=false;
                const R old=field;
                field=old+1.;
                try{ solver.run(rho.data(),s.data(),u.data(),p.data(),f.data(),stats,1.e-9,3000); }
                catch(const std::invalid_argument&){ caught=true; }
                field=old;
                require(caught,"invalid pressure data accepted");
            };
            reject(s[0]);
            reject(rho[m]);
            reject(u[n-1]);
            require(solver.run(rho.data(),s.data(),u.data(),p.data(),f.data(),stats,1.e-9,3000)==0,
                    "reuse after failure");
            ++passed;
        }
    }
    std::cout<<"passed "<<passed<<" solves and 72 rejections\n";
}
