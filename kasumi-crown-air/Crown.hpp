#pragma once
// Single-liquid, axisymmetric staggered grid. Positions in mesh cells,
// velocities in units of impact speed. Y=0 is the solid bottom.
#include "AirBridge.hpp"
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdio>
#include <vector>
#include <stdexcept>
struct Crown {
    static constexpr int D=56, nx=4*D, ny=3*D, stride=nx+8, count=stride*(ny+8);
    static constexpr double diameter=.003, gravity=9.81, sigma=.072, rho=998;
    film::Bridge cushion;
    using Field=std::vector<float>;
    Field phi,u,v,buf,tmp,px,py,cap,depth,pr;
    struct Row { double d,x,y,rhs,ic; int k; };
    std::vector<Row> rows;
    std::vector<double> z,p,r,g,q;
    std::vector<uint8_t> wet;
    double speed,film,we,time=0,volume0,volumeShift=0,rawError=0,res=0,maxdiv=0,umax=1;
    int substeps=0,it=0;
    static int at(int i,int j) {return (j+4)*stride+i+4;}
    static float sq(float v){return v*v;}
    explicit Crown(double U=3.65,double H=.2):speed(U),film(H),we(rho*diameter*U*U/sigma) {
        for(Field *a:{&phi,&u,&v,&buf,&tmp,&px,&py,&cap,&depth,&pr})a->resize(count,0.f);
        for(auto *a:{&z,&p,&r,&g,&q})a->resize(count,0.);
        wet.resize(count,0);rows.resize(count);
        reset();
    }
    double startHeight=.53;
    void reset(){
        res=maxdiv=0;it=substeps=0;volumeShift=0;rawError=0;time=-startHeight;umax=1;
        for(auto *a:{&phi,&u,&v,&pr})std::fill(a->begin(),a->end(),0.f);
        for(int j=0;j<ny;j++)for(int i=0;i<nx;i++){
            int k=at(i,j);
            float h=(j+.5f)-D*film;
            float s=std::hypot(i+.5f,float(h-D*(startHeight+.5)))-D*.5f;
            phi[k]=std::min(s,h);wet[k]=phi[k]<0;
            v[k]=(std::hypot(i+.5f,float(h-.5-D*(startHeight+.5)))-D*.5f<h-.5f)?-1:0;
        }
        edge(phi);edge(v,0,1);edge(u,1,0);
        volume0=volume();
        cushion.reset(diameter,D,speed,film);
    }
    double volume()const{
        double vol=0;
        for(int j=0;j<ny;j++)for(int i=0;i<nx;i++)vol+=(i+.5)*std::clamp(.5f-phi[at(i,j)],0.f,1.f);
        return 6.283185307179586*vol/(D*D*D);
    }
    static void edge(Field& f,int X=0,int Y=0){
        for(int j=0;j<ny+Y;j++){
            if(X)f[at(0,j)]=f[at(nx,j)]=0;
            for(int l=1;l<=3;l++){
                f[at(-l,j)]=f[at(l-1+X,j)]*(X?-1:1);
                f[at(nx+X-1+l,j)]=f[at(nx-l,j)]*(X?-1:1);
            }
        }
        for(int i=-3;i<nx+X+3;i++){
            if(Y)f[at(i,0)]=f[at(i,ny)]=0;
            for(int l=1;l<=3;l++){
                f[at(i,-l)]=f[at(i,l-1+Y)]*(Y?-1:1);
                f[at(i,ny+Y-1+l)]=f[at(i,ny-l)]*(Y?-1:1);
            }
        }
    }
    static float mix(float a,float b,float t){return a+t*(b-a);}
    static float cubic(float a,float b,float c,float d,float t){
        return b+.5f*t*((c-a)+t*((2*a-5*b+4*c-d)+t*(3*(b-c)+d-a)));
    }
    static float sample(const Field&f,float x,float y,bool high=false) {
        x=std::clamp(x,-1.95f,nx+.95f);y=std::clamp(y,-1.95f,ny+.95f);
        int i=(int)std::floor(x),j=(int)std::floor(y);
        float a=x-i,b=y-j;int k=at(i,j);
        if(!high)return mix(mix(f[k],f[k+1],a),mix(f[k+stride],f[k+stride+1],a),b);
        auto line=[&](int m){return cubic(f[m-1],f[m],f[m+1],f[m+2],a);};
        float h=cubic(line(k-stride),line(k),line(k+stride),line(k+2*stride),b);
        return std::clamp(h,std::min({f[k],f[k+1],f[k+stride],f[k+stride+1]}),std::max({f[k],f[k+1],f[k+stride],f[k+stride+1]}));
    }
    void advect(const Field& f,Field& dest,int X,int Y,float dt) {
        for(int j=Y;j<ny;j++)for(int i=X;i<nx;i++){
            int k=at(i,j);
            if(phi[k]>4.6f) {dest[k]=(X||Y)?0:f[k];continue;}
            float x=i-.5f*X,y=j-.5f*Y;
            float a=x-.5f*dt*sample(u,x+.5f,y),b=y-.5f*dt*sample(v,x,y+.5f);
            dest[k]=sample(f,i-dt*sample(u,a+.5f,b),j-dt*sample(v,a,b+.5f),true);
        }
        edge(dest,X,Y);
    }
    // Pin the subcell zero crossing and solve the upwind Eikonal equation.
    void distance(){
        for(int j=0;j<ny;j++)for(int i=0;i<nx;i++){
            int k=at(i,j);float a=phi[k];wet[k]=a<0;
            float b=a<0?std::max(phi[k-1],phi[k+1]):std::min(phi[k-1],phi[k+1]);
            float c=a<0?std::max(phi[k-stride],phi[k+stride]):std::min(phi[k-stride],phi[k+stride]);
            float dx=(a<0)!=(b<0)?a-b:0,dy=(a<0)!=(c<0)?a-c:0;
            float l=dx*dx+dy*dy;
            depth[k]=l>1e-12f?std::abs(a)/std::sqrt(l):500.f;
        }
        edge(depth);
        for(int pass=0;pass<4;pass++){
            bool rx=pass&1,ry=pass&2;
            for(int j=0;j<ny;j++)for(int i=0;i<nx;i++){
                int k=at(rx?nx-1-i:i,ry?ny-1-j:j);
                if(depth[k]<.7071f)continue;
                float a=std::min(depth[k-1],depth[k+1]),b=std::min(depth[k-stride],depth[k+stride]);
                float t=std::min(a,b);
                if(t>=depth[k]||t>8)continue;
                float dl=a-b;
                depth[k]=std::min(depth[k],std::abs(dl)>=1?t+1:.5f*(a+b+std::sqrt(2-dl*dl)));
            }
        }
        for(int j=0;j<ny;j++)for(int i=0;i<nx;i++){
            int k=at(i,j);phi[k]=std::copysign(std::min(10.f,depth[k]),phi[k]);
        }
        // Restore the cell-volume estimate with a single normal offset.
        // The scalar constraint does not imply local conservation.
        double goal=volume0*D*D*D/6.283185307179586, delta=0;
        for(int m=0;m<3;m++){
            double a=0,area=0;
            for(int j=0;j<ny;j++)for(int i=0;i<nx;i++) {
                double b=phi[at(i,j)]+delta;
                if(b<-.5)a+=(i+.5);
                else if(b<.5){a+=(i+.5)*(.5-b);area+=i+.5;}
            }
            if(!m) rawError+=(a-goal)/goal;
            if(area==0 || std::abs(a-goal)<1e-9)break;
            delta+=(a-goal)/area;
        }
        volumeShift+=delta;
        for(int j=0;j<ny;j++)for(int i=0;i<nx;i++) {
            int k=at(i,j);phi[k]+=delta;wet[k]=phi[k]<0;
        }
        edge(phi);
    }
    void extend(Field& f,int X,int Y) {
        int a=X+Y*stride;
        std::fill(tmp.begin(),tmp.end(),0.f);
        for(int j=Y;j<ny;j++)for(int i=X;i<nx;i++){
            int k=at(i,j);tmp[k]=wet[k]||wet[k-a]?1.f:0.f;
            if(tmp[k]==0)f[k]=0;
        }
        for(int l=1;l<=4;l++) {
            for(int j=Y;j<ny;j++)for(int i=X;i<nx;i++){
                int k=at(i,j);
                if(tmp[k]>0||phi[k]>l+2)continue;
                float n=0,w=0;
                for(int t:{-1,1,-stride,stride})if(tmp[k+t]>0&&tmp[k+t]<=l){n+=f[k+t];w++;}
                if(w){f[k]=n/w;tmp[k]=l+1;}
            }
        }
        edge(f,X,Y);
    }
    void curvature(float dt){
        for(int j=0;j<ny;j++)for(int i=0;i<nx;i++){
            int k=at(i,j); tmp[k]=.5f*phi[k]+.125f*(phi[k-1]+phi[k+1]+phi[k-stride]+phi[k+stride]);
        }
        edge(tmp);
        for(int j=0;j<ny;j++)for(int i=0;i<nx;i++){
            int k=at(i,j);cap[k]=0;
            if(std::abs(phi[k])>2)continue;
            float a=.5f*(tmp[k+1]-tmp[k-1]),b=.5f*(tmp[k+stride]-tmp[k-stride]);
            float ax=tmp[k+1]+tmp[k-1]-2*tmp[k],by=tmp[k+stride]+tmp[k-stride]-2*tmp[k];
            float cross=.25f*(tmp[k+stride+1]+tmp[k-stride-1]-tmp[k+stride-1]-tmp[k-stride+1]);
            float n=1/std::sqrt(std::max(.12f,a*a+b*b));
            float K=(a*a*by+b*b*ax-2*a*b*cross)*n*n*n+a*n/(i+.5f);
            cap[k]=dt*(D/we)*std::clamp(K,-.95f,.95f);
        }
    }
    // Dirichlet jump at the reconstructed liquid interface. Row scaling by
    // the cylindrical cell radius makes the pressure operator symmetric.
    std::vector<int> active;
    double dot(const std::vector<double>& a,const std::vector<double>& b)const{
        double sum=0;
        for(int k:active)sum+=a[k]*b[k];
        return sum;
    }
    void mult(const std::vector<double>& a,std::vector<double>& b){
        for(int k:active){
            auto& h=rows[k];
            b[k]=h.d*a[k]-h.x*a[k-1]-h.y*a[k-stride]-rows[k+1].x*a[k+1]-rows[k+stride].y*a[k+stride];
        }
    }
    void precondition(){
        for(int k:active){
            auto& h=rows[k];
            z[k]=(r[k]+h.x*z[k-1]+h.y*z[k-stride])*h.ic;
        }
        for(auto i=active.rbegin();i!=active.rend();i++){
            int k=*i;z[k]+=rows[k].ic*(rows[k+1].x*z[k+1]+rows[k+stride].y*z[k+stride]);
        }
    }
    void solve(){
        std::fill(z.begin(),z.end(),0);
        std::fill(p.begin(),p.end(),0);
        for(int k:active){auto& a=rows[k];a.ic=1/(a.d-a.x*a.x*rows[k-1].ic-a.y*a.y*rows[k-stride].ic);p[k]=pr[k];}
        mult(p,q);
        double bnorm=0;
        for(int k:active){r[k]=rows[k].rhs-q[k];bnorm+=rows[k].rhs*rows[k].rhs;}
        precondition();g=z;double rz=dot(r,z);
        int nit=0;
        while(dot(r,r)>1e-11*bnorm+1e-24&&nit<100){
            mult(g,q);double al=rz/dot(g,q);
            for(int k:active){p[k]+=al*g[k];r[k]-=al*q[k];}
            precondition();double next=dot(r,z),be=next/rz;
            for(int k:active)g[k]=z[k]+be*g[k];
            rz=next;nit++;
        }
        mult(p,q);double err=0;
        for(int k:active){double d=rows[k].rhs-q[k];err+=d*d;pr[k]=p[k];}
        res=std::max(res,std::sqrt(err/std::max(1e-30,bnorm)));it+=nit;
    }
    void project(float dt) {
        curvature(dt);active.clear();
        for(int j=0;j<ny;j++)for(int i=0;i<nx;i++){
            int k=at(i,j);auto& a=rows[k];a={};
            if(!wet[k]){pr[k]=0;continue;}
            active.push_back(k);
            float rr=i+.5f;
            a.rhs=i*double(u[k])-(i+1)*double(u[k+1])+double(rr)*(v[k]-v[k+stride]);
            auto add=[&](int l,float w){
                if(wet[l]){a.d+=w;return;}
                float t=std::clamp(phi[k]/(phi[k]-phi[l]),.1f,1.f);
                a.d+=w/t;a.rhs+=w/t*(mix(cap[k],cap[l],t)+cushion.onDrySide(l,stride));
            };
            if(i>0){add(k-1,i);if(wet[k-1])a.x=i;}
            if(j>0){add(k-stride,rr);if(wet[k-stride])a.y=rr;}
            if(i<nx-1)add(k+1,i+1);
            if(j<ny-1)add(k+stride,rr);
        }
        solve();
        auto jump=[&](int k,int l){
            if(wet[k]&&wet[l])return pr[k]-pr[l];
            if(!wet[k]&&!wet[l])return 0.f;
            float s=1;
            if(!wet[k]){std::swap(k,l);s=-1;}
            float t=std::clamp(phi[k]/(phi[k]-phi[l]),.1f,1.f);
            return s*(pr[k]-(mix(cap[k],cap[l],t)+cushion.onDrySide(l,stride)))/t;
        };
        umax=.2;
        for(int j=0;j<ny;j++)for(int i=0;i<nx;i++){
            int k=at(i,j);
            if(i)u[k]+=jump(k-1,k);
            if(j)v[k]+=jump(k-stride,k);
            if(wet[k]||wet[k-1])umax=std::max(umax,double(std::abs(u[k])));
            if(wet[k]||wet[k-stride])umax=std::max(umax,double(std::abs(v[k])));
        }
        for(int k:active){
            int i=k%stride-4;
            double div=((i+1.)*u[k+1]-i*u[k])/(i+.5)+v[k+stride]-v[k];
            maxdiv=std::max(maxdiv,std::abs(div));
        }
        extend(u,1,0);extend(v,0,1);
    }
    void advance(double interval=.011){
        cushion.ahead();
        double remain=interval*D;res=maxdiv=0;substeps=it=0;
        while(remain>1e-6){
            float dt=cushion.limit(time,D,std::min(remain,.86/std::max(.1,umax)));
            if(dt<=1e-6||++substeps>30)throw std::runtime_error("CFL failure");
            advect(phi,buf,0,0,dt);advect(u,px,1,0,dt);advect(v,py,0,1,dt);
            phi.swap(buf);u.swap(px);v.swap(py);
            distance();
            for(int j=1;j<ny;j++)for(int i=0;i<nx;i++) v[at(i,j)]-=dt*gravity*diameter/(speed*speed*D);
            cushion.update(*this,dt);
            project(dt);
            remain-=dt;time+=dt/D;
            if(!std::isfinite(res+umax+volume()))throw std::runtime_error("Nonfinite");
        }
    }
};
