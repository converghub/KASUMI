#pragma once
#include "Crown.hpp"
#include <simd/simd.h>
#include <numbers>
#include <tuple>
#include <vector>
namespace ks {
using V=simd_float2;
using F=simd_float4;
struct Params {
    F film; // t U/D, rim radial position, rim height, mean far water height
    F view; // azimuth, tilt, scale, aspect
    F optics; // vertical FOV, target, azimuth detail, focal distance
    simd_uint4 sizes; // number of curve points, sectors, free drops, max bounces
    F motion;
};
struct Profile {
    struct Node{V x;int l=-1,r=-1;bool done=false;};
    std::vector<Node> nodes;
    std::vector<int> lookup;
    std::vector<V> curve,buf;
    std::vector<F> rings,drops;
    std::vector<F> jets;
    float r=0,h=0,level=0,t=-1;
    int fingers=19;
    static constexpr float pi=std::numbers::pi_v<float>;
    static float sat(float x){return std::clamp(x,0.f,1.f);}
    static float smooth(float a,float b,float x){float s=sat((x-a)/(b-a));return s*s*(3-2*s);}
    static float hash(int i){
        unsigned a=uint32_t(i)*747796405u+2891336453u;
        unsigned b=((a>>((a>>28u)+4u))^a)*277803737u;
        return float((b>>22u)^b)/4294967296.f;
    }
    void emit(bool closed){
        int n=int(curve.size());if(n<3)return;
        buf.resize(n);
        int base=(int)rings.size();
        for(int pass=0;pass<5;pass++){
            for(int i=0;i<n;i++){
                if(!closed&&(i==0||i==n-1)){
                    V x=curve[i],a=curve[i==0?1:n-2];
                    if(x.x<.0001f)x.y=Crown::mix(x.y,a.y,.34f);
                    buf[i]=x;continue;
                }
                V a=curve[(i+n-1)%n],b=curve[i],c=curve[(i+1)%n];
                auto len=[](V v){return std::max(.000001f,simd_length(v));};
                V m=a+(c-a)*(len(a-b)/(len(a-b)+len(c-b)));
                buf[i]=b+(m-b)*(pass%2?-.24f:.53f);
            }
            curve.swap(buf);
        }
        for(int i=0;i<n;i++)rings.push_back(F{curve[i].x,curve[i].y,float(base+(i?i-1:closed?n-1:0)),float(base+(i+1<n?i+1:closed?0:i))});
    }
    void extract(const Crown& c){
        nodes.clear();rings.clear();lookup.assign(c.count*2,-1);
        float top=0;level=0;
        auto add=[&](int k,int dir,int i,int j)->int{
            int& jx=lookup[2*k+dir];
            if(jx<0){
                int d=dir?c.stride:1;
                float f=c.phi[k]/(c.phi[k]-c.phi[k+d]);
                V point{(i+.5f+(dir?0:f))/c.D,(j+.5f+(dir?f:0))/c.D-float(c.film)};
                jx=(int)nodes.size();
                nodes.push_back(Node{point});
                if(point.x>.51)top=std::max(top,point.y);
                if(point.x>3.98)level=point.y;
            }
            return jx;
        };
        auto line=[&](int m,int n){
            auto con=[&](int a,int b){
                if(nodes[a].l<0)nodes[a].l=b;else nodes[a].r=b;
            };
            con(m,n);con(n,m);
        };
        for(int j=0;j<c.ny-1;j++)for(int i=0;i<c.nx-1;i++){
            const int k=c.at(i,j),s=c.stride;
            bool a=c.wet[k],b=c.wet[k+1],e=c.wet[k+1+s],d=c.wet[k+s];
            if(a==b&&a==e&&a==d)continue;
            int m=0,id[4];
            if(a!=b)id[m++]=add(k,0,i,j);
            if(b!=e)id[m++]=add(k+1,1,i+1,j);
            if(d!=e)id[m++]=add(k+s,0,i,j+1);
            if(a!=d)id[m++]=add(k,1,i,j);
            if(m==2)line(id[0],id[1]);
            if(m==4){
                if((c.phi[k]+c.phi[k+1]+c.phi[k+s]+c.phi[k+s+1]<0)==a)std::swap(id[0],id[2]);
                line(id[0],id[1]);line(id[2],id[3]);
            }
        }
        for(int pass=0;pass<2;pass++)for(int i=0;i<(int)nodes.size();i++){
            if(nodes[i].done||(!pass&&nodes[i].r>=0))continue;
            curve.clear();
            int k=i,prev=-1;
            while(k>=0&&!nodes[k].done){
                auto& nd=nodes[k];nd.done=true;
                V pt=nd.x;
                if(pt.x<.51f/c.D)pt.x=0;
                if(curve.empty()||simd_length(pt-curve.back())>.0018f)curve.push_back(pt);
                int next=nd.l==prev?nd.r:nd.l;
                prev=k;k=next;
            }
            emit(k==i);
        }
        float rr=0,n=0;
        for(auto a:rings)if(a.x>.51f&&a.y>top-.03f){float s=std::max(a.y-top+.03f,.0001f);rr+=a.x*s;n+=s;}
        t=c.time;h=top;
        float wt=smooth(.12f,.37f,t);
        r=wt*(n?rr/n:0)+(1-wt)*std::sqrt(std::max(0.f,t));
        if(t<.4f)jets.clear();
        if(t>.45f)jets.push_back(F{t,r,h,0});
        droplets();
    }
    void droplets(){
        drops.clear();
        if(t<.8f||jets.empty())return;
        for(int i=0;i<fingers;i++){
            float a=2*pi*(i+.07f)/fingers;
            for(int q=0;q<4;q++){
                int k=i*9+q*107;
                float release=1.1f+1.09f*hash(i*41+2)+.19f*q;
                float age=t-release;if(age<0||hash(k+3)<.18f)continue;
                auto b=std::lower_bound(jets.begin(),jets.end(),release,[](F j,float x){return j.x<x;});
                if(b==jets.end())continue;
                float ra=a+.066f*std::sin(a*3+.2f)+.013f*std::sin(7*a+1.2f);
                float A=ra+age*(hash(k+2)-.5f)*.23f;
                float radius=b->y+.054f+age*(.35f+.42f*hash(k+12));
                float y=b->z+.078f+age*(.49f+.39f*hash(k+8))-.0011f*age*age;
                float size=(q==0?.041f:q==1?.013f:.007f)*(.63f+.76f*hash(k+7))*smooth(0,.19f,age);
                if(size>.0002f)drops.push_back(F{radius*std::cos(A),y,radius*std::sin(A),size});
            }
        }
    }
};
}
