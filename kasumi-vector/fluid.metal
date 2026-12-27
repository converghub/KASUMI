#include <metal_stdlib>
using namespace metal;

// Uniform voxels of side h=1/height. Coordinates increase up y and towards the viewer in z.
// Velocity channels are outward normal velocities on the positive MAC faces.
struct FlowParams { float time,dt,x,z,heat,puff,detail; };
using State = texture3d<half,access::sample>;
using Dest = texture3d<half,access::write>;
using Scalar = texture3d<float,access::sample>;
using Target = texture3d<float,access::write>;
constexpr sampler tri(coord::normalized,address::clamp_to_edge,filter::linear);
constant uint3 ex=uint3(1,0,0),ey=uint3(0,1,0),ez=uint3(0,0,1);
template<typename T>
inline uint3 dims(texture3d<T,access::sample> t){
    return uint3(t.get_width(),t.get_height(),t.get_depth());
}
inline float3 at(State v,uint3 p) {
    return float3(v.read(p).xyz);
}
inline float3 center(State v,uint3 p){
    float3 u=at(v,p);
    float3 lo=float3(v.read(max(p,ex)-ex).x,v.read(max(p,ey)-ey).y,v.read(max(p,ez)-ez).z);
    return .5f*(u+select(lo,0.f,p==0u));
}
inline float3 toWorld(uint3 p,float h) {
    return (float3(p)+.5f)*h-float3(.75f,0.f,.375f);
}

kernel void flowClear(Dest vel [[texture(0)]], Dest smoke [[texture(1)]],
                      uint3 p [[thread_position_in_grid]]){
    vel.write(half4(0),p);
    smoke.write(half4(0),p);
}

inline float3 flowAt(State v,float3 p,float3 inv){
    return float3(v.sample(tri,p-float3(.5f*inv.x,0,0)).x,
                  v.sample(tri,p-float3(0,.5f*inv.y,0)).y,
                  v.sample(tri,p-float3(0,0,.5f*inv.z)).z);
}

// Four normalized Lanczos-2 weights per axis. Cancel the common sin(pi*t)
// factor, then pair the two positive centre taps in hardware. Each face uses
// its own midpoint. The 27 trilinear fetches represent a 4x4x4 stencil.
// This bounded blend is an experiment, not the paper's full solver.
struct Phase { float3 delta,weight; };
inline Phase phase(float f){
    float t=clamp(f,1.e-6f,1.f-1.e-6f);
    float s=sinpi(.5f*t), c=cospi(.5f*t);
    float4 h=float4(1+t,t,1-t,2-t);
    float4 a=float4(-c,s,c,-s)/(h*h);
    float middle=a.y+a.z;
    float3 w=float3(a.x,middle,a.w)/(middle+a.x+a.w);
    return Phase{float3(-1.f,a.z/middle,2.f)-f,w};
}
template<int C>
inline float filtered(State v,float3 pos,float3 inv,float fraction){
    float3 f=fract(pos/inv-.5f);
    Phase x=phase(f.x),y=phase(f.y),z=phase(f.z);
    // Sparse tensor product (one Smolyak surplus). Keep the three
    // single-axis terms of (T+D)x(T+D)x(T+D), D = L2 - linear.
    // The sign bit selects the stencil. abs(fraction) is the blend.
    if(fraction<0.f){
        float base=float(v.sample(tri,pos)[C]),sum=-2.f*base;
        float low=base,high=base;
        for(int i=0;i<3;++i){
            float3 taps=float3(v.sample(tri,pos+float3(inv.x*x.delta[i],0,0))[C],
                               v.sample(tri,pos+float3(0,inv.y*y.delta[i],0))[C],
                               v.sample(tri,pos+float3(0,0,inv.z*z.delta[i]))[C]);
            low=min(low,min(taps.x,min(taps.y,taps.z)));
            high=max(high,max(taps.x,max(taps.y,taps.z)));
            sum+=dot(taps,float3(x.weight[i],y.weight[i],z.weight[i]));
        }
        return mix(base,clamp(sum,low,high),-fraction);
    }
    float value=0.f;
    float lo=INFINITY,hi=-INFINITY;
    for(uint k=0;k<3;++k)for(uint j=0;j<3;++j)for(uint i=0;i<3;++i){
        float3 coord=pos+float3(x.delta[i],y.delta[j],z.delta[k])*inv;
        float a=float(v.sample(tri,coord)[C]);
        value+=a*(x.weight[i]*y.weight[j]*z.weight[k]);
        lo=min(lo,a);hi=max(hi,a);
    }
    return mix(float(v.sample(tri,pos)[C]),clamp(value,lo,hi),fraction);
}

inline float3 flowSource(float3 pred,State dye,uint3 p,uint3 d,float h,constant FlowParams& a){
    const float2 heat=.5f*(float2(dye.read(p).xy)+float2(dye.read(min(p+ey,d-1u)).xy));
    pred.y+=a.dt*(2.35f*heat.y-.15f*heat.x);
    // Smoothly varying momentum and swirl at the nozzle. No volumetric
    // velocity noise is used: the structures above it evolve by transport.
    const float3 world=toWorld(p,h);
    const float2 r=world.xz-float2(a.x,a.z);
    if(world.y<.105f && dot(r,r)<.026f){
        const float t=a.time;
        const float2 q=r/.042f;
        const float2 sway=float2(sin(t*4.1f)+.45f*cos(t*13.3f),cos(t*5.7f)+.4f*sin(t*10.8f));
        const float2 f=q-.14f*sway;
        const float y=(world.y+.5f*h-.033f)/.028f;
        const float jet=exp(-1.04f*dot(f,f)-y*y);
        const float flow=a.heat*(.87f+.19f*sin(t*5.6f)+.13f*cos(t*10.9f))+1.28f*a.puff;
        const float2 torque=float2(-q.y,q.x)*(.28f+.1f*cos(5.7f*t))+.14f*sway;
        pred+=a.dt*7.8f*jet*flow*float3(torque.x,1.f,torque.y);
    }
    return pred;
}
inline void writeCurl(State v, Dest curl,uint3 p,uint3 d){
    // Centred first differences of MAC velocities. Curl is multiplied by h.
    const float3 dx=.5f*(center(v,min(p+ex,d-1u))-center(v,max(p,ex)-ex));
    const float3 dy=.5f*(center(v,min(p+ey,d-1u))-center(v,max(p,ey)-ey));
    const float3 dz=.5f*(center(v,min(p+ez,d-1u))-center(v,max(p,ez)-ez));
    const float3 w=float3(dy.z-dz.y,dz.x-dx.z,dx.y-dy.x);
    curl.write(half4(float4(w,length(w))),p);
}
kernel void flowPredict(State v [[texture(0)]],State dye [[texture(1)]],
                        Dest adv [[texture(2)]],Dest curl [[texture(3)]],
                        constant FlowParams& a [[buffer(0)]],uint3 p [[thread_position_in_grid]]) {
    const uint3 d=dims(v);
    const float h=1.f/float(d.y);
    const float3 inv=1.f/float3(d);
    const float3 uv=(float3(p)+.5f)*inv;
    const float3 u=center(v,p);
    // Use one predictor at the cell centre and one midpoint per MAC face.
    const float3 scale=a.dt*float(d.y)*inv;
    const float3 back=uv-.5f*scale*u;
    const float3 mx=flowAt(v,back+float3(.5f*inv.x,0,0),inv);
    const float3 my=flowAt(v,back+float3(0,.5f*inv.y,0),inv);
    const float3 mz=flowAt(v,back+float3(0,0,.5f*inv.z),inv);
    float3 pred=float3(v.sample(tri,uv-scale*mx).x,
                       v.sample(tri,uv-scale*my).y,
                       v.sample(tri,uv-scale*mz).z)*exp(-.18f*a.dt);
    if(a.detail!=0.f){
        pred=float3(filtered<0>(v,uv-scale*mx,inv,a.detail),
                    filtered<1>(v,uv-scale*my,inv,a.detail),
                    filtered<2>(v,uv-scale*mz,inv,a.detail))*exp(-.18f*a.dt);
    }
    pred=flowSource(pred,dye,p,d,h,a);
    adv.write(half4(half3(pred),0.h),p);
    writeCurl(v,curl,p,d);
}

inline float3 confineForce(State curl,uint3 p,uint3 d) {
    const float4 w=float4(curl.read(p));
    const float3 grad=float3(curl.read(min(p+ex,d-1u)).w-curl.read(max(p,ex)-ex).w,
                             curl.read(min(p+ey,d-1u)).w-curl.read(max(p,ey)-ey).w,
                             curl.read(min(p+ez,d-1u)).w-curl.read(max(p,ez)-ez).w);
    const float3 axis=grad*rsqrt(dot(grad,grad)+.000003f);
    return cross(axis,w.xyz)/(1.f+5.f*w.w);
}

inline half4 velocityWithCurl(State pred,State curl,uint3 p,constant FlowParams& a){
    const uint3 d=dims(pred);
    const float4 w=float4(curl.read(p));
    const float3 f=confineForce(curl,p,d);
    const float3 n=float3(confineForce(curl,min(p+ex,d-1u),d).x,
                          confineForce(curl,min(p+ey,d-1u),d).y,
                          confineForce(curl,min(p+ez,d-1u),d).z);
    float3 v=at(pred,p)+a.dt*13.5f*.5f*(f+n);
    v=clamp(v,float3(-1.55f),float3(1.55f));
    v=select(v,0.f,p+1u==d);
    return half4(float4(v,saturate(7.f*w.w)));
}
kernel void flowConfine(State pred [[texture(0)]],State curl [[texture(1)]],Dest vel [[texture(2)]],
                        constant FlowParams& a [[buffer(0)]],uint3 p [[thread_position_in_grid]]) {
    vel.write(velocityWithCurl(pred,curl,p,a),p);
}

// p solves L p = -div(v) in grid units. The MAC divergence and negative
// gradient are discrete transposes. L = -div grad is the Neumann Laplacian.
kernel void flowRHS(State v [[texture(0)]],Target dst [[texture(1)]],
                    uint3 p [[thread_position_in_grid]]){
    const float3 incoming=float3(v.read(max(p,ex)-ex).x,v.read(max(p,ey)-ey).y,v.read(max(p,ez)-ez).z);
    const float b=dot(select(incoming,0.f,p==0u)-at(v,p),float3(1));
    dst.write(float4(.125f*b,b,0.f,0.f),p);
}

kernel void flowRelax(Scalar src [[texture(0)]],Target dst [[texture(1)]],
                      uint3 p [[thread_position_in_grid]]){
    const float2 u=src.read(p).xy;
    const uint3 end=dims(src)-1u;
    const float sum=src.read(max(p,ex)-ex).x+src.read(min(p+ex,end)).x
                   +src.read(max(p,ey)-ey).x+src.read(min(p+ey,end)).x
                   +src.read(max(p,ez)-ez).x+src.read(min(p+ez,end)).x;
    dst.write(float4(.25f*u.x+.125f*(sum+u.y),u.y,0.f,0.f),p);
}

kernel void flowRestrict(Scalar src [[texture(0)]], Target dst [[texture(1)]],
                         uint3 p [[thread_position_in_grid]]){
    // Trilinear lookup at the coarse centre averages 8 fine cells. At a
    // boundary the clamped sample duplicates the adjacent Neumann value.
    const float3 h=1.f/float3(dims(src));
    const float3 pos=(2.f*float3(p)+1.f)*h;
    const float3 dx=float3(h.x,0,0),dy=float3(0,h.y,0),dz=float3(0,0,h.z);
    const float2 centre=src.sample(tri,pos).xy;
    const float sum=src.sample(tri,pos+dx).x+src.sample(tri,pos-dx).x
                   +src.sample(tri,pos+dy).x+src.sample(tri,pos-dy).x
                   +src.sample(tri,pos+dz).x+src.sample(tri,pos-dz).x;
    const float defect=4.f*(centre.y+sum-6.f*centre.x);
    dst.write(float4(.125f*defect,defect,0.f,0.f),p);
}

kernel void flowProlong(Scalar fine [[texture(0)]], Scalar coarse [[texture(1)]],
                        Target dst [[texture(2)]],uint3 p [[thread_position_in_grid]]){
    const float3 pos=(float3(p)+.5f)/float3(dims(fine));
    float4 f=fine.read(p);
    f.x+=coarse.sample(tri,pos).x;
    dst.write(f,p);
}

kernel void flowProject(State pred [[texture(0)]],Scalar pressure [[texture(1)]],
                        Dest vel [[texture(2)]],uint3 p [[thread_position_in_grid]]){
    const float4 q=float4(pred.read(p));
    const uint3 end=dims(pred)-1u;
    const float3 pn=float3(pressure.read(min(p+ex,end)).x,pressure.read(min(p+ey,end)).x,pressure.read(min(p+ez,end)).x);
    float3 u=q.xyz+(pressure.read(p).x-pn);
    u=select(u,0.f,p+1u==dims(pred));
    vel.write(half4(float4(u,q.w)),p);
}

// A second, finer passive tracer may use the same projected MAC velocity.
// Sample at tracer-cell centres. The coarse active dye still drives buoyancy.
kernel void clearTracer(Dest dst [[texture(0)]],uint3 p [[thread_position_in_grid]]){
    dst.write(half4(0),p);
}
inline float3 tracerVelocity(State vel,uint3 p,uint3 d) {
    if(d.y==vel.get_height())return center(vel,p);
    const float3 pos=(float3(p)+.5f)/float3(d);
    // Normal components on the three low walls are implicit zeros.
    // Outside the first stored face, lerp from the wall to that face.
    float3 n=float3(dims(vel));
    return flowAt(vel,pos,1.f/n)*saturate(pos*n);
}

kernel void flowTransport(State vel [[texture(0)]], State src [[texture(1)]],
                          Dest dst [[texture(2)]],constant FlowParams& a [[buffer(0)]],
                          uint3 p [[thread_position_in_grid]]){
    const uint3 d=dims(src);
    const float3 offset=tracerVelocity(vel,p,d)*(a.dt*float(d.y));
    const float3 back=(float3(p)+.5f-offset)/float3(d);
    dst.write(src.sample(tri,back),p);
}

inline float3 flowEmission(float3 dye,float3 world,constant FlowParams& a){
    const float ceiling=smoothstep(.78f,1.f,world.y);
    dye*=exp(-a.dt*(float3(.32f,.98f,.46f)+ceiling*float3(1.5f,1.75f,1.55f)));
    const float2 r=world.xz-float2(a.x,a.z);
    if(world.y<.115f && dot(r,r)<.028f) {
        const float t=a.time;
        const float2 xy=r/.042f;
        const float2 q=xy-.11f*float2(sin(4.1f*t),cos(5.7f*t));
        const float flare=sin(2.7f*q.x+t*5.3f)*sin(2.3f*q.y-7.1f*t);
        const float radius=dot(q,q);
        const float y=(world.y-.028f)/.028f;
        const float inject=exp(-1.52f*radius-y*y);
        const float rate=a.heat*(.8f+.16f*sin(t*5.6f)+.16f*flare)+1.5f*a.puff;
        const float3 target=float3(.89f+.11f*flare,1.f,.5f+.49f*sin(t*10.f+xy.x*2.f-xy.y));
        dye=mix(dye,target,1.f-exp(-a.dt*68.f*rate*inject));
    }
    return dye;
}
kernel void flowCorrect(State vel [[texture(0)]],State src [[texture(1)]],State transported [[texture(2)]],
                        Dest dst [[texture(3)]],constant FlowParams& a [[buffer(0)]],
                        uint3 p [[thread_position_in_grid]]){
    const uint3 d=dims(src);
    const float h=1.f/float(d.y);
    const float3 origin=float3(p);
    const float3 offset=tracerVelocity(vel,p,d)*(a.dt*float(d.y));
    const float3 world=toWorld(p,h);
    const float3 back=origin-offset;
    const float3 fwd=(origin+.5f+offset)/float3(d);
    // MacCormack with an eight-donor limiter for density, heat and dye.
    float3 dye=at(transported,p)+.5f*(at(src,p)-float3(transported.sample(tri,fwd).xyz));
    const uint3 lo=uint3(clamp(floor(back),0.f,float3(d-1u)));
    const uint3 hi=uint3(clamp(floor(back)+1.f,0.f,float3(d-1u)));
    half3 mn=half3(1),mx=half3(0);
    for(int i=0;i<8;++i){
        const uint3 cell=select(lo,hi,(uint3(i)&uint3(1,2,4))!=0u);
        const half3 q=src.read(cell).xyz;
        mn=min(mn,q); mx=max(mx,q);
    }
    dye=clamp(dye,float3(mn),float3(mx));
    dye=flowEmission(dye,world,a);
    half curl=d.y==vel.get_height()?vel.read(p).w:vel.sample(tri,(origin+.5f)/float3(d)).w;
    dst.write(half4(half3(saturate(dye)),curl),p);
}

// Rectangular adaptation of gpu-pressure/pressure.metal. One threadgroup
// owns the coarse Neumann grid (12x8x6 or 18x12x9). Four lanes of work per
// invocation, with the two stencil inputs resident in threadgroup memory.
inline float flowSum(float x, threadgroup float* partial,uint lane,uint group){
    float s=simd_sum(x);
    threadgroup_barrier(mem_flags::mem_threadgroup);
    if(lane==0)partial[group]=s;
    threadgroup_barrier(mem_flags::mem_threadgroup);
    return simd_sum(lane<16?partial[lane]:0.f);
}
inline float flowLaplace(threadgroup const float* v,uint i,uint3 c,uint3 d){
    const uint row=d.x,plane=d.x*d.y;
    const float a=v[i];
    float s=0.f;
    if(c.x) s+=a-v[i-1];
    if(c.y) s+=a-v[i-row];
    if(c.z) s+=a-v[i-plane];
    if(c.x+1u<d.x)s+=a-v[i+1];
    if(c.y+1u<d.y)s+=a-v[i+row];
    if(c.z+1u<d.z)s+=a-v[i+plane];
    return s;
}

struct PressureControl {uint mode,slot; float tolerance;uint dump;};
struct PressureSample {
    float relative,projected,weightNorm,rhsNorm;
    uint iterations,halfSteps,rejected,passed,repairs;
    float heaterX,heaterZ;
    uint corrections;
    float fineProjected;
};

// The four adjacent vertical columns share their influence at the heater.
// The table is L^+ applied to (unit source on row 0 minus sink on row 4).
inline float plumeWeight(device const float* lut,uint i,constant FlowParams& u){
    float2 xy=clamp((float2(u.x,u.z)+float2(.75f,.375f))*8.f-.5f,
                    float2(0),float2(11,5));
    uint2 a=uint2(xy),b=min(a+1u,uint2(11,5));
    float2 f=fract(xy);
    return mix(mix(lut[(12*a.y+a.x)*576+i],lut[(12*a.y+b.x)*576+i],f.x),
               mix(lut[(12*b.y+a.x)*576+i],lut[(12*b.y+b.x)*576+i],f.x),f.y);
}
// Fine-grid observation p(x,0,z)-p(x,64,z), adjointed through the four
// prolongations and the twelve smoothing steps of the last ascent.
inline float fineWeight(device const float* lut,uint i,constant FlowParams& u){
    float2 xy=clamp((float2(u.x,u.z)+float2(.75f,.375f))*128.f-.5f,
                    float2(0),float2(191,95));
    uint2 a=uint2(xy),b=min(a+1u,uint2(191,95));
    float2 f=fract(xy);
    return mix(mix(lut[(192*a.y+a.x)*576+i],lut[(192*a.y+b.x)*576+i],f.x),
               mix(lut[(192*b.y+a.x)*576+i],lut[(192*b.y+b.x)*576+i],f.x),f.y);
}
// Test the actual Poisson defect, not just the recursive estimate.
// x is private per thread, so materialize it in the shared scratch array.
inline float3 trueDefect(threadgroup float* scratch,threadgroup float* partial,
        thread const uint3* cell,uint3 d,uint N,uint tid,uint lane,uint group,
        float4 b,float4 x,float4 w,float bb,float ww,float4 wf,float ff){
    threadgroup_barrier(mem_flags::mem_threadgroup);
    for(uint j=0,i=tid;i<N;++j,i+=512)scratch[i]=x[j];
    threadgroup_barrier(mem_flags::mem_threadgroup);
    float4 defect=0;
    for(uint j=0,i=tid;i<N;++j,i+=512)
        defect[j]=b[j]-flowLaplace(scratch,i,cell[j],d);
    float rr=flowSum(dot(defect,defect),partial,lane,group);
    float wr=flowSum(dot(w,defect),partial,lane,group);
    if(bb==0.f)return float3(rr==0.f?0.f:INFINITY,0.f,0.f);
    float fr=ff>0.f?flowSum(dot(wf,defect),partial,lane,group)/sqrt(bb*ff):0.f;
    return float3(sqrt(rr/bb),wr/sqrt(bb*ww),fr);
}
inline bool within(float3 residual,constant PressureControl& ctrl){
    if(residual.x>1.e-3f||!all(isfinite(residual)))return false;
    if(ctrl.mode==0u)return true;
    if(ctrl.mode==4u && abs(residual.z)>ctrl.tolerance)return false;
    return (ctrl.mode==1u?residual.x:abs(residual.y))<=ctrl.tolerance;
}

kernel void flowCoarseBiCGSTAB(Scalar src [[texture(0)]],Target dst [[texture(1)]],
                              constant FlowParams& u [[buffer(0)]],
                              device const float* lut [[buffer(1)]],
                              device PressureSample* history [[buffer(2)]],
                              constant PressureControl& ctrl [[buffer(3)]],
                              device float2* output [[buffer(4)]],
                              uint tid [[thread_index_in_threadgroup]],
                              uint lane [[thread_index_in_simdgroup]],
                              uint group [[simdgroup_index_in_threadgroup]]){
    threadgroup float partial[16], p[1944], r[1944], scratch[1944];
    const uint3 d=dims(src);
    const uint N=d.x*d.y*d.z;
    float4 b=0.f,x=0.f,v=0.f,t=0.f;
    uint3 cell[4];
    float4 w=0.f,wf=0.f,zc=0.f,zf=0.f;
    for(uint j=0,i=tid;i<N;++j,i+=512){
        cell[j]=uint3(i%d.x,(i/d.x)%d.y,i/(d.x*d.y));
        b[j]=src.read(cell[j]).y;
        if(N==576)w[j]=plumeWeight(lut,i,u);
        if(ctrl.mode==4u){
            zc[j]=plumeWeight(lut+72*576,i,u);
            wf[j]=fineWeight(lut+144*576,i,u);
            zf[j]=fineWeight(lut+(144+192*96)*576,i,u);
        }
    }
    const float mean=flowSum(dot(b,float4(1)),partial,lane,group)/float(N);
    for(uint j=0,i=tid;i<N;++j,i+=512){
        b[j]-=mean;
        p[i]=r[i]=b[j];
    }
    float rho=flowSum(dot(b,b),partial,lane,group);
    const float goal=max(rho*1.e-6f,1.e-20f);
    float ww=N==576?flowSum(dot(w,w),partial,lane,group):1.f;
    // w solves L w = j. Among all perturbations with j^T delta = w^T r,
    // delta = w (w^T r)/(w^T L w) minimizes Neumann Dirichlet energy.
    uint iterations=0,halfSteps=0,rejected=0,corrections=0;
    float gain=0.f,ff=0.f,cosine=0.f;
    if(ctrl.mode==3u){
        for(uint j=0,i=tid;i<N;++j,i+=512)scratch[i]=w[j];
        threadgroup_barrier(mem_flags::mem_threadgroup);
        float energy=0;
        for(uint j=0,i=tid;i<N;++j,i+=512)
            energy+=w[j]*flowLaplace(scratch,i,cell[j],d);
        gain=sqrt(ww*rho)/flowSum(energy,partial,lane,group);
    }
    if(ctrl.mode==4u){
        // Minimize ||L delta|| given that both observations are exact.
        // Project the residual onto span(w,wf), solve for delta with L^+.
        ff=flowSum(dot(wf,wf),partial,lane,group);
        cosine=flowSum(dot(w,wf),partial,lane,group)/sqrt(ww*ff);
        zc*=sqrt(rho/ww);
        zf=zf*sqrt(rho/ff)-cosine*zc;
        float det=1.f-cosine*cosine;
        // For nearly coincident directions try rank one; still verify both.
        zf*=det>1.e-5f?1.f/det:0.f;
    }
    const float original=rho;
    // Track the best iterate to bound the effect of breakdown near a null mode.
    float4 best=0.f;
    float best2=rho;
    // The 18x12x9 grid has 1.5 times the linear extent of 12x8x6.
    // Allow extra iterations there, especially for a cooling, unforced tank.
    const uint limit=ctrl.mode?48u:(d.y==12u?42u:28u);
    for(uint k=0;k<limit && (ctrl.mode?original>0.f:best2>goal);++k){
        ++iterations;
        threadgroup_barrier(mem_flags::mem_threadgroup);
        for(uint j=0,i=tid;i<N;++j,i+=512)v[j]=flowLaplace(p,i,cell[j],d);
        float den=flowSum(dot(v,b),partial,lane,group);
        if(abs(den)<=1.e-12f*original)break;
        float alpha=rho/den,ss=0.f;
        for(uint j=0,i=tid;i<N;++j,i+=512){
            x[j]+=alpha*p[i];
            float s=r[i]-alpha*v[j];
            r[i]=s;
            ss+=s*s;
        }
        ss=flowSum(ss,partial,lane,group);
        if(ss<best2){best=x;best2=ss;}
        ++halfSteps;
        if(!ctrl.mode && best2<=goal)break;
        if(ctrl.mode && ss<=goal){
            float3 m=trueDefect(scratch,partial,cell,d,N,tid,lane,group,b,x,w,original,ww,wf,ff);
            if(ctrl.mode>=3u){
                // A rejected candidate must not disturb the Krylov recurrence.
                float4 trial=ctrl.mode==4u?x+zc*m.y+zf*(m.z-cosine*m.y):x+w*(m.y*gain);
                float3 mt=trueDefect(scratch,partial,cell,d,N,tid,lane,group,b,trial,w,original,ww,wf,ff);
                if(within(mt,ctrl)){best=trial;++corrections;break;}
            }
            if(within(m,ctrl)){best=x;break;}
            ++rejected;
        }
        float ts=0.f;
        for(uint j=0,i=tid;i<N;++j,i+=512){
            t[j]=flowLaplace(r,i,cell[j],d);
            ts+=t[j]*r[i];
        }
        ts=flowSum(ts,partial,lane,group);
        float tt=flowSum(dot(t,t),partial,lane,group);
        if(tt<=1.e-12f*original || ts<=1.e-12f*original)break;
        float omega=ts/tt,rr=0.f,next=0.f;
        for(uint j=0,i=tid;i<N;++j,i+=512){
            x[j]+=omega*r[i];
            float z=r[i]-omega*t[j];
            r[i]=z;
            next+=z*b[j];
            rr+=z*z;
        }
        rr=flowSum(rr,partial,lane,group);
        if(rr<best2){best=x;best2=rr;}
        ++halfSteps;
        if((!ctrl.mode && best2<=goal)||rr>1.e5f*original)break;
        if(ctrl.mode && rr<=goal){
            float3 m=trueDefect(scratch,partial,cell,d,N,tid,lane,group,b,x,w,original,ww,wf,ff);
            if(ctrl.mode>=3u){
                // A rejected candidate must not disturb the Krylov recurrence.
                float4 trial=ctrl.mode==4u?x+zc*m.y+zf*(m.z-cosine*m.y):x+w*(m.y*gain);
                float3 mt=trueDefect(scratch,partial,cell,d,N,tid,lane,group,b,trial,w,original,ww,wf,ff);
                if(within(mt,ctrl)){best=trial;++corrections;break;}
            }
            if(within(m,ctrl)){best=x;break;}
            ++rejected;
        }
        next=flowSum(next,partial,lane,group);
        if(abs(next)<=1.e-12f*original)break;
        float beta=next*alpha/(rho*omega);
        rho=next;
        for(uint j=0,i=tid;i<N;++j,i+=512)p[i]=r[i]+beta*(p[i]-omega*v[j]);
    }
    float3 m=trueDefect(scratch,partial,cell,d,N,tid,lane,group,b,best,w,original,ww,wf,ff);
    // BiCGSTAB can lose its shadow direction before a true residual passes.
    // On the mean-free Neumann subspace L is SPD. Restart with CG on the
    // true defect of the best iterate. Never waive either error bound.
    uint repairs=0;
    if(ctrl.mode && !within(m,ctrl)){
        float4 restart=0.f;
        for(uint j=0,i=tid;i<N;++j,i+=512)
            restart[j]=b[j]-flowLaplace(scratch,i,cell[j],d);
        float dc=flowSum(dot(restart,float4(1)),partial,lane,group)/float(N);
        for(uint j=0,i=tid;i<N;++j,i+=512){
            restart[j]-=dc;p[i]=r[i]=restart[j];
        }
        float rr=flowSum(dot(restart,restart),partial,lane,group);
        for(uint k=0;k<64u;++k){
            threadgroup_barrier(mem_flags::mem_threadgroup);
            float dotAp=0;
            for(uint j=0,i=tid;i<N;++j,i+=512){
                v[j]=flowLaplace(p,i,cell[j],d);dotAp+=p[i]*v[j];
            }
            dotAp=flowSum(dotAp,partial,lane,group);
            if(!(dotAp>0 && rr>0))break;
            float step=rr/dotAp,next=0.f;
            for(uint j=0,i=tid;i<N;++j,i+=512){
                best[j]+=step*p[i];r[i]-=step*v[j];next+=r[i]*r[i];
            }
            ++repairs;
            m=trueDefect(scratch,partial,cell,d,N,tid,lane,group,b,best,w,original,ww,wf,ff);
            if(within(m,ctrl))break;
            next=flowSum(next,partial,lane,group);
            for(uint i=tid;i<N;i+=512)p[i]=r[i]+(next/rr)*p[i];
            rr=next;
        }
    }
    if(tid==0)history[ctrl.slot]=PressureSample{m.x,m.y,sqrt(ww),sqrt(original),
        iterations,halfSteps,rejected,uint(within(m,ctrl)),repairs,u.x,u.z,corrections,m.z};
    if(ctrl.dump && N==576)
        for(uint j=0,i=tid;i<N;++j,i+=512)output[ctrl.slot*576+i]=float2(best[j],b[j]);
    for(uint j=0,i=tid;i<N;++j,i+=512)dst.write(float4(best[j],b[j],0.f,0.f),cell[j]);
}
#include "solid.metalh"
