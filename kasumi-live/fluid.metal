#include <metal_stdlib>
using namespace metal;

// Uniform voxels of side h=1/height. Coordinates increase up y and towards the viewer in z.
// Velocity channels are outward normal velocities on the positive MAC faces.
struct FlowParams { float time,dt,x,z,heat,puff; };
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
    adv.write(half4(half3(pred),0.h),p);
    // Centred first differences of MAC velocities. Curl is multiplied by h.
    const float3 dx=.5f*(center(v,min(p+ex,d-1u))-center(v,max(p,ex)-ex));
    const float3 dy=.5f*(center(v,min(p+ey,d-1u))-center(v,max(p,ey)-ey));
    const float3 dz=.5f*(center(v,min(p+ez,d-1u))-center(v,max(p,ez)-ez));
    const float3 w=float3(dy.z-dz.y,dz.x-dx.z,dx.y-dy.x);
    curl.write(half4(float4(w,length(w))),p);
}

inline float3 confineForce(State curl,uint3 p,uint3 d) {
    const float4 w=float4(curl.read(p));
    const float3 grad=float3(curl.read(min(p+ex,d-1u)).w-curl.read(max(p,ex)-ex).w,
                             curl.read(min(p+ey,d-1u)).w-curl.read(max(p,ey)-ey).w,
                             curl.read(min(p+ez,d-1u)).w-curl.read(max(p,ez)-ez).w);
    const float3 axis=grad*rsqrt(dot(grad,grad)+.000003f);
    return cross(axis,w.xyz)/(1.f+5.f*w.w);
}

kernel void flowConfine(State pred [[texture(0)]],State curl [[texture(1)]],Dest vel [[texture(2)]],
                        constant FlowParams& a [[buffer(0)]],uint3 p [[thread_position_in_grid]]) {
    const uint3 d=dims(pred);
    const float4 w=float4(curl.read(p));
    const float3 f=confineForce(curl,p,d);
    const float3 n=float3(confineForce(curl,min(p+ex,d-1u),d).x,
                          confineForce(curl,min(p+ey,d-1u),d).y,
                          confineForce(curl,min(p+ez,d-1u),d).z);
    float3 v=at(pred,p)+a.dt*13.5f*.5f*(f+n);
    v=clamp(v,float3(-1.55f),float3(1.55f));
    v=select(v,0.f,p+1u==d);
    vel.write(half4(float4(v,saturate(7.f*w.w))),p);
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

kernel void flowCoarseBiCGSTAB(Scalar src [[texture(0)]],Target dst [[texture(1)]],
                              uint tid [[thread_index_in_threadgroup]],
                              uint lane [[thread_index_in_simdgroup]],
                              uint group [[simdgroup_index_in_threadgroup]]){
    threadgroup float partial[16], p[1944], r[1944];
    const uint3 d=dims(src);
    const uint N=d.x*d.y*d.z;
    float4 b=0.f,x=0.f,v=0.f,t=0.f;
    uint3 cell[4];
    for(uint j=0,i=tid;i<N;++j,i+=512){
        cell[j]=uint3(i%d.x,(i/d.x)%d.y,i/(d.x*d.y));
        b[j]=src.read(cell[j]).y;
    }
    const float mean=flowSum(dot(b,float4(1)),partial,lane,group)/float(N);
    for(uint j=0,i=tid;i<N;++j,i+=512){
        b[j]-=mean;
        p[i]=r[i]=b[j];
    }
    float rho=flowSum(dot(b,b),partial,lane,group);
    const float goal=max(rho*1.e-6f,1.e-20f);
    const float original=rho;
    // Track the best iterate to bound the effect of breakdown near a null mode.
    float4 best=0.f;
    float best2=rho;
    // The 18x12x9 grid has 1.5 times the linear extent of 12x8x6.
    // Allow extra iterations there, especially for a cooling, unforced tank.
    const uint limit=d.y==12u ? 42u : 28u;
    for(uint k=0;k<limit && best2>goal;++k){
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
        if(best2<=goal)break;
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
        if(best2<=goal||rr>1.e5f*original)break;
        next=flowSum(next,partial,lane,group);
        if(abs(next)<=1.e-12f*original)break;
        float beta=next*alpha/(rho*omega);
        rho=next;
        for(uint j=0,i=tid;i<N;++j,i+=512)p[i]=r[i]+beta*(p[i]-omega*v[j]);
    }
    for(uint j=0,i=tid;i<N;++j,i+=512)dst.write(float4(best[j],b[j],0.f,0.f),cell[j]);
}
