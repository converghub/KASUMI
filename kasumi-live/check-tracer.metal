#include "fluid.metal"

// Linear normal velocities next to the implicit and explicit wall faces.
kernel void populateFaces(Dest v [[texture(0)]],uint3 p [[thread_position_in_grid]]){
    uint3 n=uint3(v.get_width(),v.get_height(),v.get_depth());
    half3 b=select(half3(1,.5h,-.25h),half3(0),p+1u==n);
    v.write(half4(b,0),p);
}
kernel void readTracerVelocity(State v [[texture(0)]],device float4* out [[buffer(0)]],
                               uint3 p [[thread_position_in_grid]]){
    uint3 n=uint3(20,20,20);
    out[(p.z*n.y+p.y)*n.x+p.x]=float4(tracerVelocity(v,p,n),0);
}
