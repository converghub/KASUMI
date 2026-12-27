#include "fluid.metal"

// Baseline for occupancy only. The centres are precomputed. Each cell takes
// the smallest squared distance to a listed sphere centre, no early exit.
kernel void enumeratedBalls(Dest dst [[texture(0)]],
                            device const float4* spheres [[buffer(1)]],
                            constant uint& count [[buffer(2)]],
                            uint3 p [[thread_position_in_grid]]){
    float3 x=toWorld(p,1.f/dst.get_height());
    float best=INFINITY;
    for(uint j=0;j<count;++j){
        float4 b=spheres[j];
        float3 d=x-b.xyz;
        best=min(best,dot(d,d)-b.w*b.w);
    }
    dst.write(half4(best<=0?-1.h:1.h,0,0,0),p);
}
