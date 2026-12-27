#pragma once

#include <simd/simd.h>
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <memory>
#include <stdexcept>
#include <string>
#include <vector>

// World coordinates agree with the chamber. Sizes are full local widths.
// The pose is fixed during one fluid step. Intersections are unions.
namespace solid {
using V = simd_float3;
constexpr int capacity=24, finishes=5, meshSide=96;
constexpr size_t meshVoxels=size_t(meshSide)*meshSide*meshSide;
constexpr float radians=0.017453292519943295f;
constexpr V minimum={-.75f,0,-.375f}, maximum={.75f,1,.375f};
constexpr float narrow=.035f, wide=1.7f;

constexpr unsigned rowLimit=64;
using Tiling=std::array<unsigned,3>;

enum class Kind : int { Ball, Block, Cylinder, Ring, Tube, Mesh };
struct Field {
    // Sample centres (i+1/2)/meshSide - 1/2. Signed distance in local
    // coordinates times 32767, x fastest. Negative means solid.
    std::vector<int16_t> samples;
    bool shell=false;
};
struct Body {
    Kind kind=Kind::Ball;
    V center={0,.40f,0}, size={.28f,.28f,.28f}, degrees={0,0,0};
    int material=0;
    bool visible=true;
    std::shared_ptr<const Field> mesh;
    std::string label;
    // For a repeated body, size is the entire array envelope. Each
    // instance has 70% of its cell's width in the repeated directions.
    Tiling grid={1,1,1};
    unsigned count()const{return grid[0]*grid[1]*grid[2];}
    V pitch()const{return size/V{float(grid[0]),float(grid[1]),float(grid[2])};}
    V partSize()const{return pitch()*V{grid[0]>1?.7f:1.f,grid[1]>1?.7f:1.f,grid[2]>1?.7f:1.f};}
};
using Layout=std::vector<Body>;
inline bool active(const Layout& bodies) {
    return std::any_of(bodies.begin(),bodies.end(),[](const Body& b){ return b.visible; });
}
inline void validate(const Layout& bodies) {
    if(bodies.size()>capacity)throw std::invalid_argument("Too many objects");
    for(auto& b:bodies) {
        if(int(b.kind)<0 || b.kind>Kind::Mesh || b.material<0 || b.material>=finishes ||
            (b.kind==Kind::Mesh)!=bool(b.mesh) ||
            (b.mesh && b.mesh->samples.size()!=meshVoxels))
            throw std::invalid_argument("Invalid object");
        for(int j=0;j<3;++j) {
            if(b.grid[j]==0 || b.grid[j]>rowLimit)throw std::invalid_argument("Invalid array count");
            if(!(b.center[j]>=minimum[j] && b.center[j]<=maximum[j] &&
                 b.size[j]>=narrow && b.size[j]<=wide && std::abs(b.degrees[j])<=180))
                throw std::invalid_argument("Invalid object pose");
        }
    }
}
inline Body initial(Kind shape,int index=0) {
    Body b;
    b.kind=shape;
    b.material=index%finishes;
    switch(shape){
        case Kind::Ball: break;
        case Kind::Block: b.size={.48f,.075f,.34f}; b.degrees.z=18; break;
        case Kind::Cylinder: b.size={.22f,.44f,.22f}; b.degrees.z=90; break;
        case Kind::Ring: b.size={.50f,.50f,.50f}; b.degrees.x=28; break;
        case Kind::Tube: b.size={.38f,.31f,.38f}; b.degrees.z=-18; break;
        case Kind::Mesh: b.size={.44f,.44f,.44f};break;
    }
    return b;
}

inline simd_float3x3 axes(V degrees){
    auto x=simd_quaternion(degrees.x*radians,V{1,0,0});
    auto y=simd_quaternion(degrees.y*radians,V{0,1,0});
    auto z=simd_quaternion(degrees.z*radians,V{0,0,1});
    return simd_matrix3x3(simd_mul(z,simd_mul(y,x)));
}

// One float4 per Metal constant-buffer register.
struct Instance { simd_float4 centerKind, extentId, x, y, z, spacing, repeats; };
static_assert(sizeof(Instance)==112);
inline Instance place(const Body& b,int slot){
    auto m=axes(b.degrees);
    return {simd_make_float4(b.center,float(int(b.kind))),
            simd_make_float4(b.partSize(),float((slot+1)*8+b.material)),
            simd_make_float4(m.columns[0],0),simd_make_float4(m.columns[1],0),simd_make_float4(m.columns[2],0),
            simd_make_float4(b.pitch(),0),simd_float4{float(b.grid[0]),float(b.grid[1]),float(b.grid[2]),float(b.count())}};
}

struct Ray { V origin,direction; };
struct View {
    V eye,right,up,back;
    float height;
    // Normalized window coordinates from bottom left.
    Ray ray(float x,float y,float aspect)const{
        return {eye,simd_normalize(-3.2f*back+height*((x-.5f)*aspect*right+(y-.5f)*up))};
    }
    simd_float2 project(V p,float aspect)const{
        auto v=p-eye;
        float k=3.2f/(-simd_dot(v,back)*height);
        return {.5f+simd_dot(v,right)*k/aspect,.5f+simd_dot(v,up)*k};
    }
};

inline View camera(float yaw,float elevation,float zoom,float focusX,float focusY,float aspect){
    float ce=std::cos(elevation);
    V back={std::sin(yaw)*ce,std::sin(elevation),std::cos(yaw)*ce};
    V right={std::cos(yaw),0,-std::sin(yaw)};
    return {V{focusX,focusY,0}+3.2f*back,right,simd_cross(back,right),back,
            1.576f/zoom*std::max(1.f,1.57f/aspect)};
}
inline V slide(const View& view,V start,float x,float y,float aspect) {
    float depth=simd_dot(view.eye-start,view.back)/3.2f;
    return start+view.height*depth*(x*aspect*view.right+y*view.up);
}
inline V clampPoint(V point){
    return simd_clamp(point,minimum,maximum);
}
} // namespace solid
