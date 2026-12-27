#pragma once
#ifdef __METAL_VERSION__
#include <metal_stdlib>
using namespace metal;
#else
#include <simd/simd.h>
#include <cstdint>
using float4=simd_float4;
using float3=simd_float3;
using uint4=simd_uint4;
#endif

// SI units. +y is up. Fluid cells are x-fastest, then y, then z.
// Each body is an axisymmetric, homogeneous ellipsoid of revolution.
struct Grain {
    float4 x;    // centre of mass, equatorial semiaxis a
    float4 u;    // velocity, material density
    float4 n;    // unit vector of symmetry, axial semiaxis c
    float4 ell;  // angular momentum / mass, reserved (preserve)
};

struct ContactParams {
    uint4 bins;    // nx, ny, nz, number of bodies
    float4 box;    // xmax, ymax, zmax, dt
    float4 law;    // bin width, friction, normal restitution, overlap correction
};

#ifndef __METAL_VERSION__
static_assert(sizeof(Grain)==64 && sizeof(ContactParams)==48);
#endif

// GPU fields hold u on the three positive faces and a liquid volume fraction
// at the cell centre. No-slip motion of a resolved surface is not assumed.
struct WaterParams {
    uint4 dim;      // numbers of cells along x,y,z and number of grains
    float4 extent;  // box dimensions (m), dt (s)
    float4 fluid;   // cell width (m), g, air/water density ratio, water density
    float4 run;     // relaxation theta, layer balance flag, kinematic viscosity, column side
    float4 depth;   // base depth, added column height, x and z offsets
    uint4 methods;  // marker work guard, reserved
};
#ifndef __METAL_VERSION__
static_assert(sizeof(WaterParams)==96);
#endif
