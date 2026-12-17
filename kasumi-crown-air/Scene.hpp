#pragma once
#import <Metal/Metal.h>
#import <QuartzCore/QuartzCore.h>
#include "Profile.hpp"
#include <string>
namespace ks {
inline void require(bool yes,const char* message){ if(!yes)throw std::runtime_error(message); }
struct Scene {
    id<MTLDevice> device;
    id<MTLCommandQueue> queue;
    id<MTLComputePipelineState> createMesh,createNormals,photo,finish;
    id<MTLTexture> linear;
    id<MTLBuffer> rings,vertices,normals,triangles,scratch;
    id<MTLAccelerationStructure> accel;
    MTLAccelerationStructureTriangleGeometryDescriptor *geometry;
    MTLPrimitiveAccelerationStructureDescriptor *descriptor;
    static constexpr int cols=448,maxrings=920,maxverts=maxrings*cols+312*100;
    Crown flow;
    Profile profile;
    bool detail=true;
    float yaw=.045f,tilt=.251f,zoom=1;
    unsigned bounces=6;
    explicit Scene(NSString* path,double velocity=3.65,double film=.18):flow(velocity,film){
        device=MTLCreateSystemDefaultDevice();
        require(device&&device.supportsRaytracing,"Metal ray tracing unavailable");
        queue=[device newCommandQueue];
        NSError* err=nil;
        id<MTLLibrary> lib=[device newLibraryWithURL:[NSURL fileURLWithPath:path] error:&err];
        require(lib!=nil,err?err.localizedDescription.UTF8String:"missing metallib");
        auto kernel=[&](NSString* name){
            NSError *e=nil;
            auto k=[device newComputePipelineStateWithFunction:[lib newFunctionWithName:name] error:&e];
            require(k!=nil,e?e.localizedDescription.UTF8String:"compute pipeline");
            return k;
        };
        createMesh=kernel(@"mesh");createNormals=kernel(@"normals");photo=kernel(@"photograph");finish=kernel(@"finish");
        rings=[device newBufferWithLength:sizeof(F)*(maxrings+100) options:MTLResourceStorageModeShared];
        vertices=[device newBufferWithLength:12*maxverts options:MTLResourceStorageModePrivate];
        normals=[device newBufferWithLength:12*maxverts options:MTLResourceStorageModePrivate];
        triangles=[device newBufferWithLength:24*maxverts options:MTLResourceStorageModePrivate];
        geometry=[MTLAccelerationStructureTriangleGeometryDescriptor descriptor];
        geometry.vertexBuffer=vertices;geometry.vertexStride=12;geometry.vertexFormat=MTLAttributeFormatFloat3;
        geometry.indexBuffer=triangles;geometry.indexType=MTLIndexTypeUInt32;
        geometry.triangleCount=maxverts*2;geometry.opaque=YES;
        descriptor=[MTLPrimitiveAccelerationStructureDescriptor descriptor];
        descriptor.geometryDescriptors=@[geometry];descriptor.usage=MTLAccelerationStructureUsagePreferFastBuild;
        auto sizes=[device accelerationStructureSizesWithDescriptor:descriptor];
        accel=[device newAccelerationStructureWithSize:sizes.accelerationStructureSize];
        scratch=[device newBufferWithLength:sizes.buildScratchBufferSize options:MTLResourceStorageModePrivate];
        require(rings&&scratch&&vertices&&normals&&triangles&&accel,"allocation failed");
        profile.extract(flow);
    }
    void tick(){flow.advance();profile.extract(flow);}
    void reset(){flow.reset();profile.extract(flow);}
    void encode(id<MTLCommandBuffer> cb,id<MTLTexture> tex){
        uint32_t nr=uint32_t(profile.rings.size()),nd=detail?uint32_t(profile.drops.size()):0;
        require(nr>=2&&nr<=maxrings&&nd<=100,"surface size outside limits");
        uint32_t nv=nr*cols+312*nd;
        float t=flow.time;
        float aspect=float(tex.width)/tex.height;
        float expand=Profile::smooth(.12f,3.f,t);
        float h=(1.02f+.69f*expand)/zoom*std::max(1.f,1.72f/aspect);
        Params params={{t,profile.r,profile.h,profile.level},{yaw,tilt,zoom,aspect},
                  {.1f*h,.65f-.36f*Profile::smooth(-.52f,.74f,t)+.52f*expand,detail?1.f:0.f,0},
                  {nr,cols,nd,bounces},{0,0,0,0}};
        auto* dst=(F*)rings.contents;
        memcpy(dst,profile.rings.data(),nr*sizeof(F));
        if(nd)memcpy(dst+nr,profile.drops.data(),nd*sizeof(F));
        id<MTLComputeCommandEncoder> e=[cb computeCommandEncoder];
        [e setBuffer:rings offset:0 atIndex:0];[e setBuffer:vertices offset:0 atIndex:1];
        [e setBuffer:triangles offset:0 atIndex:2];[e setBytes:&params length:sizeof(params) atIndex:3];
        [e setComputePipelineState:createMesh];
        [e dispatchThreads:MTLSizeMake(nv,1,1) threadsPerThreadgroup:MTLSizeMake(128,1,1)];
        [e memoryBarrierWithScope:MTLBarrierScopeBuffers];
        [e setBuffer:normals offset:0 atIndex:2];[e setComputePipelineState:createNormals];
        [e dispatchThreads:MTLSizeMake(nv,1,1) threadsPerThreadgroup:MTLSizeMake(128,1,1)];[e endEncoding];
        geometry.triangleCount=2*nv;
        auto ab=[cb accelerationStructureCommandEncoder];
        [ab buildAccelerationStructure:accel descriptor:descriptor scratchBuffer:scratch scratchBufferOffset:0];
        [ab endEncoding];
        if(!linear||linear.width!=tex.width||linear.height!=tex.height){
            auto td=[MTLTextureDescriptor texture2DDescriptorWithPixelFormat:MTLPixelFormatRGBA16Float width:tex.width height:tex.height mipmapped:NO];
            td.storageMode=MTLStorageModePrivate;td.usage=MTLTextureUsageShaderRead|MTLTextureUsageShaderWrite;
            linear=[device newTextureWithDescriptor:td];
        }
        auto rc=[cb computeCommandEncoder];
        [rc setComputePipelineState:photo];[rc setTexture:linear atIndex:0];[rc setAccelerationStructure:accel atBufferIndex:0];
        [rc setBuffer:normals offset:0 atIndex:1];[rc setBuffer:triangles offset:0 atIndex:2];
        [rc setBytes:&params length:sizeof(params) atIndex:3];
        [rc dispatchThreads:MTLSizeMake(tex.width,tex.height,1) threadsPerThreadgroup:MTLSizeMake(16,8,1)];
        [rc memoryBarrierWithScope:MTLBarrierScopeTextures];
        [rc setComputePipelineState:finish];[rc setTexture:tex atIndex:1];
        [rc dispatchThreads:MTLSizeMake(tex.width,tex.height,1) threadsPerThreadgroup:MTLSizeMake(16,8,1)];
        [rc endEncoding];
    }
};
}
