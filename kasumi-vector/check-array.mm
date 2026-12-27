#import <Metal/Metal.h>
#include "Chamber.hpp"
#include <cstdio>

// Benchmark one geometry rebuild. This is deliberately separate from
// pressure, transport, rendering and command-encoder construction.
namespace {
using Tex=id<MTLTexture>;
using Buf=id<MTLBuffer>;
using PSO=id<MTLComputePipelineState>;
void run(){
    auto dev=MTLCreateSystemDefaultDevice();
    auto q=[dev newCommandQueue];
    NSError *err=nil;
    auto lib=[dev newLibraryWithURL:[NSURL fileURLWithPath:@"build/check-array.metallib"] error:&err];
    if(!lib || !q)throw std::runtime_error("Missing library or command queue");
    auto pipeline=[&](NSString *name){
        auto p=[dev newComputePipelineStateWithFunction:[lib newFunctionWithName:name] error:&err];
        if(!p)throw std::runtime_error("Missing array pipeline");
        return p;
    };
    PSO fold=pipeline(@"solidPrimitives"),list=pipeline(@"enumeratedBalls");
    constexpr uint32_t w=192,h=128,d=96;
    auto desc=[MTLTextureDescriptor new];desc.textureType=MTLTextureType3D;
    desc.width=w;desc.height=h;desc.depth=d;
    desc.storageMode=MTLStorageModePrivate;
    desc.pixelFormat=MTLPixelFormatRG16Float;
    desc.usage=MTLTextureUsageShaderRead|MTLTextureUsageShaderWrite;
    auto field=[dev newTextureWithDescriptor:desc];
    if(!field)throw std::runtime_error("Missing field");
    auto copy=[dev newBufferWithLength:w*h*d*4 options:MTLResourceStorageModeShared];
    if(!copy)throw std::runtime_error("Missing readback storage");
    std::fprintf(stderr,"%s, %u cells\n",dev.name.UTF8String,w*h*d);
    std::puts("copies,trial,fold_us,enumeration_us,ratio,occupied");
    for(int example:{5,6}){
        auto b=solid::preset(example).bodies.at(0);
        std::vector<simd_float4> balls;
        auto step=b.pitch();
        auto item=solid::place(b,0);
        auto g=b.grid;
        for(unsigned z=0;z<g[2];++z)for(unsigned y=0;y<g[1];++y)for(unsigned x=0;x<g[0];++x){
            auto center=b.center-.5f*b.size+step*(solid::V{float(x),float(y),float(z)}+.5f);
            balls.push_back(simd_make_float4(center,b.partSize().x/2.f));
        }
        auto buf=[dev newBufferWithBytes:balls.data() length:balls.size()*sizeof(simd_float4) options:MTLResourceStorageModeShared];
        if(!buf)throw std::runtime_error("Missing sphere list");
        auto finish=[](id<MTLCommandBuffer> cb){
            [cb commit];[cb waitUntilCompleted];
            if(cb.status!=MTLCommandBufferStatusCompleted)throw std::runtime_error("GPU failed");
        };
        auto measure=[&](bool folded,int repeat){
            auto cb=[q commandBuffer];auto e=[cb computeCommandEncoder];
            [e setComputePipelineState:folded?fold:list];
            [e setTexture:field atIndex:0];
            uint32_t count=folded?1:b.count();
            if(folded)[e setBytes:&item length:sizeof(item) atIndex:1];
            else [e setBuffer:buf offset:0 atIndex:1];
            [e setBytes:&count length:sizeof(count) atIndex:2];
            for(int k=0;k<repeat;++k)[e dispatchThreads:MTLSizeMake(w,h,d) threadsPerThreadgroup:MTLSizeMake(8,4,4)];
            [e endEncoding];finish(cb);
            return 1.e6*(cb.GPUEndTime-cb.GPUStartTime)/repeat;
        };
        auto read=[&](){
            auto cb=[q commandBuffer];auto e=[cb blitCommandEncoder];
            [e copyFromTexture:field sourceSlice:0 sourceLevel:0 sourceOrigin:MTLOriginMake(0,0,0)
                sourceSize:MTLSizeMake(w,h,d) toBuffer:copy destinationOffset:0 destinationBytesPerRow:4*w
                destinationBytesPerImage:4*w*h];
            [e endEncoding];finish(cb);
            auto ptr=static_cast<const _Float16*>(copy.contents);
            std::vector<bool> mask(w*h*d);
            for(unsigned i=0;i<w*h*d;++i)mask[i]=ptr[i*2]<=0;
            return mask;
        };
        measure(false,1);auto explicitMask=read();
        measure(true,1);auto folded=read();
        if(explicitMask!=folded)throw std::runtime_error("Masks differ");
        unsigned count=std::count(folded.begin(),folded.end(),true);
        if(count!=(example==5?87552u:221184u))throw std::runtime_error("Missing solid cells");
        for(int j=0;j<7;++j)@autoreleasepool{
            double a=0,best=0;
            if(j%2){a=measure(true,50);best=measure(false,1);}
            else {best=measure(false,1);a=measure(true,50);}
            std::printf("%u,%d,%.5f,%.5f,%.4f,%u\n",b.count(),j,a,best,best/a,count);
        }
    }
}
}
int main()try{
    @autoreleasepool{run();}
    return 0;
}catch(const std::exception& e){std::fprintf(stderr,"%s\n",e.what());return 1;}
