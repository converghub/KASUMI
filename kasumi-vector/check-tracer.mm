#import <Metal/Metal.h>
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <stdexcept>
#include <simd/simd.h>

int main(int argc,char**argv)try { @autoreleasepool {
    if(argc!=2)throw std::runtime_error("Expected check-tracer.metallib");
    auto dev=MTLCreateSystemDefaultDevice();
    NSError *error=nil;
    auto lib=[dev newLibraryWithURL:[NSURL fileURLWithPath:[NSString stringWithUTF8String:argv[1]]] error:&error];
    if(!lib)throw std::runtime_error("Missing Metal test library");
    auto d=[MTLTextureDescriptor new];
    d.textureType=MTLTextureType3D;d.pixelFormat=MTLPixelFormatRGBA16Float;
    d.width=d.height=d.depth=16;d.usage=MTLTextureUsageShaderRead|MTLTextureUsageShaderWrite;
    d.storageMode=MTLStorageModePrivate;
    auto v=[dev newTextureWithDescriptor:d];
    auto data=[dev newBufferWithLength:8000*sizeof(simd_float4) options:MTLResourceStorageModeShared];
    auto q=[dev newCommandQueue];
    auto cb=[q commandBuffer];
    auto e=[cb computeCommandEncoder];
    for(NSString *name in @[@"populateFaces",@"readTracerVelocity"]){
        auto fun=[lib newFunctionWithName:name];
        auto pipeline=[dev newComputePipelineStateWithFunction:fun error:&error];
        if(!pipeline || !data || !v)throw std::runtime_error("Metal setup failed");
        [e setComputePipelineState:pipeline];
        [e setTexture:v atIndex:0];
        NSUInteger n=[name isEqualToString:@"populateFaces"]?16:20;
        if(n==20)[e setBuffer:data offset:0 atIndex:0];
        [e dispatchThreads:MTLSizeMake(n,n,n) threadsPerThreadgroup:MTLSizeMake(4,4,4)];
    }
    [e endEncoding];[cb commit];[cb waitUntilCompleted];
    if(cb.status!=MTLCommandBufferStatusCompleted)throw std::runtime_error("Metal dispatch failed");
    auto values=static_cast<const simd_float4*>(data.contents);
    double worst=0;
    for(int i=0;i<8000;i++){
        int p[]={i%20,(i/20)%20,i/400};
        const double coeff[]={1,.5,-.25};
        for(int j=0;j<3;++j){
            double x=(p[j]+.5)*.8;
            double expected=coeff[j]*std::min({1.,x,16.-x});
            double delta=std::abs(values[i][j]-expected);
            if(!std::isfinite(delta)||delta>.002)throw std::runtime_error("Incorrect staggered boundary interpolation");
            worst=std::max(worst,delta);
        }
    }
    printf("MAC normal components, six walls and interior, 24000 checks. Max absolute error %.9g\n",worst);
    return 0;
}}catch(const std::exception& e){fprintf(stderr,"%s\n",e.what());return 1;}
