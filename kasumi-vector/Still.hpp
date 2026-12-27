#pragma once
#import <AppKit/AppKit.h>
#import <ImageIO/ImageIO.h>
#import <UniformTypeIdentifiers/UniformTypeIdentifiers.h>
#include "Render.hpp"
#include <stdexcept>

// Photo export shares the running simulation, including any user interaction.
// Keep the previous view mode and never advance the clock to take a photograph.
inline NSData *prismPNG(Scene& scene, id<MTLDevice> device) {
    constexpr size_t width=7680, height=4320, stride=width*8;
    auto desc=[MTLTextureDescriptor texture2DDescriptorWithPixelFormat:MTLPixelFormatRGBA16Unorm
                width:width height:height mipmapped:NO];
    desc.storageMode=MTLStorageModeShared;
    desc.usage=MTLTextureUsageShaderWrite|MTLTextureUsageShaderRead;
    auto texture=[device newTextureWithDescriptor:desc];
    if(!texture) throw std::runtime_error("Unable to allocate an 8K image");
    struct Restore {
        Scene& scene;
        int mode,selection;
        ~Restore(){scene.quality=mode;scene.selected=selection;}
    } restore{scene,scene.quality,scene.selected};
    scene.selected=-1;
    scene.quality=4;
    double time=scene.time();
    scene.draw(texture,nil);
    scene.sync();
    if(time!=scene.time()) throw std::runtime_error("Clock advanced during photo export");
    NSMutableData *raw=[NSMutableData dataWithLength:stride*height];
    if(!raw) throw std::runtime_error("No memory for an 8K image");
    [texture getBytes:raw.mutableBytes bytesPerRow:stride fromRegion:MTLRegionMake2D(0,0,width,height) mipmapLevel:0];
    auto data=CGDataProviderCreateWithCFData((__bridge CFDataRef)raw);
    auto space=CGColorSpaceCreateWithName(kCGColorSpaceSRGB);
    auto bitmap=CGBitmapInfo(uint32_t(kCGBitmapByteOrder16Little)|uint32_t(kCGImageAlphaNoneSkipLast));
    auto image=CGImageCreate(width,height,16,64,stride,space,bitmap,data,nullptr,false,kCGRenderingIntentDefault);
    CGColorSpaceRelease(space);
    CGDataProviderRelease(data);
    if(!image) throw std::runtime_error("Unable to prepare a 16-bit RGB image");
    auto png=[NSMutableData data];
    auto dest=CGImageDestinationCreateWithData((__bridge CFMutableDataRef)png,(__bridge CFStringRef)UTTypePNG.identifier,1,nil);
    if(!dest){
        CGImageRelease(image);
        throw std::runtime_error("Unable to initialize the PNG encoder");
    }
    CGImageDestinationAddImage(dest,image,nil);
    bool ok=CGImageDestinationFinalize(dest);
    CFRelease(dest);
    CGImageRelease(image);
    if(!ok) throw std::runtime_error("PNG encoding failed");
    return png;
}
