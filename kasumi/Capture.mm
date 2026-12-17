#include "Render.hpp"
#include <cstdio>
#include <algorithm>
#include <chrono>
#include <vector>
#include <iostream>
#include <stdexcept>
#include <string>
#include <cmath>

int main(int argc,const char** argv) try { @autoreleasepool {
    using Clock=std::chrono::steady_clock;
    int w=1280,h=720,res=128,frames=1,fps=30,quality=2;
    float start=0,zoom=1,exposure=1;
    bool movie=true,benchmark=false,tour=false;
    for(int i=1;i<argc;i++){
        std::string a(argv[i]);
        if(a=="--interactive"){movie=false;continue;}
        if(a=="--tour"){movie=false;tour=true;continue;}
        if(a=="--bench"){benchmark=true;continue;}
        if(++i>=argc)throw std::runtime_error("Missing option value");
        if(a=="--width")w=std::stoi(argv[i]);
        else if(a=="--height")h=std::stoi(argv[i]);
        else if(a=="--grid")res=std::stoi(argv[i]);
        else if(a=="--quality")quality=std::stoi(argv[i]);
        else if(a=="--frames")frames=std::stoi(argv[i]);
        else if(a=="--fps")fps=std::stoi(argv[i]);
        else if(a=="--start")start=std::stof(argv[i]);
        else if(a=="--zoom")zoom=std::stof(argv[i]);
        else if(a=="--exposure")exposure=std::stof(argv[i]);
        else throw std::runtime_error("Unknown option "+a);
    }
    if(w<64||w>8192||h<64||h>8192||quality<0||quality>3||frames<1||fps<10||fps>120||!std::isfinite(start)||start<0||start>1800||
       !std::isfinite(zoom)||!(zoom>.2&&zoom<3)||!(exposure>0&&exposure<=5))throw std::runtime_error("Invalid capture");
    auto device=MTLCreateSystemDefaultDevice();
    if(!device)throw std::runtime_error("Missing Metal device");
    auto dir=NSProcessInfo.processInfo.arguments.firstObject.stringByDeletingLastPathComponent;
    Scene scene(device,dir,res);scene.cinema=movie;scene.zoom=zoom;scene.exposure=exposure;
    scene.quality=quality;scene.advance(int(std::round(start*60)));
    if(tour)scene.cameraPass();
    scene.sync();
    auto d=[MTLTextureDescriptor texture2DDescriptorWithPixelFormat:MTLPixelFormatBGRA8Unorm width:w height:h mipmapped:NO];
    d.storageMode=MTLStorageModeShared;d.usage=MTLTextureUsageShaderWrite|MTLTextureUsageShaderRead;
    id<MTLTexture> tex=[device newTextureWithDescriptor:d];
    if(!tex)throw std::runtime_error("Failed to allocate output");
    std::vector<unsigned char> buf(w*h*4);
    std::cerr<<device.name.UTF8String<<", grid "<<res<<", "<<w<<"x"<<h<<", "<<frames<<" frames at "<<fps
             <<" fps, quality "<<quality<<", "<<(tour?"camera pass":(movie?"film":"interactive"))<<"\n";
    std::vector<double> times;
    auto begin=Clock::now();
    for(int i=0;i<frames;i++) { @autoreleasepool {
        if(i>0)scene.update(1.f/fps);
        scene.draw(tex,nil);
        scene.sync();
        times.push_back(scene.lastGPUTime());
        if(!benchmark||i==0||i==frames-1){
            [tex getBytes:buf.data() bytesPerRow:w*4 fromRegion:MTLRegionMake2D(0,0,w,h) mipmapLevel:0];
            if(!benchmark && std::fwrite(buf.data(),1,buf.size(),stdout)!=buf.size())
                throw std::runtime_error("Short output write");
            if(benchmark){
                long long sum=0;int peak=0;
                for(size_t j=0;j<buf.size();j+=4){sum+=buf[j+1];peak=std::max(peak,int(buf[j+1]));}
                if(peak<110||sum<w*h)throw std::runtime_error("Bad output");
            }
        }
        if(i%60==0||i==frames-1)std::cerr<<"frame "<<i<<" sim "<<scene.time()<<"s GPU "<<times.back()<<" ms\n";
    }}
    double elapsed=std::chrono::duration<double>(Clock::now()-begin).count();
    std::sort(times.begin(),times.end());
    int slow=std::count_if(times.begin(),times.end(),[fps](double t){return t>1000./fps;});
    std::cerr<<"GPU frames over "<<1000./fps<<" ms: "<<slow<<" / "<<frames<<"\n";
    std::cerr<<"seconds "<<elapsed<<", throughput "<<frames/elapsed<<" fps, GPU ms median "<<times[frames/2]
             <<" p95 "<<times[(frames-1)*95/100]<<" max "<<times.back()<<"\n";
    return 0;
}}catch(const std::exception& e){std::cerr<<e.what()<<"\n";return 1;}
