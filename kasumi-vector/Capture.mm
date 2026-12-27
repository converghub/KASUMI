#include "Chamber.hpp"
#include "SolidImport.hpp"
#include <cstdio>
#include <algorithm>
#include <chrono>
#include <vector>
#include <iostream>
#include <fstream>
#include <stdexcept>
#include <string>
#include <cmath>

int main(int argc,const char** argv) try { @autoreleasepool {
    using Clock=std::chrono::steady_clock;
    int w=1280,h=720,res=128,frames=1,fps=30,quality=2;
    float detail=0,start=0,zoom=1,exposure=1;
    bool sparse=false,movie=true,benchmark=false,tour=false,deep=false;
    int interval=0,tracer=0,experiment=-1,warmup=150;
    std::string layout,model,saveLayout;
    bool overrideZoom=false;
    std::string plates,timings,trace,dump,solver="live";
    for(int i=1;i<argc;i++){
        std::string a(argv[i]);
        if(a=="--sparse"){sparse=true;continue;}
        if(a=="--interactive"){movie=false;continue;}
        if(a=="--tour"){movie=false;tour=true;continue;}
        if(a=="--bench"){benchmark=true;continue;}
        if(a=="--deep"){deep=true;continue;}
        if(++i>=argc)throw std::runtime_error("Missing option value");
        if(a=="--width")w=std::stoi(argv[i]);
        else if(a=="--detail")detail=std::stof(argv[i]);
        else if(a=="--solver")solver=argv[i];
        else if(a=="--dump")dump=argv[i];
        else if(a=="--trace")trace=argv[i];
        else if(a=="--tracer")tracer=std::stoi(argv[i]);
        else if(a=="--interval")interval=std::stoi(argv[i]);
        else if(a=="--timings")timings=argv[i];
        else if(a=="--plates")plates=argv[i];
        else if(a=="--height")h=std::stoi(argv[i]);
        else if(a=="--grid")res=std::stoi(argv[i]);
        else if(a=="--quality")quality=std::stoi(argv[i]);
        else if(a=="--frames")frames=std::stoi(argv[i]);
        else if(a=="--fps")fps=std::stoi(argv[i]);
        else if(a=="--start")start=std::stof(argv[i]);
        else if(a=="--zoom"){zoom=std::stof(argv[i]);overrideZoom=true;}
        else if(a=="--layout")layout=argv[i];
        else if(a=="--model")model=argv[i];
        else if(a=="--preset"){experiment=std::stoi(argv[i]);if(experiment<0)throw std::invalid_argument("Negative preset");}
        else if(a=="--save-layout")saveLayout=argv[i];
        else if(a=="--warmup")warmup=std::stoi(argv[i]);
        else if(a=="--exposure")exposure=std::stof(argv[i]);
        else throw std::runtime_error("Unknown option "+a);
    }
    if(w<64||w>8192||h<64||h>8192||quality<1||quality>7||!(detail>=0&&detail<=1)||frames<1||interval<0||interval>3600||fps<10||fps>120||!std::isfinite(start)||start<0||start>1800||
       !std::isfinite(zoom)||!(zoom>.2&&zoom<3)||!(exposure>0&&exposure<=5))throw std::runtime_error("Invalid capture");
    auto device=MTLCreateSystemDefaultDevice();
    if(!device)throw std::runtime_error("Missing Metal device");
    if(!plates.empty() && (!movie||!deep||quality!=4||benchmark||start!=0||fps!=60||interval!=0))
        throw std::runtime_error("--plates requires the 60 Hz film, --deep and --quality 4");
    auto dir=NSProcessInfo.processInfo.arguments.firstObject.stringByDeletingLastPathComponent;
    if(!dump.empty()&&trace.empty())throw std::runtime_error("--dump requires --trace");
    auto file=[](const std::string& s){return [NSURL fileURLWithFileSystemRepresentation:s.c_str() isDirectory:NO relativeToURL:nil];};
    if((!layout.empty()&&!model.empty())||(experiment>=0&&(!layout.empty()||!model.empty()))||warmup<0||warmup>108000)
        throw std::invalid_argument("Choose a single layout, preset or model and a valid warm-up length");
    const bool custom=!layout.empty()||!model.empty()||experiment>=0;
    auto chamber=layout.empty()?solid::preset(std::max(experiment,0)):solid::file::read(file(layout));
    if(!model.empty()){
        auto b=solid::initial(solid::Kind::Mesh);
        b.mesh=solid::importMesh(model);
        b.label=file(model).lastPathComponent.UTF8String;
        chamber.bodies.push_back(b);
    }
    if(solid::active(chamber.bodies)){
        if(!trace.empty()||!plates.empty())throw std::invalid_argument("Rectangular pressure logs and film plates require an empty chamber");
        std::cerr<<"wall projection, "<<chamber.bodies.size()<<" object(s)\n";
    }
    Scene scene(device,dir,res,tracer,parsePressure(solver),!dump.empty(),sparse?-detail:detail,false);
    if(custom)chamber.install(scene);
    if(overrideZoom)scene.zoom=zoom;
    if(!saveLayout.empty())solid::file::write(file(saveLayout),solid::Chamber::snapshot(scene));
    scene.cinema=movie;scene.exposure=exposure;
    scene.advance(warmup);
    scene.quality=quality;scene.advance(int(std::round(start*60)));
    if(tour)scene.cameraPass();
    scene.sync();
    auto fmt=deep?MTLPixelFormatRGBA16Unorm:MTLPixelFormatBGRA8Unorm;
    auto d=[MTLTextureDescriptor texture2DDescriptorWithPixelFormat:fmt width:w height:h mipmapped:NO];
    d.storageMode=MTLStorageModeShared;d.usage=MTLTextureUsageShaderWrite|MTLTextureUsageShaderRead;
    id<MTLTexture> tex=[device newTextureWithDescriptor:d];
    if(!tex)throw std::runtime_error("Failed to allocate output");
    const size_t bpp=deep?8:4;
    std::vector<unsigned char> buf(w*h*bpp);
    std::cerr<<device.name.UTF8String<<", solver "<<(solid::active(scene.bodies())?"wall":solver)<<(sparse?" sparse":"")<<", detail "<<detail<<", grid "<<res<<", tracer "<<tracer<<", "<<w<<"x"<<h<<", "<<frames<<" frames at "<<fps
             <<" fps, quality "<<quality<<", "<<(tour?"camera pass":(movie?"film":"interactive"))<<"\n";
    std::vector<double> times;
    std::vector<double> clockMs;times.reserve(frames);clockMs.reserve(frames);
    auto begin=Clock::now();
    for(int i=0;i<frames;i++) { @autoreleasepool {
        auto tic=Clock::now();
        if(i>0){
            if(interval)scene.advance(interval);
            else scene.update(1.f/fps);
        }
        scene.draw(tex,nil);
        scene.sync();
        times.push_back(scene.lastGPUTime());
        clockMs.push_back(1000*std::chrono::duration<double>(Clock::now()-tic).count());
        if(!benchmark||i==0||i==frames-1){
            [tex getBytes:buf.data() bytesPerRow:w*bpp fromRegion:MTLRegionMake2D(0,0,w,h) mipmapLevel:0];
            if(!benchmark && std::fwrite(buf.data(),1,buf.size(),stdout)!=buf.size())
                throw std::runtime_error("Short output write");
            if(benchmark){
                long long sum=0;int peak=0;
                for(size_t j=0;j<buf.size();j+=bpp){int g=buf[j+(deep?3:1)];sum+=g;peak=std::max(peak,g);}
                if(peak<110||sum<w*h)throw std::runtime_error("Bad output");
            }
        }
        if(!plates.empty() && (i==24 || i==399 || i==735 || i==1092)){
            // Evaluate the same flow again, without taking a step. This is a
            // separate native 8K render, not an enlargement of the movie frame.
            auto image=[MTLTextureDescriptor texture2DDescriptorWithPixelFormat:MTLPixelFormatRGBA16Unorm
                        width:7680 height:4320 mipmapped:NO];
            image.storageMode=MTLStorageModeShared;image.usage=MTLTextureUsageShaderRead|MTLTextureUsageShaderWrite;
            auto dst=[device newTextureWithDescriptor:image];
            if(!dst)throw std::runtime_error("8K texture allocation failed");
            double before=scene.time();
            scene.draw(dst,nil);
            scene.sync();
            if(before!=scene.time())throw std::runtime_error("Unexpected step between movie and still");
            std::ofstream output(plates+"/"+std::to_string(i)+".rgba64le",std::ios::binary);
            std::vector<unsigned char> rows(7680*8*72);
            for(int y=0;y<4320;y+=72){
                [dst getBytes:rows.data() bytesPerRow:7680*8 fromRegion:MTLRegionMake2D(0,y,7680,72) mipmapLevel:0];
                output.write(reinterpret_cast<const char*>(rows.data()),rows.size());
            }
            output.close();
            if(!output)throw std::runtime_error("Unable to store 8K frame");
            std::cerr<<"8K plate "<<i<<" sim "<<scene.time()<<"s GPU "<<scene.lastGPUTime()<<" ms\n";
        }
        if(i%30==0||i==frames-1)std::cerr<<"frame "<<i<<" sim "<<scene.time()<<"s GPU "<<times.back()<<" ms\n";
    }}
    double elapsed=std::chrono::duration<double>(Clock::now()-begin).count();
    if(!timings.empty()){
        std::ofstream output(timings);
        output<<"frame,gpu_ms,wall_ms\n";output.precision(10);
        for(int i=0;i<frames;i++)output<<i<<','<<times[i]<<','<<clockMs[i]<<'\n';
        output.close();
        if(!output)throw std::runtime_error("Failed to save timing CSV");
    }
    if(!trace.empty()){
        std::ofstream file(trace);
        file.precision(10);
        file<<"step,cycle,iterations,halfsteps,rejected,rel,proj,wnorm,bnorm,passed,repairs,x,z,corrections,fineproj\n";
        auto rows=scene.pressureLog();
        size_t fails=0;
        for(size_t i=0;i<rows.size();++i){
            auto r=rows[i];
            file<<i/2<<','<<i%2<<','<<r.iterations<<','<<r.halfSteps<<','<<r.rejected<<','
                <<r.relative<<','<<r.projected<<','<<r.weightNorm<<','<<r.rhsNorm<<','<<r.passed<<','<<r.repairs<<','<<r.heaterX<<','<<r.heaterZ<<','<<r.corrections<<','<<r.fineProjected<<'\n';
            fails+=!r.passed;
        }
        file.close();
        if(!file)throw std::runtime_error("Failed to save pressure CSV");
        std::cerr<<"pressure solves "<<rows.size()<<" outside thresholds "<<fails<<"\n";
        if(!dump.empty()){
            std::ofstream raw(dump,std::ios::binary);
            raw.write(scene.raw(),rows.size()*576*8);
            raw.close();
            if(!raw)throw std::runtime_error("Failed to save pressure dump");
        }
        if(fails && solver!="live")throw std::runtime_error("Pressure gate miss");
    }
    std::sort(times.begin(),times.end());
    int slow=std::count_if(times.begin(),times.end(),[fps](double t){return t>1000./fps;});
    std::cerr<<"GPU frames over "<<1000./fps<<" ms: "<<slow<<" / "<<frames<<"\n";
    std::cerr<<"seconds "<<elapsed<<", throughput "<<frames/elapsed<<" fps, GPU ms median "<<times[frames/2]
             <<" p95 "<<times[(frames-1)*95/100]<<" max "<<times.back()<<"\n";
    return 0;
}}catch(const std::exception& e){std::cerr<<e.what()<<"\n";return 1;}
