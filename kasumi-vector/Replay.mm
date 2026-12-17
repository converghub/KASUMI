// Replay the exact same measured coarse-grid inputs through the shipping Metal kernel.
// No simulation update, no cross-solve state and no CPU implementation of the solver.
#import <Metal/Metal.h>
#include "Plume.hpp"
#include "Pressure.hpp"
#include <algorithm>
#include <chrono>
#include <cstring>
#include <fstream>
#include <iostream>
#include <sstream>

namespace {
constexpr unsigned batch=64, nx=12, ny=8, nz=6, cells=nx*ny*nz;
constexpr auto flags=MTLResourceStorageModeShared;
struct Pair { float p,b; };
using Grid=std::array<Pair,cells>;
struct Control { uint32_t mode,slot; float tolerance; uint32_t dump; };
struct Source { float x,z; };
using Clock=std::chrono::steady_clock;
const char* modes[]={"live","norm","vector","lift","dual"};
void require(bool ok,const char* message){if(!ok)throw std::runtime_error(message);}
double ms(Clock::time_point t){return std::chrono::duration<double,std::milli>(Clock::now()-t).count();}

std::vector<Source> read(std::istream& csv,std::istream& dump,std::vector<Grid>& rhs){
    std::vector<Source> params;
    std::string s;
    const std::string header="step,cycle,iterations,halfsteps,rejected,rel,proj,wnorm,bnorm,passed,repairs,x,z";
    require(std::getline(csv,s) && (s==header || s==header+",corrections" || s==header+",corrections,fineproj"),"unexpected trace schema");
    while(std::getline(csv,s)){
        std::replace(s.begin(),s.end(),',',' ');
        std::istringstream row(s);
        unsigned step,cycle,iterations,half,rejected,passed,repairs;
        double rel,proj,ww,bb; Source u;
        require(bool(row>>step>>cycle>>iterations>>half>>rejected>>rel>>proj>>ww>>bb>>passed>>repairs>>u.x>>u.z)
            && step==params.size()/2 && cycle==params.size()%2 && std::isfinite(u.x) && std::isfinite(u.z),
            "invalid row order or source position");
        auto& a=rhs.emplace_back();
        require(bool(dump.read(reinterpret_cast<char*>(a.data()),sizeof(Grid))),"short dump");
        double b2=0;
        for(auto& v:a){b2+=double(v.b)*v.b;v.p=0;} // discarded p never seeds replay
        require(std::abs(std::sqrt(b2)-bb)<=2.e-6*bb,"RHS norm and trace mismatch");
        params.push_back(u);
    }
    require(!params.empty() && params.size()%2==0 && dump.peek()==EOF,"dump/trace size mismatch");
    return params;
}
struct Run { double upload=0,encode=0,gpu=0,wall=0;std::vector<PressureSample> rows; };
struct Bench {
    id<MTLCommandQueue> queue;
    id<MTLComputePipelineState> pipe;
    id<MTLTexture> src[batch],dst;
    id<MTLBuffer> table,audit,result;
    Bench(id<MTLDevice> gpu){
        NSError* error=nil;
        NSURL* url=[NSURL fileURLWithPath:@"build/fluid.metallib"];
        auto lib=[gpu newLibraryWithURL:url error:&error];
        require(lib!=nil,"missing fluid.metallib");
        pipe=[gpu newComputePipelineStateWithFunction:[lib newFunctionWithName:@"flowCoarseBiCGSTAB"] error:&error];
        require(pipe && pipe.threadExecutionWidth==32 && pipe.maxTotalThreadsPerThreadgroup>=512,"incompatible kernel/device");
        queue=[gpu newCommandQueue];
        auto w=plume::makeTable();
        plume::appendFine(w,"build");
        table=[gpu newBufferWithBytes:w.data() length:w.size()*sizeof(float) options:flags];
        audit=[gpu newBufferWithLength:batch*sizeof(PressureSample) options:flags];
        result=[gpu newBufferWithLength:batch*sizeof(Grid) options:flags];
        require(queue && table && audit && result,"GPU buffer allocation");
        auto d=[[MTLTextureDescriptor alloc] init];
        d.textureType=MTLTextureType3D;d.pixelFormat=MTLPixelFormatRG32Float;
        d.width=nx;d.height=ny;d.depth=nz;d.storageMode=MTLStorageModeShared;d.usage=MTLTextureUsageShaderRead;
        for(auto& t:src){t=[gpu newTextureWithDescriptor:d];require(t!=nil,"source allocation");}
        d.usage=MTLTextureUsageShaderWrite;d.storageMode=MTLStorageModePrivate;
        dst=[gpu newTextureWithDescriptor:d];require(dst!=nil,"destination allocation");
    }
    Run run(unsigned mode,const std::vector<Grid>& rhs,const std::vector<Source>& params,std::ostream* dump){
        Run r; r.rows.reserve(rhs.size());
        auto start=Clock::now();
        for(size_t i=0;i<rhs.size();i+=batch)@autoreleasepool {
            unsigned count=unsigned(std::min<size_t>(batch,rhs.size()-i));
            auto mark=Clock::now();
            for(unsigned j=0;j<count;++j){
                [src[j] replaceRegion:MTLRegionMake3D(0,0,0,nx,ny,nz) mipmapLevel:0 slice:0
                    withBytes:rhs[i+j].data() bytesPerRow:nx*sizeof(Pair) bytesPerImage:nx*ny*sizeof(Pair)];
            }
            std::memset(audit.contents,0xff,audit.length);
            r.upload+=ms(mark);mark=Clock::now();
            auto cb=[queue commandBuffer];
            auto e=[cb computeCommandEncoder];
            [e setComputePipelineState:pipe];[e setTexture:dst atIndex:1];
            [e setBuffer:table offset:0 atIndex:1];[e setBuffer:audit offset:0 atIndex:2];
            [e setBuffer:result offset:0 atIndex:4];
            for(unsigned j=0;j<count;++j){
                auto u=params[i+j];
                float a[]={0,1.f/60,u.x,u.z,0,0,0}; // coarse kernel consumes only x,z
                Control c{mode,j,plumeTolerance,dump!=nullptr};
                [e setTexture:src[j] atIndex:0];
                [e setBytes:a length:sizeof(a) atIndex:0];
                [e setBytes:&c length:sizeof(c) atIndex:3];
                [e dispatchThreadgroups:MTLSizeMake(1,1,1) threadsPerThreadgroup:MTLSizeMake(512,1,1)];
            }
            [e endEncoding];[cb commit];r.encode+=ms(mark);
            [cb waitUntilCompleted];
            require(cb.status==MTLCommandBufferStatusCompleted && cb.GPUEndTime>cb.GPUStartTime,"Metal execution/timing");
            r.gpu+=(cb.GPUEndTime-cb.GPUStartTime)*1000;
            auto s=static_cast<const PressureSample*>(audit.contents);
            for(unsigned j=0;j<count;++j){
                require(s[j].heaterX==params[i+j].x && s[j].heaterZ==params[i+j].z &&
                        std::isfinite(s[j].relative) && std::isfinite(s[j].projected) && s[j].passed<=1,
                        "bad result or stale slot");
                r.rows.push_back(s[j]);
            }
            if(dump)dump->write(static_cast<const char*>(result.contents),count*sizeof(Grid));
        }
        r.wall=ms(start); return r;
    }
};
void save(const std::string& name,const std::vector<PressureSample>& rows){
    std::ofstream f("measurements/replay-"+name+".csv");f.precision(10);
    f<<"step,cycle,iterations,halfsteps,rejected,rel,proj,wnorm,bnorm,passed,repairs,x,z,corrections,fineproj\n";
    size_t i=0;
    for(auto& r:rows){
        f<<i/2<<','<<i%2<<','<<r.iterations<<','<<r.halfSteps<<','<<r.rejected<<','<<r.relative<<','<<r.projected<<','
         <<r.weightNorm<<','<<r.rhsNorm<<','<<r.passed<<','<<r.repairs<<','<<r.heaterX<<','<<r.heaterZ<<','<<r.corrections<<','<<r.fineProjected<<'\n';++i;
    }
    f.close();require(bool(f),"cannot write replay trace");
}
}
int main(int argc,char** argv){
    try{@autoreleasepool {
        auto gpu=MTLCreateSystemDefaultDevice();require(gpu!=nil,"Metal unavailable");
        require(argc==3,"Usage: build/replay PATH_TO_TRACE_CSV PATH_TO_RAW_DUMP");
        std::ifstream csv(argv[1]),dump(argv[2],std::ios::binary);
        std::vector<Grid> rhs;auto params=read(csv,dump,rhs);
        Bench test(gpu);
        std::cout<<gpu.name.UTF8String<<", "<<rhs.size()<<" coarse solves per pass, batch "<<batch<<"\n";
        std::vector<PressureSample> warm[5];
        for(unsigned m=0;m<5;++m){
            std::ofstream out(std::string("build/replay-")+modes[m]+".bin",std::ios::binary);
            warm[m]=test.run(m,rhs,params,&out).rows;
            out.close();require(bool(out),"cannot write warmup dump");
            save(modes[m],warm[m]);
        }
        // Cyclic Latin square: all five policies occupy each position once.
        const unsigned order[5]={0,1,4,2,3};
        std::ofstream f("measurements/replay-times.csv"); f.precision(10);
        f<<"round,position,solver,count,cpu_upload_ms,cpu_encode_commit_ms,gpu_ms,wall_ms,equal_to_warmup\n";
        bool match=true;
        for(unsigned k=0;k<5;++k)for(unsigned q=0;q<5;++q){
            unsigned m=(order[q]+k)%5; auto r=test.run(m,rhs,params,nullptr);
            bool same=std::memcmp(r.rows.data(),warm[m].data(),rhs.size()*sizeof(PressureSample))==0;
            f<<k+1<<','<<q+1<<','<<modes[m]<<','<<rhs.size()<<','<<r.upload<<','<<r.encode<<','<<r.gpu<<','<<r.wall<<','<<same<<'\n';
            match&=same;
        }
        f.close();require(bool(f),"cannot write replay times");
        require(match,"timed diagnostics changed from warmup");
        return 0;
    }}catch(std::exception& e){std::cerr<<e.what()<<'\n';return 1;}
}
