#include "Advance.hpp"
#include "Reading.hpp"
#include <cstdio>
#include <string>
#include <chrono>
#include <charconv>
#include <limits>
#include <cctype>

namespace {
template<class T> T number(const std::string& s){
    T value{};
    if constexpr(std::is_integral_v<T>){
        auto end=s.data()+s.size();
        auto r=std::from_chars(s.data(),end,value);
        if(r.ec==std::errc() && r.ptr==end)return value;
    }else if(!s.empty() && !std::isspace(static_cast<unsigned char>(s.front()))){
        size_t used=0;
        if constexpr(std::is_same_v<T,float>)value=std::stof(s,&used);
        else value=std::stod(s,&used);
        if(used==s.size() && std::isfinite(value))return value;
    }
    throw std::invalid_argument("Number out of range or not fully parsed: "+s);
}
int run(int argc,char** argv){
    Settings s;
    int steps=20,interval=5;
    double limit=.88;
    for(int j=1;j<argc;++j){
        std::string a=argv[j];
        if(a=="--unguarded"){s.guard=false;continue;}
        if(a=="--unbalanced"){s.balance=false;continue;}
        if(a=="--flat"){s.water.y=0;continue;}
        if(a=="--empty"){s.layers={0,0,0,0};continue;}
        if(a=="--million"){s.side=384;s.layers={200,25,200,0};continue;}
        if(a=="--grid" && j+3<argc){
            for(int k=0;k<3;++k){
                s.layers[k]=number<uint32_t>(argv[++j]);
                if(!s.layers[k])throw std::invalid_argument("--grid requires three positive counts, use --empty for zero grains");
            }
            continue;
        }
        if(++j>=argc)throw std::invalid_argument("Missing argument");
        std::string value=argv[j];
        if(a=="--cycles")s.cycles=number<int>(value);
        else if(a=="--max-cycles")s.maxCycles=number<int>(value);
        else if(a=="--start-cycles")s.initialCycles=number<int>(value);
        else if(a=="--bin")s.law.x=number<float>(value);
        else if(a=="--limit")limit=number<double>(value);
        else if(a=="--sub")s.contactsPerStep=number<int>(value);
        else if(a=="--beta")s.law.w=number<float>(value);
        else if(a=="--a")s.material.x=number<float>(value);
        else if(a=="--c")s.material.y=number<float>(value);
        else if(a=="--friction")s.law.y=number<float>(value);
        else if(a=="--n")s.side=number<uint32_t>(value);
        else if(a=="--lift")s.lift=number<float>(value);
        else if(a=="--theta")s.theta=number<float>(value);
        else if(a=="--density")s.material.z=number<float>(value);
        else if(a=="--dt")s.box.w=number<float>(value);
        else if(a=="--air")s.air=number<float>(value);
        else if(a=="--steps")steps=number<int>(value);
        else if(a=="--every")interval=number<int>(value);
        else throw std::invalid_argument("Unknown option "+a);
    }
    if(!(limit>0 && limit<=1) || steps<=0 || interval<=0)throw std::invalid_argument("Steps and observation interval must be positive");
    s.check();
    auto d=MTLCreateSystemDefaultDevice();
    if(!d)throw std::runtime_error("No Metal device");
    auto q=[d newCommandQueue];
    auto path=[NSProcessInfo.processInfo.arguments.firstObject.stringByDeletingLastPathComponent
        stringByAppendingPathComponent:@"transport.metallib"];
    NSError* error=nil;
    auto lib=[d newLibraryWithURL:[NSURL fileURLWithPath:path] error:&error];
    if(!lib)throw std::runtime_error(error.localizedDescription.UTF8String);
    Tank tank(d,lib,s);
    fprintf(stderr,"%s, %u cells, %u grains, %d cycles, dt %.9g, tank buffers %.1f MiB\n",
        d.name.UTF8String,s.side*s.side/4*s.side,s.count(),s.cycles,s.box.w,tank.buffers()/1048576.);
    fprintf(stderr,"pressure cycles %d initial, %d max, abs %.8g m/s, rel %.8g, volume %.8g, output CFL %.8g\n",
        std::max(s.cycles,s.initialCycles),s.maxCycles,s.absLimit,s.relLimit,s.volumeLimit,limit);
    puts("step,gpu_ms,water_m3,kinetic_J,div_L2,relative_div,max_div,max_face,wet_face,cfl,mean_body,max_body,max_specific_L,pairs,walls,overlap_m,floor_J,impulse_Ns,flags,substeps,max_input_cfl,round_bound_J,rejected,max_over,max_under,peak_div,extra_cycles,cut_trials,cut_used,min_step_s,max_step_s,imbalance,projection_fraction");
    std::vector<double> ms;
    auto start=std::chrono::steady_clock::now();
    Advance advance(s.box.w,limit);
    uint64_t observed=0;
    Interval stats;
    for(int tick=0;tick<steps;++tick)@autoreleasepool{
        int i=tick+1;
        auto current=advance(tank,q);
        stats.include(current);
        observed+=current.collisions;
        if(i>std::min(steps-1,10))ms.push_back(current.gpu);
        if(i==1||i%interval==0||i==steps){
            Reading r;r.get(tank);
            r.depth=stats.peak;r.parts=stats.parts;r.maxInput=stats.maxInput;r.skipped=stats.rejected;
            r.over=stats.over;r.under=stats.under;r.div=stats.div;
            r.row(i,current.gpu,stats);stats={};
            if(r.errors)throw std::runtime_error("Step failed a numerical check");
        }
    }
    fprintf(stderr,"%llu contacts sampled over all rigid substeps\n",(unsigned long long)observed);
    std::sort(ms.begin(),ms.end());
    fprintf(stderr,"%.3fs elapsed, GPU step median %.4f ms p95 %.4f ms (%zu samples)\n",
        std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count(),
        ms[ms.size()/2],ms[ms.size()*95/100],ms.size());
    return 0;
}
}
int main(int argc,char** argv)try{
    @autoreleasepool{return run(argc,argv);}
}catch(const std::exception& e){
    fprintf(stderr,"transport: %s\n",e.what());
    return 1;
}
