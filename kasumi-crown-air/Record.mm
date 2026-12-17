#include "Scene.hpp"
#include <fstream>
#include <iostream>
int main(int argc,char**argv) {
  @autoreleasepool { try {
    if(argc<7){std::cerr<<"record width height from to stride out.csv [film=.18] [speed=3.65] [detail=1] [bounces=6]\n";return 2;}
    int w=atoi(argv[1]),h=atoi(argv[2]),start=atoi(argv[3]),end=atoi(argv[4]),stride=atoi(argv[5]);
    ks::require(w>0&&h>0&&start>=0&&end>=start&&stride>=0,"invalid render settings");
    ks::Scene s(@"build/Crystal.metallib",argc>8?atof(argv[8]):3.65,argc>7?atof(argv[7]):.18);
    if(argc>9)s.detail=atoi(argv[9]);if(argc>10)s.bounces=atoi(argv[10]);
    fprintf(stderr,"%s  %dx%d  t0=%.3f  We=%.2f\n",s.device.name.UTF8String,w,h,s.flow.time,s.flow.we);
    MTLTextureDescriptor *td=[MTLTextureDescriptor texture2DDescriptorWithPixelFormat:MTLPixelFormatBGRA8Unorm width:w height:h mipmapped:NO];
    td.usage=MTLTextureUsageShaderWrite;td.storageMode=MTLStorageModeShared;
    id<MTLTexture> dst=[s.device newTextureWithDescriptor:td];
    FILE*f=fopen(argv[6],"w");ks::require(f&&dst,"output");
    fprintf(f,"frame,time_ms,fluid_ms,gpu_ms,wall_ms,substeps,it,true_rel,max_div,volume,offset_sum_cells,volume_before_shift_sum,rimR,rimH,rings,decorative_drops,gas_steps,applied_steps,applied_nNs\n");
    std::vector<unsigned char> pix(size_t(w)*h*4);
    if(const char *warm=std::getenv("CROWN_INIT")){
        FILE *log=fopen(warm,"w");ks::require(log,"init log");fprintf(log,"step,gpu_ms,wall_ms\n");
        for(int i=0;i<3;i++){
            double t=CACurrentMediaTime();
            auto cb=[s.queue commandBuffer];s.encode(cb,dst);[cb commit];[cb waitUntilCompleted];
            ks::require(cb.status==MTLCommandBufferStatusCompleted,"initial command");
            fprintf(log,"%d,%.5f,%.5f\n",i,(cb.GPUEndTime-cb.GPUStartTime)*1000,(CACurrentMediaTime()-t)*1000);
        }
        fclose(log);
    }
    for(int n=0;n<=end;n++)@autoreleasepool{
        double b=CACurrentMediaTime();s.tick();double c=CACurrentMediaTime();
        if(n<start)continue;
        auto cmd=[s.queue commandBuffer];s.encode(cmd,dst);[cmd commit];[cmd waitUntilCompleted];
        double d=CACurrentMediaTime();
        ks::require(cmd.status==MTLCommandBufferStatusCompleted,cmd.error?cmd.error.localizedDescription.UTF8String:"Metal failed");
        fprintf(f,"%d,%.7f,%.5f,%.5f,%.5f,%d,%d,%.6g,%.6g,%.9f,%.6g,%.7g,%.5f,%.5f,%zu,%zu,%d,%d,%.10g\n",n,
             1000*s.flow.time*s.flow.diameter/s.flow.speed,(c-b)*1000,(cmd.GPUEndTime-cmd.GPUStartTime)*1000,(d-b)*1000,
             s.flow.substeps,s.flow.it,s.flow.res,s.flow.maxdiv,s.flow.volume(),s.flow.volumeShift,s.flow.rawError,s.profile.r,s.profile.h,
             s.profile.rings.size(),s.detail?s.profile.drops.size():0,
             s.flow.cushion.gas->step,s.flow.cushion.loadedSteps,s.flow.cushion.impulseMapped*1e9);
        if(stride>0&&((n-start)%stride==0)){
            [dst getBytes:pix.data() bytesPerRow:w*4 fromRegion:MTLRegionMake2D(0,0,w,h) mipmapLevel:0];
            ks::require(fwrite(pix.data(),1,pix.size(),stdout)==pix.size(),"write pixels");
        }
    }
    fclose(f);return 0;
  }catch(const std::exception&e){fprintf(stderr,"%s\n",e.what());return 1;} }
}
