// Display pacing probe for the live renderer. No screen capture, video or readback.
#include "Render.hpp"
#import <Cocoa/Cocoa.h>
#import <MetalKit/MetalKit.h>
#import <QuartzCore/QuartzCore.h>
#include <algorithm>
#include <charconv>
#include <cmath>
#include <cstdio>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
constexpr int width=3840,height=2160,hz=60;
constexpr double budget=1000./hz;
struct Options {
    int grid=128,tracer=0,quality=5,frames=1200;
    std::string mode="film",solver="live";
    float detail=0;
    bool show=false,sparse=false,hold=false;
};
struct Frame {
    double start=0,acquired=0,returned=0,sim=0,presented=-1;
};
int integer(const std::string& value){
    int n=0;
    auto end=value.data()+value.size();
    auto result=std::from_chars(value.data(),end,n);
    if(result.ec!=std::errc{}||result.ptr!=end)throw std::invalid_argument("Expected an integer");
    return n;
}
Options options(int argc,const char** argv){
    Options o;
    for(int i=1;i<argc;i++){
        std::string name=argv[i];
        if(name=="--sparse"){o.sparse=true;continue;}
        if(name=="--hold"){o.hold=true;continue;}
        if(name=="--show"){o.show=true;continue;}
        if(++i==argc)throw std::invalid_argument("Missing argument for "+name);
        if(name=="--grid")o.grid=integer(argv[i]);
        else if(name=="--detail")o.detail=std::stof(argv[i]);
        else if(name=="--solver")o.solver=argv[i];
        else if(name=="--tracer")o.tracer=integer(argv[i]);
        else if(name=="--quality")o.quality=integer(argv[i]);
        else if(name=="--frames")o.frames=integer(argv[i]);
        else if(name=="--mode")o.mode=argv[i];
        else throw std::invalid_argument("Unrecognized option "+name);
    }
    if(o.frames<2||o.frames>3600||o.quality<1||o.quality>7||!(o.detail>=0&&o.detail<=1)||
       (o.mode!="film"&&o.mode!="tour"&&o.mode!="interactive"))
        throw std::invalid_argument("Use --frames 2..3600 --quality 1..7 --mode film|tour|interactive");
    return o;
}
NSScreen* findScreen(){
    for(NSScreen* screen in NSScreen.screens){
        auto idNumber=[screen.deviceDescription[@"NSScreenNumber"] unsignedIntValue];
        auto mode=CGDisplayCopyDisplayMode(idNumber);
        if(!mode)continue;
        double refresh=CGDisplayModeGetRefreshRate(mode);
        auto w=CGDisplayModeGetPixelWidth(mode),h=CGDisplayModeGetPixelHeight(mode);
        CGDisplayModeRelease(mode);
        NSSize size=[screen convertRectToBacking:screen.frame].size;
        if(w!=width||h!=height||size.width!=width||size.height!=height||
           CGDisplayIsAsleep(idNumber))continue;
        std::fprintf(stderr,"Display %s, mode %zux%zu, nominal %.4f Hz (0 = unknown), "
                     "backing %.0fx%.0f, requested %d Hz\n",
                     screen.localizedName.UTF8String,w,h,refresh,size.width,size.height,hz);
        return screen;
    }
    throw std::runtime_error("No awake 3840x2160 screen with 1:1 backing. No display measurement.");
}
void distribution(const char* name,std::vector<double>& samples){
    if(samples.empty())return;
    std::sort(samples.begin(),samples.end());
    auto q=[&](double p){return samples[std::size_t(std::ceil(p*samples.size()))-1];};
    std::fprintf(stderr,"%s (ms) n=%zu p50=%.4f p95=%.4f p99=%.4f max=%.4f\n",
                 name,samples.size(),q(.5),q(.95),q(.99),samples.back());
}
int report(const std::vector<Frame>& rows,int submitted,int unavailable,const std::string& error){
    std::vector<double> cpu,intervals;
    int zero=0,missing=0,invalid=0,delivered=0,over=0,longGaps=0;
    double first=0,last=0;
    std::puts("frame,sim_s,draw_start_s,drawable_acquired_s,draw_return_s,drawable_wait_ms,"
              "cpu_draw_ms,status,presented_s,interval_ms,start_to_present_ms");
    for(int i=0;i<submitted;i++){
        const auto& f=rows[i];
        cpu.push_back((f.returned-f.start)*1000.);
        std::printf("%d,%.9f,%.9f,%.9f,%.9f,%.6f,%.6f,",i,f.sim,f.start,f.acquired,
                    f.returned,1000.*(f.acquired-f.start),cpu.back());
        double t=f.presented;
        if(t<0){missing++;std::puts("missing,,,");continue;}
        if(t==0){zero++;std::puts("skipped,0,,");continue;}
        if(!std::isfinite(t)||t<=last){invalid++;std::printf("invalid,%.9f,,\n",t);continue;}
        std::printf("presented,%.9f,",t);
        if(!delivered)first=t;
        else {
            double dt=1000.*(t-last);
            intervals.push_back(dt);
            over+=dt>budget;
            longGaps+=dt>1.5*budget;
            std::printf("%.6f",dt);
        }
        std::printf(",%.6f\n",1000.*(t-f.start));
        delivered++;last=t;
    }
    std::fprintf(stderr,"requested=%zu submitted=%d presented=%d skipped=%d missing=%d "
                 "invalid=%d no_drawable=%d over_16.667ms=%d over_25ms=%d\n",
                 rows.size(),submitted,delivered,zero,missing,invalid,unavailable,over,longGaps);
    distribution("CPU draw including drawable wait",cpu);
    distribution("Presentation interval",intervals);
    bool complete=error.empty()&&submitted==int(rows.size())&&!missing&&!invalid;
    if(!error.empty())std::fprintf(stderr,"Stopped: %s\n",error.c_str());
    if(complete&&delivered>=2){
        std::fprintf(stderr,"Observed cadence %.6f fps across %d intervals (%.9f s)\n",
                     (delivered-1)/(last-first),delivered-1,last-first);
    }else std::fprintf(stderr,"Insufficient presentation evidence. FPS unavailable.\n");
    if(std::fflush(stdout)!=0||std::ferror(stdout)){std::perror("CSV");return 1;}
    // Exit status checks completeness only. A valid trace may still miss the 60 Hz target.
    return complete&&delivered==submitted?0:1;
}
}

@interface DisplayProbe : NSObject<NSApplicationDelegate,MTKViewDelegate> {
    Options _options;
    std::unique_ptr<Scene> _scene;
    std::vector<Frame> _rows;
    NSPanel* _window;
    MTKView* _view;
    NSTimer* _timer;
    int _submitted,_callbacks,_unavailable;
    double _started,_lastDraw,_lastVisible;
    std::string _error;
    bool _finished,_ready;
    int _opening; double _firstSubmitted;
}
-(void)prepare:(const Options&)options;
-(int)results;
@end

@implementation DisplayProbe
-(void)prepare:(const Options&)options {
    _options=options;
    _rows.resize(options.frames);
    auto device=MTLCreateSystemDefaultDevice();
    if(!device)throw std::runtime_error("No Metal device");
    auto path=NSBundle.mainBundle.executableURL.URLByDeletingLastPathComponent.path;
    _scene=std::make_unique<Scene>(device,path,options.grid,options.tracer,parsePressure(options.solver),false,options.sparse?-options.detail:options.detail);
    _scene->quality=options.quality;
    _scene->cinema=options.mode=="film";
    if(options.mode=="tour")_scene->cameraPass();
    _scene->sync();
    auto screen=findScreen();
    _window=[[NSPanel alloc] initWithContentRect:screen.frame
        styleMask:NSWindowStyleMaskBorderless|NSWindowStyleMaskNonactivatingPanel
        backing:NSBackingStoreBuffered defer:NO];
    _window.releasedWhenClosed=NO;
    _window.ignoresMouseEvents=YES;
    _window.hidesOnDeactivate=NO;
    _window.animationBehavior=NSWindowAnimationBehaviorNone;
    _window.level=NSNormalWindowLevel;
    _window.collectionBehavior=NSWindowCollectionBehaviorTransient;
    _view=[[MTKView alloc] initWithFrame:_window.contentView.bounds device:device];
    _view.paused=YES;
    _view.framebufferOnly=NO;
    _view.colorPixelFormat=MTLPixelFormatBGRA8Unorm;
    _view.autoResizeDrawable=NO;
    _view.preferredFramesPerSecond=hz;
    _view.colorspace=NSColorSpace.sRGBColorSpace.CGColorSpace;
    _window.contentView=_view;
    [_window setFrame:screen.frame display:NO];
    _view.drawableSize=CGSizeMake(width,height);
    CAMetalLayer* layer=(CAMetalLayer*)_view.layer;
    layer.displaySyncEnabled=YES;
    layer.allowsNextDrawableTimeout=YES;
    _view.delegate=self;
    std::fprintf(stderr,"%s, %s, solver=%s detail=%.3g grid=%d tracer=%d quality=%d frames=%d, fixed simulation dt=1/%d s. "
                 "Ctrl-C in terminal to abort.\n",
                 device.name.UTF8String,options.mode.c_str(),options.solver.c_str(),options.sparse?-options.detail:options.detail,options.grid,options.tracer,options.quality,options.frames,hz);
}
-(void)applicationDidFinishLaunching:(NSNotification*)notification {
    auto workstation=NSWorkspace.sharedWorkspace.notificationCenter;
    for(NSString* name in @[NSWorkspaceScreensDidSleepNotification,NSWorkspaceSessionDidResignActiveNotification])
        [workstation addObserver:self selector:@selector(interrupted:) name:name object:nil];
    [NSNotificationCenter.defaultCenter addObserver:self selector:@selector(interrupted:)
        name:NSApplicationDidChangeScreenParametersNotification object:nil];
    _started=_lastDraw=_lastVisible=CACurrentMediaTime();
    _timer=[NSTimer scheduledTimerWithTimeInterval:.1 target:self selector:@selector(check:)
        userInfo:nil repeats:YES];
    [_window orderFrontRegardless];
    // Let WindowServer attach the layer before the first submission. Every
    // submitted frame, including frame 0, stays in the presentation log.
    dispatch_after(dispatch_time(DISPATCH_TIME_NOW,200*NSEC_PER_MSEC),dispatch_get_main_queue(),^{
        if(!self->_finished)self->_view.paused=NO;
    });
}
-(void)finish:(const char*)reason {
    if(_finished)return;
    _finished=true;
    if(reason)_error=reason;
    [_timer invalidate];
    _view.paused=YES;
    _view.delegate=nil;
    [_window orderOut:nil];
    [NSApp stop:nil];
    // Wake the event loop even if the user has not generated an input event.
    [NSApp postEvent:[NSEvent otherEventWithType:NSEventTypeApplicationDefined location:NSZeroPoint
        modifierFlags:0 timestamp:0 windowNumber:0 context:nil subtype:0 data1:0 data2:0] atStart:NO];
}
-(void)interrupted:(NSNotification*)notification {
    [self finish:"Display configuration or active session changed"];
}
-(void)check:(NSTimer*)timer {
    double now=CACurrentMediaTime();
    if(now-_started>10.+3.*_options.frames/hz)[self finish:"Presentation deadline expired"];
    else if(now-_started>2&&!(_window.occlusionState&NSWindowOcclusionStateVisible))
        [self finish:"Window is not visible"];
    else if(now-_lastVisible>5)[self finish:"No positive presentedTime for 5 s"];
    else if(now-_lastDraw>5)[self finish:"Drawable or callback timeout"];
}
-(void)mtkView:(MTKView*)view drawableSizeWillChange:(CGSize)size {}
-(void)drawInMTKView:(MTKView*)view {
    if(_finished||_submitted==_options.frames)return;
    @autoreleasepool {
        const int i=_submitted;
        Frame& f=_rows[i];
        f.start=CACurrentMediaTime();
        auto drawable=view.currentDrawable;
        f.acquired=CACurrentMediaTime();
        if(!drawable){_unavailable++;return;}
        NSSize size=[view convertRectToBacking:view.bounds].size;
        if(drawable.texture.width!=width||drawable.texture.height!=height||
           size.width!=width||size.height!=height){
            [self finish:"4K drawable/backing mismatch"];return;
        }
        // As in KAPlayer::animationDelta, submit the static opening while the
        // layer attaches. Retain every submission in stderr, including skips.
        if(!_firstSubmitted)_firstSubmitted=f.start;
        if(_options.hold&&!_ready&&f.start-_firstSubmitted<.5){
            int index=_opening++;
            const double sent=f.start;
            [drawable addPresentedHandler:^(id<MTLDrawable> d){
                double stamp=d.presentedTime;
                dispatch_async(dispatch_get_main_queue(),^{
                    fprintf(stderr,"opening=%d sim=2.5 start=%.9f presented=%.9f\n",index,sent,stamp);
                    if(stamp>0){self->_ready=true; self->_lastVisible=CACurrentMediaTime();}
                });
            }];
            try {
                _scene->draw(drawable.texture,drawable);
                _lastDraw=CACurrentMediaTime();
            }catch(const std::exception& e){[self finish:e.what()];}
            return;
        }
        [drawable addPresentedHandler:^(id<MTLDrawable> d){
            const double t=d.presentedTime;
            // Preserve submission order in the CSV regardless of callback delivery order.
            dispatch_async(dispatch_get_main_queue(),^{
                if(self->_finished)return;
                self->_rows[i].presented=t;
                if(t>0)self->_lastVisible=CACurrentMediaTime();
                if(++self->_callbacks==self->_options.frames)[self finish:nullptr];
            });
        }];
        try {
            if(i)_scene->update(1.f/hz);
            _scene->draw(drawable.texture,drawable);
            _lastDraw=f.returned=CACurrentMediaTime();
            f.sim=_scene->time();
            if(++_submitted==_options.frames)view.paused=YES;
        }catch(const std::exception& e){[self finish:e.what()];}
    }
}
-(int)results {
    try {_scene->sync();}
    catch(const std::exception& e){_error=e.what();}
    if(_options.hold)fprintf(stderr,"opening submissions=%d ack=%d\n",_opening,_ready);
    return report(_rows,_submitted,_unavailable,_error);
}
@end

int main(int argc,const char** argv)try { @autoreleasepool {
    auto o=options(argc,argv);
    if(!o.show){
        std::fprintf(stderr,"No window or display measurement without --show. Usage: %s --show "
                     "[--hold --solver dual --sparse --detail 0.5 --grid 128 --tracer 160 --quality 7 --frames 1200 --mode film|tour|interactive]\n",argv[0]);
        return 2;
    }
    [NSApplication sharedApplication];
    [NSApp setActivationPolicy:NSApplicationActivationPolicyAccessory];
    DisplayProbe* probe=[DisplayProbe new];
    [probe prepare:o];
    NSApp.delegate=probe;
    [NSApp run];
    return [probe results];
}}catch(const std::exception& e){
    std::fprintf(stderr,"present: %s\n",e.what());return 1;
}
