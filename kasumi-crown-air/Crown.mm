#import <Cocoa/Cocoa.h>
#import <MetalKit/MetalKit.h>
#include "Scene.hpp"
#include <memory>

static NSString *shader(){return [NSBundle.mainBundle pathForResource:@"Crystal" ofType:@"metallib"];}
struct Show {
    ks::Scene scene;
    int frame=-1;
    bool hold=false;
    explicit Show(NSString *file):scene(file){}
    void again(double depth=0){
        if(depth>0)scene.flow.film=depth;
        scene.reset();frame=-1;hold=false;
    }
    void advance(){
        if(frame==299)again();
        scene.tick();frame++;
    }
    void orbit(float dx,float dy){
        scene.yaw+=dx*.005f;
        scene.tilt=std::clamp(scene.tilt+dy*.004f,.125f,1.235f);
    }
    void gasMode(){
        using Mode=film::Bridge::Mode;
        auto& m=scene.flow.cushion.mode;
        m=m==Mode::compressible?Mode::constant:m==Mode::constant?Mode::unloaded:Mode::compressible;
        again();
    }
    void home(){scene.yaw=.045;scene.tilt=.251;scene.zoom=1;}
    void adjust(float dy){scene.zoom=std::clamp(scene.zoom*std::exp(dy),.75f,2.15f);}
};
static void errorBox(const char* message){
    auto alert=[NSAlert new];
    alert.messageText=@"KASUMI Crown Air";
    alert.informativeText=[NSString stringWithUTF8String:message];
    [alert runModal];
}
@interface CrownView:MTKView<MTKViewDelegate>
@end
@implementation CrownView {
    std::unique_ptr<Show> _show;
    int _warm;
    BOOL _moved;
    BOOL _dirty;
}
-(instancetype)initWithFrame:(NSRect)frame {
    if(!(self=[super initWithFrame:frame device:MTLCreateSystemDefaultDevice()]))return nil;
    _show=std::make_unique<Show>(shader());
    self.colorPixelFormat=MTLPixelFormatBGRA8Unorm;
    self.framebufferOnly=NO;
    self.autoResizeDrawable=NO;
    self.preferredFramesPerSecond=60;
    self.delegate=self;
    self.paused=NO;
    self.autoresizingMask=NSViewWidthSizable|NSViewHeightSizable;
    return self;
}
-(BOOL)acceptsFirstResponder {return YES;}
-(void)resizeSurface {
    NSRect b=[self convertRectToBacking:self.bounds];double h=MAX(1,b.size.height),w=MAX(1,b.size.width);
    double scale=std::min({1.,3840./w,2160./h});
    CGSize size=CGSizeMake(MAX(2,round(w*scale)),MAX(2,round(h*scale)));
    if(!CGSizeEqualToSize(self.drawableSize,size)) self.drawableSize=size;
    _dirty=YES;
}
-(void)viewDidMoveToWindow{[super viewDidMoveToWindow];[self resizeSurface];}
-(void)viewDidChangeBackingProperties{[super viewDidChangeBackingProperties];[self resizeSurface];}
-(void)setFrameSize:(NSSize)size{[super setFrameSize:size];[self resizeSurface];}
-(void)mtkView:(MTKView*)v drawableSizeWillChange:(CGSize)size{(void)v;(void)size;_dirty=YES;}
-(void)updateTitle {
    const auto& f=_show->scene.flow;
    auto& b=f.cushion;
    using Mode=film::Bridge::Mode;
    NSString* mode=b.mode==Mode::compressible?@"圧縮性空気":b.mode==Mode::constant?@"密度一定":@"空気圧なし";
    NSString* gas=mode;
    if(b.gas&&b.transferred==b.bins)
        gas=[NSString stringWithFormat:@"%@  着水前 ＋%.1f kPa",mode,(b.gas->Q[0]*film::gasR-film::patm)/1000];
    self.window.title=[NSString stringWithFormat:@"CROWN AIR   /   %@    ·    %@    ·    %.2f mm    ·    %+.3f ms    %@",gas,
        _show->scene.detail?@"飛沫演出あり":@"軸対称計算",f.film*3.0,f.time*1000*f.diameter/f.speed,_show->hold?@"停止中":@""];
}
-(void)drawInMTKView:(MTKView*)view {
    if(!_show||!self.window||(_show->hold&&!_dirty))return;
    @autoreleasepool{try{
        auto draw=view.currentDrawable;if(!draw)return;
        if(_warm<3)_warm++;else if(!_show->hold)_show->advance();
        auto cb=[_show->scene.queue commandBuffer];_show->scene.encode(cb,draw.texture);
        [cb presentDrawable:draw];[cb commit];[cb waitUntilCompleted];
        ks::require(cb.status==MTLCommandBufferStatusCompleted,cb.error?cb.error.localizedDescription.UTF8String:"Metal error");
        if(_dirty||_show->frame%6==0||_show->frame==299)[self updateTitle];
        _dirty=NO;
    }catch(const std::exception&err){self.paused=YES;errorBox(err.what());}}
}
-(void)menuAction:(NSMenuItem*)item { [self control:item.tag]; }
-(void)control:(NSInteger)tag {
    if(!_show)return;
    switch(tag){
        case 0:_show->again();break;
        case 1:_show->hold=!_show->hold;break;
        case 2:_show->scene.detail=!_show->scene.detail;break;
        case 3:_show->advance();_show->hold=true;break;
        case 4:_show->home();break;
        case 5:_show->again(.16);break;
        case 6:_show->again(.18);break;
        case 7:_show->again(.2);break;
        case 8:[self.window toggleFullScreen:nil];break;
        case 9:_show->adjust(.1);break;
        case 10:_show->adjust(-.1);break;
        case 11:_show->gasMode();break;
    }
    _dirty=YES;
}
-(void)keyDown:(NSEvent*)e {
    NSString *s=e.charactersIgnoringModifiers.lowercaseString;
    if(!s.length)return;
    switch([s characterAtIndex:0]){
        case 'r':[self control:0];break;
        case ' ':[self control:1];break;
        case 'g':[self control:11];break;
        case 'a':[self control:2];break;
        case NSRightArrowFunctionKey:[self control:3];break;
        case '0':[self control:4];break;
        case '1':[self control:5];break;
        case '2':[self control:6];break;
        case '3':[self control:7];break;
        case 'f':[self control:8];break;
        case '+':case '=':[self control:9];break;
        case '-':[self control:10];break;
        default:[super keyDown:e];
    }
}
-(void)mouseDown:(NSEvent*)e{(void)e;_moved=NO;}
-(void)mouseDragged:(NSEvent*)e{_moved=YES;_show->orbit(e.deltaX,e.deltaY);_dirty=YES;}
-(void)mouseUp:(NSEvent*)e{(void)e;if(!_moved)[self control:0];}
-(void)scrollWheel:(NSEvent*)e{_show->adjust(e.scrollingDeltaY*(e.hasPreciseScrollingDeltas?.004f:.035f));_dirty=YES;}
@end
@interface CrownDelegate:NSObject<NSApplicationDelegate>
@property(strong) NSWindow *window;
@end
@implementation CrownDelegate
-(void)applicationDidFinishLaunching:(NSNotification*)n{
    (void)n;
    try{
        NSRect bounds=NSScreen.mainScreen.visibleFrame;
        double width=MIN(1536.,MIN(bounds.size.height*1.47,bounds.size.width*.9));
        auto rect=NSMakeRect(0,0,width,width*9/16);
        _window=[[NSWindow alloc] initWithContentRect:rect styleMask:NSWindowStyleMaskTitled|NSWindowStyleMaskResizable|NSWindowStyleMaskClosable|NSWindowStyleMaskMiniaturizable backing:NSBackingStoreBuffered defer:NO];
        _window.title=@"KASUMI   /   CROWN";
        _window.releasedWhenClosed=NO;_window.contentMinSize=NSMakeSize(640,360);
        _window.collectionBehavior=NSWindowCollectionBehaviorFullScreenPrimary;
        CrownView* view=[[CrownView alloc] initWithFrame:rect];
        _window.contentView=view;
        auto main=[NSMenu new];auto item=[main addItemWithTitle:@"Crown" action:nil keyEquivalent:@""];
        NSMenu *app=[[NSMenu alloc] initWithTitle:@"Crown"];item.submenu=app;
        [app addItemWithTitle:@"KASUMI Crown Air を終了" action:@selector(terminate:) keyEquivalent:@"q"];
        auto group=[main addItemWithTitle:@"水滴" action:nil keyEquivalent:@""];
        auto controls=[[NSMenu alloc] initWithTitle:@"水滴"];group.submenu=controls;
        NSArray *titles=@[@"もう一滴落とす    R",@"一時停止・再開    Space",@"軸対称計算・演出を切り替え    A",@"1 コマ進める    →",@"視点を戻す    0",
          @"水膜    0.48 mm    1",@"水膜    0.54 mm    2",@"水膜    0.60 mm    3",@"フルスクリーン    F",@"拡大    +",@"縮小    −",@"空気の条件を変えて再計算    G"];
        for(NSUInteger i=0;i<titles.count;i++){
            if(i==4||i==5||i==8||i==11)[controls addItem:[NSMenuItem separatorItem]];
            auto m=[controls addItemWithTitle:titles[i] action:@selector(menuAction:) keyEquivalent:@""];
            m.target=view;m.tag=i;
        }
        NSApp.mainMenu=main;
        [_window center];[_window makeKeyAndOrderFront:nil];[_window makeFirstResponder:view];[NSApp activate];
    }catch(const std::exception&e){errorBox(e.what());[NSApp terminate:nil];}
}
-(BOOL)applicationShouldTerminateAfterLastWindowClosed:(NSApplication*)app{(void)app;return YES;}
@end
static int selfcheck(){
    Show s(shader());
    auto td=[MTLTextureDescriptor texture2DDescriptorWithPixelFormat:MTLPixelFormatBGRA8Unorm width:640 height:360 mipmapped:NO];
    td.storageMode=MTLStorageModeShared;td.usage=MTLTextureUsageShaderWrite;
    auto tex=[s.scene.device newTextureWithDescriptor:td];
    std::vector<unsigned char> out(640*360*4);
    auto render=[&](){
        auto cb=[s.scene.queue commandBuffer];s.scene.encode(cb,tex);[cb commit];[cb waitUntilCompleted];
        ks::require(cb.status==MTLCommandBufferStatusCompleted,"GPU command");
        [tex getBytes:out.data() bytesPerRow:640*4 fromRegion:MTLRegionMake2D(0,0,640,360) mipmapLevel:0];
        uint64_t z=0;
        for(size_t i=0;i<out.size();i+=4)z+=out[i+1];
        ks::require(z>640*360*5&&z<640*360*245,"bad luminance");return z;
    };
    auto begin=render();
    for(double h:{.16,.18,.20}){
        s.again(h);ks::require(render()!=0,"reset");
        double peak=0,dv=0;
        for(int i=0;i<300;i++){
            s.advance();peak=std::max(peak,s.scene.flow.res);
            dv=std::max(dv,std::abs(s.scene.flow.volume()/s.scene.flow.volume0-1));
            if(i%30==0)render();
        }
        ks::require(s.scene.flow.cushion.loadedSteps==2 && s.scene.flow.cushion.impulseMapped>0,"gas impulse");
        auto a=render();s.scene.detail=false;auto b=render();
        ks::require(a!=b&&peak<1e-5&&dv<1e-5&&s.scene.profile.h>1,"simulation");
        s.orbit(30,60);s.adjust(.1);ks::require(b!=render(),"camera");s.home();s.scene.detail=true;
        printf("film/D %.2f t %.4f peak_res %.7g max_vol_drift %.6g R %.5f H %.5f mm\n",h,s.scene.flow.time,peak,dv,3*s.scene.profile.r,3*s.scene.profile.h);
        s.advance();ks::require(s.frame==0,"loop");
    }
    s.again(.18);ks::require(begin==render(),"reset mismatch");
    for(int k=0;k<3;k++){
        s.gasMode();for(int j=0;j<55;j++)s.advance();
        ks::require(render()!=0,"gas mode frame");
        ks::require((s.scene.flow.cushion.loadedSteps==2)==(k!=1),"gas selection");
    }
    s.again(.18);ks::require(begin==render(),"mode reset");
    puts("PASS");return 0;
}
int main(int argc,char**argv){
    @autoreleasepool{
        if(argc==2&&std::string(argv[1])=="--self-test"){
            try{return selfcheck();}catch(const std::exception& e){fprintf(stderr,"%s\n",e.what());return 1;}
        }
        auto app=[NSApplication sharedApplication];
        [app setActivationPolicy:NSApplicationActivationPolicyRegular];
        __attribute__((objc_precise_lifetime)) CrownDelegate* owner=[CrownDelegate new];
        app.delegate=owner;[app run];
    }return 0;
}
