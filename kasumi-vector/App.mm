// KASUMI • native player. The color-managed film and vector controls are separate
// layers, so a scaled drawable does not change the resolution of the typography.
#import <Cocoa/Cocoa.h>
#import <MetalKit/MetalKit.h>
#include <algorithm>
#include <cmath>
#include <memory>
#include <stdexcept>
#include <vector>
#include "Render.hpp"
#include "Still.hpp"
#include "Chamber.hpp"
#include "SolidImport.hpp"

namespace {
NSString *local(NSString *key) {
    return key.length ? [NSBundle.mainBundle localizedStringForKey:key value:key table:nil] : @"";
}
double now() { return NSProcessInfo.processInfo.systemUptime; }
NSColor *ink(CGFloat alpha=1) { return [NSColor colorWithSRGBRed:.964 green:.956 blue:.922 alpha:alpha]; }
NSColor *copper(CGFloat alpha=1) { return [NSColor colorWithSRGBRed:1 green:.69 blue:.40 alpha:alpha]; }
NSColor *night(CGFloat alpha=1) { return [NSColor colorWithSRGBRed:.019 green:.035 blue:.043 alpha:alpha]; }

void rounded(NSRect rect, CGFloat radius, NSColor *fill) {
    [fill setFill];
    [[NSBezierPath bezierPathWithRoundedRect:rect xRadius:radius yRadius:radius] fill];
}
void label(NSString *text, NSPoint center, NSFont *font, NSColor *color, CGFloat tracking=0) {
    NSDictionary *style=@{NSFontAttributeName:font, NSForegroundColorAttributeName:color,
                          NSKernAttributeName:@(tracking)};
    NSSize size=[text sizeWithAttributes:style];
    [text drawAtPoint:NSMakePoint(round(center.x-size.width/2),round(center.y-size.height/2))
       withAttributes:style];
}

NSImage *symbol(NSString *name, CGFloat size, NSColor *tint) {
    NSImage *shape=[NSImage imageWithSystemSymbolName:name accessibilityDescription:nil];
    auto config=[NSImageSymbolConfiguration configurationWithPointSize:size weight:NSFontWeightMedium];
    if (@available(macOS 12.0,*)) {
        auto palette=[NSImageSymbolConfiguration configurationWithPaletteColors:@[tint]];
        config=[config configurationByApplyingConfiguration:palette];
    }
    return [shape imageWithSymbolConfiguration:config];
}
void drawSymbol(NSImage *image, NSPoint center) {
    auto size=image.size;
    NSRect rect=NSMakeRect(round(center.x-size.width/2),round(center.y-size.height/2),size.width,size.height);
    [image drawInRect:rect fromRect:NSZeroRect operation:NSCompositingOperationSourceOver
             fraction:1 respectFlipped:YES hints:nil];
}

NSMenuItem *command(NSMenu *menu, NSString *title, id receiver, SEL action, NSString *key,
                    NSEventModifierFlags modifiers=0) {
    auto item=[menu addItemWithTitle:local(title) action:action keyEquivalent:key];
    item.keyEquivalentModifierMask=modifiers;
    item.target=receiver;
    return item;
}
void reportFailure(NSString *details) {
    auto alert=[NSAlert new];
    alert.messageText=local(@"Kasumi couldn’t render the chamber.");
    alert.informativeText=details ? details : local(@"Metal could not start.");
    [alert addButtonWithTitle:local(@"Quit")];
    [alert runModal];
    [NSApp terminate:nil];
}
}

// Pass unclaimed gestures on both the film and its margins to the player.
@interface KAFilm : MTKView
@end
@implementation KAFilm
- (NSView *)hitTest:(NSPoint)point { return nil; }
@end

@interface KABand : NSView
@property BOOL top, fullscreen;
@property CGFloat leftRule, rightRule;
@property(copy) NSString *hint;
@end

@implementation KABand
- (NSView *)hitTest:(NSPoint)point {
    if (_top || self.alphaValue<.2) return nil;
    NSView *target=[super hitTest:point];
    return target==self ? nil : target;
}
- (void)drawRect:(NSRect)dirty {
    const CGFloat h=NSHeight(self.bounds), w=NSWidth(self.bounds);
    auto shade=[[NSGradient alloc] initWithStartingColor:night(_top ? .48 : .82)
                                             endingColor:night(0)];
    [shade drawFromPoint:NSMakePoint(0,_top?h:0) toPoint:NSMakePoint(0,_top?0:h) options:0];
    if (_top) {
        // Three asymmetric rising lines. Keep the title clear of window buttons.
        CGFloat x=_fullscreen ? 28 : 99, y=h-(_fullscreen ? 29 : 22);
        [copper() setStroke];
        for (int i=0; i<3; ++i) {
            CGFloat left=x+(2-i)*2, right=x+23-i*2, base=y-7+i*4.1;
            auto path=[NSBezierPath bezierPath];
            [path moveToPoint:NSMakePoint(left,base)];
            [path curveToPoint:NSMakePoint(right,base+6)
                 controlPoint1:NSMakePoint(left+11,base-1)
                 controlPoint2:NSMakePoint(right-11,base+7)];
            path.lineWidth=1.4;
            path.lineCapStyle=NSLineCapStyleRound;
            [path stroke];
        }
        label(@"KASUMI",NSMakePoint(x+74,y),[NSFont systemFontOfSize:12 weight:NSFontWeightSemibold],ink(.96),3.95);
    } else {
        for (auto x : {_leftRule,_rightRule}) rounded(NSMakeRect(x,26,1,18),.5,ink(.2));
        if (_hint.length) {
            // Center the hint in the gap between the transport and the heater.
            label(_hint, NSMakePoint(w*.5+38,35),[NSFont systemFontOfSize:12 weight:NSFontWeightRegular],ink(.69),.12);
        }
    }
}
@end

@interface KAButton : NSButton
@property BOOL primary, accented;
- (void)configure:(NSString *)glyph text:(NSString *)caption help:(NSString *)help;
@end

@implementation KAButton {
    NSTrackingArea *_area;
    NSString *_glyph;
    BOOL _hover;
}
- (void)configure:(NSString *)glyph text:(NSString *)caption help:(NSString *)help {
    _glyph=glyph;
    self.title=local(caption);
    self.toolTip=local(help);
    [self setAccessibilityLabel:local(help)];
    self.needsDisplay=YES;
}
- (void)updateTrackingAreas {
    if (_area) [self removeTrackingArea:_area];
    _area=[[NSTrackingArea alloc] initWithRect:NSZeroRect
        options:NSTrackingMouseEnteredAndExited|NSTrackingActiveInKeyWindow|NSTrackingInVisibleRect
        owner:self userInfo:nil];
    [self addTrackingArea:_area];
    [super updateTrackingAreas];
}
- (void)mouseEntered:(NSEvent *)event { _hover=YES; self.needsDisplay=YES; }
- (void)mouseExited:(NSEvent *)event { _hover=NO; self.needsDisplay=YES; }
- (void)drawRect:(NSRect)dirty {
    const CGFloat x=NSMidX(self.bounds),y=NSMidY(self.bounds);
    const bool down=self.isHighlighted;
    NSColor *color=!self.enabled?ink(.28):_primary?night():(_accented?copper():ink(down?.68:(_hover?1:.90)));
    if (_primary) {
        const CGFloat r=down?15:16;
        rounded(NSMakeRect(x-r,y-r,2*r,2*r),r,_hover?copper():ink(.96));
    } else if (_hover || down) {
        rounded(NSInsetRect(self.bounds,2,3),10,ink(down?.19:.1));
    }
    auto icon=symbol(_glyph,_primary?13:15,color);
    if (self.title.length) {
        auto font=[NSFont systemFontOfSize:13 weight:NSFontWeightMedium];
        CGFloat textWidth=[self.title sizeWithAttributes:@{NSFontAttributeName:font}].width;
        drawSymbol(icon,NSMakePoint(x-(textWidth+7)/2,y));
        label(self.title,NSMakePoint(x+(icon.size.width+7)/2,y),font,color);
    } else {
        drawSymbol(icon,NSMakePoint(x+([_glyph isEqualToString:@"play.fill"]?1:0),y));
    }
}
@end

// Keep the native slider's keyboard and accessibility behavior. Handle pointer
// events one at a time so the scene continues to animate during a drag.
@interface KAHeat : NSSlider
@end
@implementation KAHeat
- (void)drawRect:(NSRect)dirty {
    const CGFloat w=NSWidth(self.bounds), mid=NSMidY(self.bounds);
    const CGFloat extent=w-42, value=self.doubleValue/self.maxValue;
    drawSymbol(symbol(@"flame.fill",14,copper(.65+.35*value)),NSMakePoint(10,mid));
    rounded(NSMakeRect(31,mid-1.5,extent,3),1.5,ink(.24));
    if (value>0) rounded(NSMakeRect(31,mid-1.5,extent*value,3),1.5,copper(.96));
    CGFloat cx=31+extent*value;
    rounded(NSMakeRect(cx-8,mid-8,16,16),8,copper(.13));
    rounded(NSMakeRect(cx-5.5,mid-5.5,11,11),5.5,ink());
}
- (void)moveThumb:(NSEvent *)event {
    NSPoint p=[self convertPoint:event.locationInWindow fromView:nil];
    self.doubleValue=self.maxValue*std::clamp((p.x-31)/(NSWidth(self.bounds)-42),0.,1.);
    self.needsDisplay=YES;
    [self sendAction:self.action to:self.target];
}
- (void)mouseDown:(NSEvent *)event { [self moveThumb:event]; }
- (void)mouseDragged:(NSEvent *)event { [self moveThumb:event]; }
@end

#include "ObjectPanel.inc"

@interface KAPlayer : NSView <MTKViewDelegate, NSMenuItemValidation, NSDraggingDestination>
- (void)startObjects;
- (void)openURL:(NSURL *)url;
- (void)checkObjects;
- (void)installMenus;
- (void)selfCheck;
- (void)shutdown;
@end

@implementation KAPlayer {
    std::unique_ptr<Scene> _scene;
    KAFilm *_film;
    KABand *_top, *_bottom;
    KAButton *_play, *_replay, *_burst, *_mode, *_hide, *_full, *_tour, *_quality, *_save;
    KAHeat *_heat;
    KAButton *_objects;
    KAControls *_editor;
    EditSession _ed;
    NSTextField *_clock,*_performance;
    double _startTime,_lastTime,_firstSubmitted;
    bool _started;
    unsigned _intervals;
    NSTrackingArea *_movement;
    double _lastFrame, _lastInput;
    bool _visible,_orbit,_moved,_fullscreen,_failed,_pausedImage;
    CGSize _lastSize;
    float _lastYaw,_lastZoom,_lastPitch;
    int _lastQuality;
    NSPoint _down;
    float _startX, _startZ, _startYaw, _startPitch;
    NSInteger _tenths;
}

- (KAButton *)button:(NSString *)glyph text:(NSString *)text help:(NSString *)help action:(SEL)action {
    KAButton *button=[[KAButton alloc] initWithFrame:NSZeroRect];
    button.bordered=NO;
    [button setButtonType:NSButtonTypeMomentaryChange];
    button.target=self;
    button.action=action;
    button.wantsLayer=YES;
    [button configure:glyph text:text help:help];
    [_bottom addSubview:button];
    return button;
}
- (instancetype)initWithFrame:(NSRect)frame {
    if (!(self=[super initWithFrame:frame])) return nil;
    self.wantsLayer=YES;
    id<MTLDevice> device=MTLCreateSystemDefaultDevice();
    if (!device) throw std::runtime_error("Kasumi needs a GPU that supports Metal.");
    const bool dual=[NSBundle.mainBundle.bundleIdentifier isEqualToString:@"local.kasumi.dual"];
    _scene=std::make_unique<Scene>(device,NSBundle.mainBundle.resourcePath,128,160,
                                    dual?Pressure::Dual:Pressure::Lift,false,-.5f);
    _scene->quality=7;
    _film=[[KAFilm alloc] initWithFrame:self.bounds device:device];
    _film.framebufferOnly=NO;
    _film.colorPixelFormat=MTLPixelFormatBGRA8Unorm;
    _film.autoResizeDrawable=NO;
    _film.preferredFramesPerSecond=60;
    CGColorSpaceRef space=CGColorSpaceCreateWithName(kCGColorSpaceSRGB);
    _film.colorspace=space;
    CGColorSpaceRelease(space);
    [self addSubview:_film];

    _top=[[KABand alloc] initWithFrame:NSZeroRect]; _top.top=YES;
    _bottom=[[KABand alloc] initWithFrame:NSZeroRect];
    for (KABand *band in @[_top,_bottom]) {
        band.wantsLayer=YES;
        [self addSubview:band];
    }
    _clock=[NSTextField labelWithString:@""];
    _clock.font=[NSFont monospacedDigitSystemFontOfSize:12 weight:NSFontWeightMedium];
    _clock.alignment=NSTextAlignmentRight;
    _clock.textColor=ink(.78);
    _clock.wantsLayer=YES;
    [_top addSubview:_clock];
    _performance=[NSTextField labelWithString:@""];
    _performance.font=[NSFont monospacedDigitSystemFontOfSize:11 weight:NSFontWeightMedium];
    _performance.alignment=NSTextAlignmentCenter;
    _performance.textColor=ink(.76);
    _performance.wantsLayer=YES;
    [_top addSubview:_performance];
    _tenths=-1;
    _play=[self button:@"pause.fill" text:@"" help:@"Pause  ·  Space" action:@selector(play:)];
    _play.primary=YES;
    _replay=[self button:@"arrow.counterclockwise" text:@"" help:@"Restart  ·  R" action:@selector(restart:)];
    _burst=[self button:@"wind" text:@"Burst" help:@"Release a puff of smoke  ·  B" action:@selector(burst:)];
    _tour=[self button:@"film" text:@"" help:@"20-second camera move  ·  D" action:@selector(tour:)];
    _quality=[self button:@"sparkles" text:@"" help:@"Fine optics  ·  Q" action:@selector(fine:)];
    _save=[self button:@"camera" text:@"" help:@"Save an 8K still  ·  ⌘S" action:@selector(photograph:)];
    _mode=[self button:@"wand.and.stars" text:@"Auto" help:@"Switch to manual control  ·  A" action:@selector(mode:)];
    _objects=[self button:@"cube" text:@"Objects" help:@"Object inspector  ·  O" action:@selector(objects:)];
    [self registerForDraggedTypes:@[NSPasteboardTypeFileURL]];
    _heat=[[KAHeat alloc] initWithFrame:NSMakeRect(0,0,160,36)];
    _heat.minValue=0;
    _heat.maxValue=1.5;
    _heat.doubleValue=_scene->heat;
    _heat.target=self;
    _heat.action=@selector(changeHeat:);
    _heat.toolTip=local(@"Heater power  ·  Drag to take control");
    [_heat setAccessibilityLabel:local(@"Heater power")];
    _heat.wantsLayer=YES;
    [_bottom addSubview:_heat];
    _hide=[self button:@"eye.slash" text:@"" help:@"Hide controls  ·  H" action:@selector(hud:)];
    _full=[self button:@"arrow.up.left.and.arrow.down.right" text:@"" help:@"Full screen  ·  F" action:@selector(fullscreen:)];
    [self updateButtons];
    _visible=true;
    _lastInput=now();
    _film.delegate=self;
    return self;
}

- (BOOL)acceptsFirstResponder { return YES; }
- (void)resizeSurface {
    NSSize span=[self convertRectToBacking:_film.frame].size;
    if (span.width<1 || span.height<1) return;
    CGFloat scale=std::min({1.,3840./span.width,2160./span.height});
    CGSize size=CGSizeMake(round(span.width*scale),round(span.height*scale));
    if (!CGSizeEqualToSize(size,_film.drawableSize)){
        _film.drawableSize=size;
        [self resetRate];
    }
}
- (void)viewDidChangeBackingProperties {
    [super viewDidChangeBackingProperties];
    [self resizeSurface];
}
- (void)viewDidMoveToWindow {
    [super viewDidMoveToWindow];
    self.needsLayout=YES;
}
- (void)layout {
    [super layout];
    CGFloat w=NSWidth(self.bounds),h=NSHeight(self.bounds);
    CGFloat panel=_ed.open?dockWidth+16:0;
    _film.frame=NSMakeRect(0,0,w-panel,h);
    if(_ed.open){
        _editor->dock.frame=NSMakeRect(w-dockWidth-12,67,dockWidth,h-109);
        _editor->scroll.frame=NSMakeRect(0,41,dockWidth,h-150);
    }
    [self resizeSurface];
    _top.frame=NSMakeRect(0,h-93,w,93);
    _bottom.frame=NSMakeRect(0,0,w,106);
    _clock.frame=NSMakeRect(w-152,93-(_fullscreen?29:22)-8,122,16);
    _performance.frame=NSMakeRect(round(w/2)-140,93-(_fullscreen?29:22)-8,280,16);
    _play.frame=NSMakeRect(24,15,40,40);
    _replay.frame=NSMakeRect(72,15,40,40);
    _tour.frame=NSMakeRect(120,15,40,40);
    _bottom.leftRule=172;
    _burst.frame=NSMakeRect(184,15,90,40);
    _quality.frame=NSMakeRect(278,15,40,40);
    _save.frame=NSMakeRect(326,15,40,40);
    bool compact=w<920;
    _save.hidden=w<855;
    _objects.frame=NSMakeRect(_save.hidden?325:373,15,compact?40:111,40);
    [_objects configure:@"cube" text:compact?@"":@"Objects" help:@"Object inspector  ·  O"];
    if(w<808){
        _burst.frame=NSMakeRect(184,15,40,40);
        _quality.frame=NSMakeRect(231,15,40,40);
        _objects.frame=NSMakeRect(278,15,40,40);
    }
    [_burst configure:@"wind" text:w<808?@"":@"Burst" help:@"Release a puff of smoke  ·  B"];
    _mode.frame=NSMakeRect(w-406,15,104,40);
    _heat.frame=NSMakeRect(w-293,17,154,36);
    _bottom.rightRule=w-126;
    _hide.frame=NSMakeRect(w-114,15,40,40);
    _full.frame=NSMakeRect(w-68,15,40,40);
    _bottom.hint=_ed.open?(w>=1180?local(@"Shift-drag for depth     ·     ⌥ Drag to orbit"):@""):local(w>=1440?@"Drag to move heat     ·     ⌥ Drag to orbit     ·     Scroll to zoom":
                  w>=1320?@"Drag to move heat     ·     ⌥ Drag to orbit":@"");
    _top.needsDisplay=_bottom.needsDisplay=YES;
}

- (void)updateButtons {
    bool paused=_scene->paused,automatic=_scene->automatic;
    [_play configure:paused?@"play.fill":@"pause.fill" text:@"" help:paused?@"Resume  ·  Space":@"Pause  ·  Space"];
    [_mode configure:automatic?@"wand.and.stars":@"hand.draw" text:automatic?@"Auto":@"Manual"
                help:automatic?@"Switch to manual control  ·  A":@"Resume automatic motion  ·  A"];
    _mode.accented=automatic;
    _tour.accented=_scene->liveCamera;
    _quality.accented=_scene->quality==4;
    [_quality configure:@"sparkles" text:@"" help:_quality.accented?@"Live optics  ·  Q":@"Fine optics  ·  Q"];
    [_tour configure:@"film" text:@"" help:_scene->liveCamera?@"Stop camera  ·  D":@"20-second camera move  ·  D"];
    [_full configure:_fullscreen?@"arrow.down.right.and.arrow.up.left":@"arrow.up.left.and.arrow.down.right"
                text:@"" help:_fullscreen?@"Exit full screen  ·  F":@"Full screen  ·  F"];
}
- (void)resetRate {
    _startTime=_lastTime=0; _intervals=0;
    auto size=_film.drawableSize;
    _performance.stringValue=[NSString stringWithFormat:@"%.0f × %.0f",size.width,size.height];
}
// While the window is joining the compositor, keep rendering the opening
// state until its first positive presentation notice. Do not block AppKit.
- (float)animationDelta:(double)elapsed at:(double)time {
    if(!_firstSubmitted)_firstSubmitted=time;
    if(!_started && time-_firstSubmitted<.5)return 0.f;
    // Avoid accumulating pressure work faster than the drawable can be shown.
    if(solid::active(_scene->bodies()))elapsed=std::min(elapsed,1./60.);
    return float(elapsed);
}
- (void)displayed:(double)t {
    if(!_scene || _scene->paused || t<=_lastTime)return;
    _started=true;
    if(!_startTime||t-_lastTime>.5){
        [self resetRate];
        _startTime=_lastTime=t;
        _intervals=0;
        return;
    }
    _lastTime=t;
    ++_intervals;
    double duration=t-_startTime;
    if(duration>=1.){
        auto size=_film.drawableSize;
        _performance.stringValue=[NSString stringWithFormat:@"%.0f × %.0f   ·   %.1f fps",
            size.width,size.height,_intervals/duration];
        _intervals=0;_startTime=t;
    }
}
- (void)mtkView:(MTKView *)view drawableSizeWillChange:(CGSize)size {}
- (void)drawInMTKView:(MTKView *)view {
    if (!_scene || _failed) return;
    if (!self.window || !(self.window.occlusionState & NSWindowOcclusionStateVisible)) {
        _lastFrame=0;
        _pausedImage=false;
        return;
    }
    @autoreleasepool {
        double t=now(), elapsed=_lastFrame ? std::clamp(t-_lastFrame,0.,.10) : 0;
        try {
            // Avoid repeating the same expensive rays while inspecting a still.
            if(!_scene->paused || !_pausedImage || _lastQuality!=_scene->quality ||
               _lastPitch!=_scene->pitch || _lastYaw!=_scene->yaw || _lastZoom!=_scene->zoom ||
               !CGSizeEqualToSize(_lastSize,view.drawableSize)){
                auto drawable=view.currentDrawable;
                if (!drawable || !drawable.texture) return;
                __weak KAPlayer *owner=self;
                [drawable addPresentedHandler:^(id<MTLDrawable> d){
                    double when=d.presentedTime;
                    if(when>0)dispatch_async(dispatch_get_main_queue(),^{[owner displayed:when];});
                }];
                _scene->update([self animationDelta:elapsed at:t]);
                _scene->draw(drawable.texture,drawable);
                _lastPitch=_scene->pitch; _lastYaw=_scene->yaw; _lastZoom=_scene->zoom;
                _lastQuality=_scene->quality; _lastSize=view.drawableSize;
                _pausedImage=_scene->paused;
            }
            _lastFrame=t; // Only consume elapsed time after a successful draw or pause.
            if (_tour.accented!=_scene->liveCamera) [self updateButtons];
        } catch (const std::exception &ex) {
            _failed=true;
            _film.paused=YES;
            NSString *details=[NSString stringWithUTF8String:ex.what()];
            dispatch_async(dispatch_get_main_queue(),^{ reportFailure(details); });
            return;
        }
        bool full=self.window.styleMask & NSWindowStyleMaskFullScreen;
        if (full!=_fullscreen) {
            _fullscreen=_top.fullscreen=full;
            self.needsLayout=YES;
            [self updateButtons];
        }
        if (!_ed.open && _visible && t-_lastInput>4.3 && !NSWorkspace.sharedWorkspace.isVoiceOverEnabled &&
            !NSEvent.pressedMouseButtons) {
            NSPoint p=[self convertPoint:self.window.mouseLocationOutsideOfEventStream fromView:nil];
            if ([_bottom hitTest:p]==nil) _visible=false;
        }
        CGFloat target=_visible?1:0;
        if (_bottom.alphaValue!=target) {
            CGFloat speed=NSWorkspace.sharedWorkspace.accessibilityDisplayShouldReduceMotion?
                1:std::max(.01,elapsed*(_visible?8.:3.));
            CGFloat a=std::clamp(target,_bottom.alphaValue-speed,_bottom.alphaValue+speed);
            _top.alphaValue=_bottom.alphaValue=a;
        }
        if (_bottom.alphaValue>0) {
            NSInteger tick=(NSInteger)std::floor(_scene->time()*10);
            if (_tenths!=tick) {
                _tenths=tick;
                _clock.stringValue=[NSString stringWithFormat:@"%02ld:%02ld.%ld",
                                     (long)tick/600,(long)(tick/10)%60,(long)tick%10];
            }
            if (std::abs(_heat.floatValue-_scene->heat)>.002f) {
                _heat.floatValue=_scene->heat;
                _heat.needsDisplay=YES;
            }
        }
    }
}
- (void)shutdown {
    _film.paused=YES;
    _film.delegate=nil;
    if (!_scene) return;
    try { _scene->sync(); }
    catch (const std::exception &error) { NSLog(@"Metal completion failed: %s",error.what()); }
    _scene.reset();
}

- (void)wake {
    _visible=true;
    _lastInput=now();
}
- (void)play:(id)sender {
    _pausedImage=false;
    _scene->paused=!_scene->paused;
    [self resetRate];
    [self updateButtons];
    [self wake];
}
- (void)restart:(id)sender {
    _scene->reset();
    _lastFrame=0;
    [self updateButtons];
    [self wake];
}
- (void)burst:(id)sender {
    _scene->pulse();
    [self updateButtons];
    [self wake];
}
- (void)tour:(id)sender {
    _pausedImage=false;
    if (_scene->liveCamera) _scene->stopCamera();
    else _scene->cameraPass();
    [self updateButtons];
    [self wake];
}
- (void)mode:(id)sender {
    _scene->automatic=!_scene->automatic;
    [self updateButtons];
    [self wake];
}
- (void)manual {
    if (_scene->automatic) { _scene->automatic=false; [self updateButtons]; }
    [self wake];
}
- (void)changeHeat:(id)sender {
    [self manual];
    _scene->heat=_heat.floatValue;
}
- (void)camera:(id)sender {
    _pausedImage=false;
    _scene->stopCamera();
    _scene->yaw=.18f; _scene->pitch=.14f; _scene->zoom=1.f;
    [self updateButtons];
    [self wake];
}
- (void)fullscreen:(id)sender {
    [self.window toggleFullScreen:nil];
    [self wake];
}
- (void)fine:(id)sender {
    _scene->quality=_scene->quality==4 ? 7 : 4;
    [self resetRate];
    [self resizeSurface];
    [self updateButtons];
    [self wake];
}
- (void)photograph:(id)sender {
    if (!_scene || !self.window || self.window.attachedSheet) return;
    bool paused=_scene->paused;
    _scene->paused=true;
    [self updateButtons];
    NSSavePanel *panel=NSSavePanel.savePanel;
    panel.allowedContentTypes=@[UTTypePNG];
    panel.nameFieldStringValue=[NSBundle.mainBundle.bundleIdentifier isEqualToString:@"local.kasumi.dual"] ? @"Kasumi-Dual-8K.png" : @"Kasumi-Vector-8K.png";
    [panel beginSheetModalForWindow:self.window completionHandler:^(NSModalResponse result){
        if(!self->_scene)return;
        if(result==NSModalResponseOK) {
            @autoreleasepool {
                NSError *err=nil;
                try {
                    auto data=prismPNG(*self->_scene,self->_film.device);
                    [data writeToURL:panel.URL options:NSDataWritingAtomic error:&err];
                } catch (const std::exception& failure) {
                    err=[NSError errorWithDomain:@"local.kasumi.vector" code:1
                          userInfo:@{NSLocalizedDescriptionKey:[NSString stringWithUTF8String:failure.what()]}];
                }
                if(err)[NSApp presentError:err];
            }
        }
        self->_scene->paused=paused;
        self->_lastFrame=0;
        [self updateButtons]; [self wake];
    }];
}
#include "ObjectEdit.inc"

- (void)hud:(id)sender {
    if(_ed.open)[self inspect:NO];
    _visible=!_visible;
    _lastInput=now();
}
- (void)updateTrackingAreas {
    if (_movement) [self removeTrackingArea:_movement];
    _movement=[[NSTrackingArea alloc] initWithRect:NSZeroRect
        options:NSTrackingMouseMoved|NSTrackingActiveInKeyWindow|NSTrackingInVisibleRect
        owner:self userInfo:nil];
    [self addTrackingArea:_movement];
    [super updateTrackingAreas];
}
- (void)mouseMoved:(NSEvent *)event {
    if (_visible || now()-_lastInput>.35) [self wake];
}
- (void)mouseDown:(NSEvent *)event {
    if (event.locationInWindow.y>NSHeight(self.bounds)-37 && !_fullscreen) {
        _moved=true; // A window move must never release a puff on mouse-up.
        [self.window performWindowDragWithEvent:event];
        return;
    }
    [self.window makeFirstResponder:self];
    [self wake];
    _orbit=event.type==NSEventTypeRightMouseDown || (event.modifierFlags & NSEventModifierFlagOption);
    _moved=false;
    _down=event.locationInWindow;
    try{
        if([self pickAt:[self convertPoint:_down fromView:nil] flags:event.modifierFlags])return;
    }catch(const std::exception& failure){
        _moved=true;
        [self fileError:[NSString stringWithUTF8String:failure.what()]];
        return;
    }
    _startX=_scene->x; _startZ=_scene->z;
    _startYaw=_scene->yaw; _startPitch=_scene->pitch;
}
- (void)mouseDragged:(NSEvent *)event {
    float dx=event.locationInWindow.x-_down.x, dy=event.locationInWindow.y-_down.y;
    if (!_moved && std::hypot(dx,dy)<2.5f) return;
    _moved=true;
    [self wake];
    if(_ed.drag){[self moveFocus:dx y:dy];return;}
    float width=NSWidth(_film.bounds), height=NSHeight(_film.bounds);
    if (_orbit) {
        _pausedImage=false;
        _scene->stopCamera();
        _scene->yaw=std::clamp(_startYaw-2.1f*dx/width,-.62f,.62f);
        _scene->pitch=std::clamp(_startPitch-.80f*dy/height,.03f,.42f);
    } else {
        [self manual];
        float scale=1.5f/(.63f*width*_scene->zoom);
        float c=std::cos(_scene->yaw),s=std::sin(_scene->yaw);
        _scene->x=std::clamp(_startX+scale*(c*dx-s*dy),-.57f,.57f);
        _scene->z=std::clamp(_startZ-scale*(s*dx+c*dy),-.21f,.21f);
    }
}
- (void)mouseUp:(NSEvent *)event {
    if(_ed.drag){_ed.drag=false;return;}
    if (!_orbit && !_moved) [self burst:nil];
}
- (void)rightMouseDown:(NSEvent *)event { [self mouseDown:event]; }
- (void)rightMouseDragged:(NSEvent *)event { [self mouseDragged:event]; }
- (void)scrollWheel:(NSEvent *)event {
    _pausedImage=false;
    _scene->stopCamera();
    float scale=event.hasPreciseScrollingDeltas?.0024f:.047f;
    _scene->zoom=std::clamp(_scene->zoom*std::exp(float(event.scrollingDeltaY)*scale),.80f,1.65f);
    [self wake];
}
- (void)magnifyWithEvent:(NSEvent *)event {
    _pausedImage=false;
    _scene->stopCamera();
    _scene->zoom=std::clamp(_scene->zoom*(1.f+float(event.magnification)),.80f,1.65f);
    [self wake];
}
- (void)keyDown:(NSEvent *)event {
    NSString *key=event.charactersIgnoringModifiers.lowercaseString;
    if (key.length==1 && !(event.modifierFlags & (NSEventModifierFlagControl|NSEventModifierFlagCommand))) {
        float step=event.modifierFlags & NSEventModifierFlagShift ? .055f : .022f;
        switch ([key characterAtIndex:0]) {
            case NSLeftArrowFunctionKey:  [self manual]; _scene->x=std::max(-.57f,_scene->x-step); return;
            case NSRightArrowFunctionKey: [self manual]; _scene->x=std::min( .57f,_scene->x+step); return;
            case NSUpArrowFunctionKey:    [self manual]; _scene->z=std::max(-.21f,_scene->z-step); return;
            case NSDownArrowFunctionKey:  [self manual]; _scene->z=std::min( .21f,_scene->z+step); return;
            case '-': [self manual]; _scene->heat=std::max(0.f,_scene->heat-.05f); return;
            case '=': case '+': [self manual]; _scene->heat=std::min(1.5f,_scene->heat+.05f); return;
            case ' ': [self play:nil]; return;
            case 'r': [self restart:nil]; return;
            case 'b': [self burst:nil]; return;
            case 'h': [self hud:nil]; return;
            case 'a': [self mode:nil]; return;
            case 'c': [self camera:nil]; return;
            case 'd': [self tour:nil]; return;
            case 'q': [self fine:nil]; return;
            case 'o': [self objects:nil]; return;
            case '.': [self stepOnce:nil];return;
            case NSDeleteCharacter: case NSDeleteFunctionKey: case NSBackspaceCharacter:
                if(_ed.open)[self removeObject:nil];
                return;
            case 27: if(_ed.open){[self inspect:NO];return;}break;
            case 'f': [self fullscreen:nil]; return;
        }
    }
    [super keyDown:event];
}
- (BOOL)validateMenuItem:(NSMenuItem *)item {
    if (!_scene) return NO;
    if(item.action==@selector(objects:))item.state=_ed.open?NSControlStateValueOn:NSControlStateValueOff;
    if(item.action==@selector(undoObjects:))return !_ed.undo.empty();
    if(item.action==@selector(redoObjects:))return !_ed.redo.empty();
    if(item.action==@selector(copyObject:))return _ed.open && [self hasFocus] && _scene->bodies().size()<solid::capacity;
    if(item.action==@selector(openObjectFile:))return !_ed.importing;
    if(item.action==@selector(importObject:))return !_ed.importing && _scene->bodies().size()<solid::capacity;
    if (item.action==@selector(play:)) item.title=local(_scene->paused ? @"Resume" : @"Pause");
    if (item.action==@selector(mode:)) item.state=_scene->automatic ? NSControlStateValueOn : NSControlStateValueOff;
    if (item.action==@selector(fine:)) item.state=_scene->quality==4 ? NSControlStateValueOn : NSControlStateValueOff;
    if (item.action==@selector(tour:)) item.title=local(_scene->liveCamera ? @"Stop Camera Move" : @"20-Second Camera Move");
    if (item.action==@selector(hud:)) item.title=local(_visible ? @"Hide Controls" : @"Show Controls");
    if (item.action==@selector(fullscreen:)) item.title=local(_fullscreen ? @"Exit Full Screen" : @"Enter Full Screen");
    return YES;
}
- (void)installMenus {
    auto bar=[NSMenu new];
    auto submenu=^(NSString *name){
        auto item=[bar addItemWithTitle:local(name) action:nil keyEquivalent:@""];
        item.submenu=[[NSMenu alloc] initWithTitle:local(name)];
        return item.submenu;
    };
    auto app=submenu(@"Kasumi"), sim=submenu(@"Chamber"), objects=submenu(@"Objects"), view=submenu(@"View");
    command(app,@"About Kasumi",NSApp,@selector(orderFrontStandardAboutPanel:),@"");
    [app addItem:NSMenuItem.separatorItem];
    command(app,@"Hide Kasumi",NSApp,@selector(hide:),@"h",NSEventModifierFlagCommand);
    command(app,@"Quit Kasumi",NSApp,@selector(terminate:),@"q",NSEventModifierFlagCommand);
    command(sim,@"Pause",self,@selector(play:),@" ");
    command(sim,@"Advance One Tick",self,@selector(stepOnce:),@".");
    command(sim,@"Restart",self,@selector(restart:),@"r");
    command(sim,@"Burst",self,@selector(burst:),@"b");
    [sim addItem:NSMenuItem.separatorItem];
    command(sim,@"Automatic Heater",self,@selector(mode:),@"a");
    command(objects,@"Object Inspector",self,@selector(objects:),@"o");
    command(objects,@"Open Layout or Model…",self,@selector(openObjectFile:),@"o",NSEventModifierFlagCommand);
    command(objects,@"Import Model…",self,@selector(importObject:),@"i",NSEventModifierFlagCommand);
    command(objects,@"Save Layout…",self,@selector(saveObjects:),@"s",NSEventModifierFlagShift|NSEventModifierFlagCommand);
    [objects addItem:NSMenuItem.separatorItem];
    command(objects,@"Undo Edit",self,@selector(undoObjects:),@"z",NSEventModifierFlagCommand);
    command(objects,@"Redo Edit",self,@selector(redoObjects:),@"z",NSEventModifierFlagCommand|NSEventModifierFlagShift);
    command(objects,@"Duplicate",self,@selector(copyObject:),@"d",NSEventModifierFlagCommand);
    [objects addItem:NSMenuItem.separatorItem];
    command(objects,@"Cut",nil,@selector(cut:),@"x",NSEventModifierFlagCommand);
    command(objects,@"Copy",nil,@selector(copy:),@"c",NSEventModifierFlagCommand);
    command(objects,@"Paste",nil,@selector(paste:),@"v",NSEventModifierFlagCommand);
    command(objects,@"Select All",nil,@selector(selectAll:),@"a",NSEventModifierFlagCommand);
    command(view,@"20-Second Camera Move",self,@selector(tour:),@"d");
    command(view,@"Reset Camera",self,@selector(camera:),@"c");
    command(view,@"Fine Optics",self,@selector(fine:),@"q");
    command(view,@"Save 8K Still…",self,@selector(photograph:),@"s",NSEventModifierFlagCommand);
    command(view,@"Hide Controls",self,@selector(hud:),@"h");
    command(view,@"Enter Full Screen",self,@selector(fullscreen:),@"f");
    [view addItem:NSMenuItem.separatorItem];
    command(view,@"Minimize",self.window,@selector(performMiniaturize:),@"m",NSEventModifierFlagCommand);
    command(view,@"Close",self.window,@selector(performClose:),@"w",NSEventModifierFlagCommand);
    NSApp.mainMenu=bar;
}
#include "AppCheck.inc"
#include "ObjectCheck.inc"
@end

@interface KAApp : NSObject <NSApplicationDelegate>
@end
@implementation KAApp {
    NSWindow *_window;
    KAPlayer *_player;
}
- (void)applicationDidFinishLaunching:(NSNotification *)note {
    NSRect area=NSScreen.mainScreen.visibleFrame;
    CGFloat width=floor(std::min({1360.,NSWidth(area)*.94,NSHeight(area)*.94*16./9.}));
    NSRect frame=NSMakeRect(0,0,width,round(width*9./16.));
    _window=[[NSWindow alloc] initWithContentRect:frame
        styleMask:NSWindowStyleMaskTitled|NSWindowStyleMaskClosable|NSWindowStyleMaskMiniaturizable|
            NSWindowStyleMaskResizable|NSWindowStyleMaskFullSizeContentView
        backing:NSBackingStoreBuffered defer:NO];
    _window.title=[NSBundle.mainBundle objectForInfoDictionaryKey:@"CFBundleDisplayName"] ?: @"Kasumi Vector";
    _window.titlebarAppearsTransparent=YES;
    _window.titleVisibility=NSWindowTitleHidden;
    _window.releasedWhenClosed=NO;
    _window.acceptsMouseMovedEvents=YES;
    _window.appearance=[NSAppearance appearanceNamed:NSAppearanceNameDarkAqua];
    _window.collectionBehavior=NSWindowCollectionBehaviorFullScreenPrimary;
    _window.backgroundColor=night();
    _window.contentMinSize=NSMakeSize(760,428);
    try {
        _player=[[KAPlayer alloc] initWithFrame:frame];
    } catch (const std::exception &error) {
        reportFailure([NSString stringWithUTF8String:error.what()]);
        return;
    }
    _window.contentView=_player;
    [_player installMenus];
    if([NSBundle.mainBundle.bundleIdentifier isEqualToString:@"local.kasumi.objects"]) [_player startObjects];
    else if(!NSWorkspace.sharedWorkspace.accessibilityDisplayShouldReduceMotion)[_player tour:nil];
    [_window center];
    [_window makeKeyAndOrderFront:nil];
    [_window makeFirstResponder:_player];
    if (@available(macOS 14.0,*)) [NSApp activate];
    else [NSApp activateIgnoringOtherApps:YES];
}
- (BOOL)applicationShouldTerminateAfterLastWindowClosed:(NSApplication *)sender { return YES; }
- (void)applicationWillTerminate:(NSNotification *)note { [_player shutdown]; }
@end

int main() {
    @autoreleasepool {
        NSApplication *application=[NSApplication sharedApplication];
        bool objects=[NSProcessInfo.processInfo.arguments containsObject:@"--check-objects"];
        if (objects || [NSProcessInfo.processInfo.arguments containsObject:@"--check"]) {
            [application setActivationPolicy:NSApplicationActivationPolicyProhibited];
            try {
                KAPlayer *player=[[KAPlayer alloc] initWithFrame:NSMakeRect(0,0,1360,765)];
                if(objects)[player checkObjects];else [player selfCheck];
                [player shutdown];
                return 0;
            } catch (const std::exception &error) {
                fprintf(stderr,"Kasumi self-check: %s\n",error.what());
                return 1;
            }
        }
        [application setActivationPolicy:NSApplicationActivationPolicyRegular];
        __attribute__((objc_precise_lifetime)) KAApp *delegate=[KAApp new];
        application.delegate=delegate;
        [application run];
    }
    return 0;
}
