// Run the signed application with --check to exercise the shipped resources,
// input handlers and Metal pipeline in a detached view. No window is created.
- (void)selfCheck {
    [self layout];
    printf("AppKit labels: %s / %s\n",_burst.title.UTF8String,_mode.title.UTF8String);
    auto require=[](bool ok,const char* message) {
        if(!ok)throw std::runtime_error(message);
    };
    Scene& scene=*_scene;
    require([self animationDelta:1./60 at:50.]==0.f,"opening frame not held");
    [self displayed:0];
    require([self animationDelta:1./60 at:50.03]==0.f,"skipped initial drawable");
    require([self animationDelta:1./60 at:50.6]>0.f,"display callback fallback");
    [self displayed:50.64];
    require([self animationDelta:1./60 at:50.67]>0.f,"first presentation notice");
    for(int i=1;i<=60;++i)[self displayed:50.64+i/60.];
    require([_performance.stringValue containsString:@"60.0 fps"],"displayed rate");
    [self resetRate];
    auto key=[&](NSString *text) {
        [self keyDown:[NSEvent keyEventWithType:NSEventTypeKeyDown location:NSZeroPoint
            modifierFlags:0 timestamp:0 windowNumber:0 context:nil characters:text
            charactersIgnoringModifiers:text isARepeat:NO keyCode:0]];
    };
    auto mouse=[](NSEventType type,float x,float y,NSEventModifierFlags flags=0) {
        return [NSEvent mouseEventWithType:type location:NSMakePoint(x,y) modifierFlags:flags
            timestamp:0 windowNumber:0 context:nil eventNumber:1 clickCount:1 pressure:.5];
    };
    require(_film.device!=nil && !(_film.framebufferOnly) && scene.automatic && !scene.paused,"initial setup");
    require([self hitTest:NSMakePoint(137,35)]==_tour && [self hitTest:NSMakePoint(560,400)]==self,"hit test");
    auto desc=[MTLTextureDescriptor texture2DDescriptorWithPixelFormat:MTLPixelFormatBGRA8Unorm
        width:681 height:383 mipmapped:NO];
    desc.storageMode=MTLStorageModeShared;
    desc.usage=MTLTextureUsageShaderWrite|MTLTextureUsageShaderRead;
    id<MTLTexture> frame=[_film.device newTextureWithDescriptor:desc];
    require(frame!=nil,"offscreen texture");
    auto render=[&](){
        scene.draw(frame,nil);
        scene.sync();
        std::vector<uint32_t> pixels(frame.width*frame.height);
        [frame getBytes:pixels.data() bytesPerRow:frame.width*4
            fromRegion:MTLRegionMake2D(0,0,frame.width,frame.height) mipmapLevel:0];
        return pixels;
    };
    auto a=render();
    size_t amber=0,cyan=0;
    for(auto p:a) {
        int r=(p>>16)&255,g=(p>>8)&255,b=p&255;
        amber+=r>g+26 && r>b+95 && r>170;
        cyan+=b>r+27 && g>r && b>165;
        require((p>>24)==255,"invalid alpha");
    }
    require(amber>300 && cyan>300,"missing warm and cool layers");
    key(@" ");
    double t=scene.time();
    scene.update(.1f);
    require(scene.paused && render()==a && scene.time()==t,"paused frame changed");
    key(@"q");
    require(scene.quality==4 && _quality.accented && render()!=a && scene.time()==t,"fine optics mode");
    key(@"q");
    require(scene.quality==7 && !_quality.accented && render()==a,"live optics mode");
    @autoreleasepool {
        auto small=frame;
        auto d=[MTLTextureDescriptor texture2DDescriptorWithPixelFormat:MTLPixelFormatBGRA8Unorm
            width:3840 height:2160 mipmapped:NO];
        d.usage=desc.usage;
        d.storageMode=desc.storageMode;
        frame=[_film.device newTextureWithDescriptor:d];
        require(frame!=nil,"4K texture");
        float savedZoom=scene.zoom;
        scene.zoom=2.72f;
        auto macro=render();
        scene.zoom=1.f;
        require(render()!=macro,"wide view identical to macro");
        scene.zoom=2.72f;
        require(render()==macro && scene.time()==t,"previous view contaminated 4K macro");
        scene.zoom=savedZoom;
        frame=small;
        require(render()==a,"4K resize restore");
        printf("4K macro / wide / macro and odd-size resize verified.\n");
    }
    @autoreleasepool {
        NSData *photo=prismPNG(scene,_film.device);
        CGImageSourceRef src=CGImageSourceCreateWithData((__bridge CFDataRef)photo,nullptr);
        require(src!=nullptr,"PNG readback");
        CGImageRef im=CGImageSourceCreateImageAtIndex(src,0,nullptr);
        CFRelease(src);
        require(im!=nullptr,"PNG decode failed");
        printf("Still: %zu x %zu, %zu bits/channel, %zu bytes.\n",CGImageGetWidth(im),
               CGImageGetHeight(im),CGImageGetBitsPerComponent(im),size_t(photo.length));
        bool valid=CGImageGetWidth(im)==7680 && CGImageGetHeight(im)==4320 &&
                   CGImageGetBitsPerComponent(im)==16 && CGColorSpaceGetModel(CGImageGetColorSpace(im))==kCGColorSpaceModelRGB;
        CGImageRelease(im);
        require(valid && scene.quality==7 && scene.time()==t && render()==a,"8K PNG or restore after export");
    }
    [self rightMouseDown:mouse(NSEventTypeRightMouseDown,400,365)];
    [self rightMouseDragged:mouse(NSEventTypeRightMouseDragged,1010,141)];
    require(scene.yaw<0 && render()!=a && scene.time()==t,"orbit while paused");
    key(@"c");
    require(render()==a,"camera reset");
    auto scroll=CGEventCreateScrollWheelEvent(nil,kCGScrollEventUnitLine,1,3);
    if (!scroll)throw std::runtime_error("scroll event");
    [self scrollWheel:[NSEvent eventWithCGEvent:scroll]];
    CFRelease(scroll);
    require(scene.zoom>1.f && render()!=a,"zoom");
    key(@"c");
    key(@"b");
    scene.update(1.f/60.f);
    require(!scene.paused && render()!=a && scene.time()>t,"burst and resume");
    [self mouseDown:mouse(NSEventTypeLeftMouseDown,500,400)];
    [self mouseDragged:mouse(NSEventTypeLeftMouseDragged,1360,0)];
    [self mouseUp:mouse(NSEventTypeLeftMouseUp,1360,0)];
    require(!scene.automatic && scene.x==.57f && scene.z==.21f,"heater drag and clamp");
    [_heat mouseDown:mouse(NSEventTypeLeftMouseDown,1098,30)];
    [_heat mouseDragged:mouse(NSEventTypeLeftMouseDragged,1154,30)];
    require(scene.heat==.75f,"slider");
    scene.advance(100);
    require(render()!=a,"manual heater did not move");
    key(@"a");key(@"r");
    require(scene.time()==0 && scene.automatic && render()!=a,"restart");
    scene.advance(150);
    require(render()==a,"warm-up not reproducible");
    key(@"d");
    require(scene.liveCamera,"camera move");
    auto history=scene.pressureLog();
    require(!history.empty() && std::any_of(history.begin(),history.end(),[](const PressureSample &p){return p.corrections==1;}),
            "adjoint correction not active");
    for(auto r:history)
        require(r.passed && r.relative<=.001f && std::abs(r.projected)<=plumeTolerance,
                "pressure target failed");
    if([NSBundle.mainBundle.bundleIdentifier isEqualToString:@"local.kasumi.dual"]){
        require(std::any_of(history.begin(),history.end(),[](auto p){return p.fineProjected!=0;}),
                "fine observation not active");
        for(auto r:history)require(std::abs(r.fineProjected)<=plumeTolerance,"fine goal failed");
        printf("Dual correction verified for %zu pressure solves.\n",history.size());
    }
    scene.advance(600);
    require(render()!=a && scene.liveCamera,"mid camera move");
    scene.advance(600);
    render();
    require(!scene.liveCamera,"camera move did not finish");
    key(@"d");key(@"c");
    require(!scene.liveCamera,"camera reset did not cancel move");
    // Exercise the same drawable presentation branch as the interactive player.
    auto layer=(CAMetalLayer *)_film.layer;
    id<CAMetalDrawable> drawable=[layer nextDrawable];
    require(drawable!=nil,"no Metal layer drawable");
    scene.draw(drawable.texture,drawable);
    scene.sync();
    printf("%s, %zu amber / %zu cyan pixels. PASS: pause, orbit, zoom, input, restart, 20 s camera, Metal presentation.\n",
           _film.device.name.UTF8String,amber,cyan);
}
