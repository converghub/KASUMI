// Signed, detached AppKit test. Optional snapshots contain only this
// application's views and its own Metal texture, never a desktop capture.
- (void)previewObjects:(NSURL *)url {
    auto size=self.bounds.size;
    auto w=NSUInteger(NSWidth(_film.frame)),h=NSUInteger(NSHeight(_film.frame));
    auto desc=[MTLTextureDescriptor texture2DDescriptorWithPixelFormat:MTLPixelFormatBGRA8Unorm width:w height:h mipmapped:NO];
    desc.storageMode=MTLStorageModeShared;
    desc.usage=MTLTextureUsageShaderWrite|MTLTextureUsageShaderRead;
    id<MTLTexture> frame=[_film.device newTextureWithDescriptor:desc];
    if(!frame)throw std::runtime_error("Cannot create preview");
    _scene->draw(frame,nil);_scene->sync();
    auto raw=[NSMutableData dataWithLength:w*h*4];
    [frame getBytes:raw.mutableBytes bytesPerRow:w*4 fromRegion:MTLRegionMake2D(0,0,w,h) mipmapLevel:0];
    auto provider=CGDataProviderCreateWithCFData((__bridge CFDataRef)raw);
    auto space=CGColorSpaceCreateWithName(kCGColorSpaceSRGB);
    auto flags=CGBitmapInfo(uint32_t(kCGBitmapByteOrder32Little)|uint32_t(kCGImageAlphaNoneSkipFirst));
    auto image=CGImageCreate(w,h,8,32,w*4,space,flags,provider,nullptr,false,kCGRenderingIntentDefault);
    CGColorSpaceRelease(space);CGDataProviderRelease(provider);
    if(!image)throw std::runtime_error("Cannot create preview image");
    auto rep=[[NSBitmapImageRep alloc] initWithBitmapDataPlanes:nullptr pixelsWide:size.width pixelsHigh:size.height
        bitsPerSample:8 samplesPerPixel:4 hasAlpha:YES isPlanar:NO colorSpaceName:NSCalibratedRGBColorSpace bytesPerRow:0 bitsPerPixel:0];
    if(!rep){CGImageRelease(image);throw std::runtime_error("No preview canvas");}
    [NSGraphicsContext saveGraphicsState];
    auto ctx=[NSGraphicsContext graphicsContextWithBitmapImageRep:rep];
    NSGraphicsContext.currentContext=ctx;
    [night() setFill];NSRectFill(self.bounds);
    CGContextDrawImage(ctx.CGContext,_film.frame,image);CGImageRelease(image);
    _clock.stringValue=[NSString stringWithFormat:@"00:%04.1f",_scene->time()];
    for(NSView *part in @[_top,_bottom,_editor->dock]){
        if(part.hidden)continue;
        auto tile=[part bitmapImageRepForCachingDisplayInRect:part.bounds];
        [part cacheDisplayInRect:part.bounds toBitmapImageRep:tile];
        [tile drawInRect:part.frame];
    }
    [NSGraphicsContext restoreGraphicsState];
    auto png=[rep representationUsingType:NSBitmapImageFileTypePNG properties:@{}];
    if(![png writeToURL:url options:NSDataWritingAtomic error:nil])
        throw std::runtime_error("Could not write panel image");
}
- (void)checkObjects {
    [self startObjects];
    [self layout];[self layoutSubtreeIfNeeded];
    NSLog(@"%@ / %@ / %@",_objects.title,_editor->choice.title,_editor->status.stringValue);
    _scene->advance(250);_scene->sync();
    NSArray<NSString*> *args=NSProcessInfo.processInfo.arguments;
    NSUInteger index=[args indexOfObject:@"--preview-panel"];
    if(index!=NSNotFound && index+1<args.count){
        self.appearance=[NSAppearance appearanceNamed:NSAppearanceNameDarkAqua];
        [self previewObjects:[NSURL fileURLWithPath:args[index+1]]];
    }
    auto require=[](bool ok,const char* message){if(!ok)throw std::runtime_error(message);};
    Scene& scene=*_scene;
    auto mouse=[](NSEventType type,float x,float y,NSEventModifierFlags flags=0) {
        return [NSEvent mouseEventWithType:type location:NSMakePoint(x,y) modifierFlags:flags
            timestamp:0 windowNumber:0 context:nil eventNumber:1 clickCount:1 pressure:.5];
    };
    auto key=[&](NSString *text){
        [self keyDown:[NSEvent keyEventWithType:NSEventTypeKeyDown location:NSZeroPoint
            modifierFlags:0 timestamp:0 windowNumber:0 context:nil characters:text
            charactersIgnoringModifiers:text isARepeat:NO keyCode:0]];
    };
    auto project=[&](solid::V p){
        float w=NSWidth(_film.bounds),h=NSHeight(_film.bounds);
        auto pt=scene.view(w/h).project(p,w/h);
        return simd_float2{w*pt.x,h*pt.y};
    };
    auto drag=[&](int slot,int dx,int dy,NSEventModifierFlags flags=0){
        auto p=project(scene.bodies().at(slot).center);
        require(scene.pick(p.x,p.y,NSWidth(_film.bounds),NSHeight(_film.bounds))==slot,"ray pick");
        [self mouseDown:mouse(NSEventTypeLeftMouseDown,p.x,p.y,flags)];
        require(_ed.drag && _ed.focus==slot,"mouse pick");
        [self mouseDragged:mouse(NSEventTypeLeftMouseDragged,p.x+dx*.5f,p.y+dy*.5f,flags)];
        [self mouseDragged:mouse(NSEventTypeLeftMouseDragged,p.x+dx,p.y+dy,flags)];
        [self mouseUp:mouse(NSEventTypeLeftMouseUp,p.x+dx,p.y+dy,flags)];
        require(!_ed.drag,"release");
    };
    require(_ed.open && !scene.automatic && scene.selected==2 && scene.bodies().size()==3,"initial example");
    require([self hitTest:NSMakePoint(416,35)]==_objects,"inspector hit");
    require(!NSIntersectsRect(_editor->dock.frame,_film.frame),"dock covers viewport");
    require(_editor->undo.enabled==NO && _editor->redo.enabled==NO,"initial history");
    key(@" ");require(scene.paused,"pause before editing");
    double t0=scene.time();
    const auto ball=scene.bodies()[2].center;
    const auto orig=project(ball);
    drag(2,74,23);
    auto moved=project(scene.bodies()[2].center);
    require(simd_length(moved-orig-simd_float2{74,23})<.001f && _ed.undo.size()==1,"screen drag with one undo");
    require(scene.paused && t0==scene.time(),"pick or edit changed clock");
    [self undoObjects:nil];
    require(simd_length(scene.bodies()[2].center-ball)==0 && _ed.redo.size()==1,"undo drag");
    [self redoObjects:nil];
    require(simd_length(project(scene.bodies()[2].center)-moved)==0,"redo drag");
    [self undoObjects:nil];
    drag(2,0,53,NSEventModifierFlagShift);
    require(scene.bodies()[2].center.x==ball.x && scene.bodies()[2].center.y==ball.y &&
            scene.bodies()[2].center.z<-.06f && _ed.redo.empty(),"shift drag depth");
    [self undoObjects:nil];
    [self hideObject:nil];
    require(!scene.bodies()[2].visible && scene.pick(orig.x,orig.y,NSWidth(_film.bounds),NSHeight(_film.bounds))!=2,"disabled pick");
    [self undoObjects:nil];
    [self copyObject:nil];require(scene.bodies().size()==4 && scene.selected==3,"duplicate");
    [self removeObject:nil];require(scene.bodies().size()==3 && scene.selected==2,"delete");
    auto axis=_editor->sliders[3];
    size_t records=_ed.undo.size();
    axis.dragging=YES;axis.dirtyDrag=NO;
    for(float x:{.21f,.24f,.28f}){axis.floatValue=x;[self changeAxis:axis];}
    axis.dragging=NO;
    require(_ed.undo.size()==records+1 && std::abs(scene.bodies()[2].size.z-.28f)<1.e-6,"linked size drag");
    [self undoObjects:nil];
    [self linkObject:nil];
    auto f=_editor->fields[3];f.stringValue=@"0.201";[self typeAxis:f];
    require(scene.bodies()[2].size.x==.201f && scene.bodies()[2].size.y==.175f,"typed unlinked size");
    f=_editor->fields[8];f.stringValue=@"-28,5";[self typeAxis:f];
    require(scene.bodies()[2].degrees.z==-28.5f,"typed angle");
    [self colorObject:_editor->paints[3]];require(scene.bodies()[2].material==3,"surface selection");
    key(@".");
    require(scene.paused && std::abs(scene.time()-t0-1./60)<1.e-8,"manual step");
    key(@"r");
    require(!scene.paused && !scene.time() && scene.bodies().size()==3,"restart keeps geometry");
    key(@"o");[self layout];
    require(!_ed.open && scene.selected==-1 && NSEqualRects(_film.frame,self.bounds),"close panel");
    key(@"o");[self layout];[self layoutSubtreeIfNeeded];
    require(_ed.open && scene.selected==2 && _film.frame.size.width==1060,"open panel");
    for(int j=0;j<5;++j){
        [self addObject:_editor->tiles[j]];
        require(int(scene.bodies().back().kind)==j,"shape action");
    }
    printf("PASS: ray pick, screen/depth drag, linked/unlinked dimensions, angle, color, pause, step, edit history.\n");
    auto rep=_editor->repeats[0];rep.integerValue=3;[self arrayObject:rep];
    require(scene.bodies().back().count()==3,"array count");
    [self undoObjects:nil];require(scene.bodies().back().count()==1,"array undo");
    for(int i=0;i<=6;++i){
        [_editor->cases selectItemAtIndex:i+1];
        [self example:_editor->cases];
        require(scene.bodies().size()==solid::preset(i).bodies.size(),"experiment menu");
        auto coded=solid::file::encode(solid::Chamber::snapshot(scene));
        auto decoded=solid::file::decode(coded);
        require([solid::file::encode(decoded) isEqualToData:coded],"preset round trip");
        if(i==6)require(decoded.bodies.at(0).count()==27648,"packed ball count");
    }
    [self setupExperiment:solid::preset(0)];
    auto folder=[NSURL fileURLWithPath:[NSTemporaryDirectory() stringByAppendingPathComponent:NSUUID.UUID.UUIDString] isDirectory:YES];
    auto fm=NSFileManager.defaultManager;
    require([fm createDirectoryAtURL:folder withIntermediateDirectories:NO attributes:nil error:nil],"temporary folder");
    auto model=[folder URLByAppendingPathComponent:@"斜面.obj"];
    auto url=[folder URLByAppendingPathComponent:@"煙.kasumi"];
    auto waitFile=[&](){
        double deadline=now()+30;
        while(_ed.importing && now()<deadline)
            [NSRunLoop.currentRunLoop runUntilDate:[NSDate dateWithTimeIntervalSinceNow:.01]];
        require(!_ed.importing,"asynchronous import timed out");
    };
    NSString *mesh=@"v -1 -1 -1\nv 1 -1 -1\nv 0 1 0\nv 0 -1 1\nf 1 2 3\nf 1 4 2\nf 4 1 3\nf 4 3 2\n";
    require([mesh writeToURL:model atomically:YES encoding:NSUTF8StringEncoding error:nil],"write OBJ");
    [self openURL:model];waitFile();
    require(scene.bodies().size()==1 && scene.bodies()[0].mesh && !scene.bodies()[0].mesh->shell,"OBJ import");
    auto origMesh=scene.bodies()[0].mesh;
    scene.x=-.308f;scene.heat=1.15f;scene.zoom=1.1f;
    auto file=solid::Chamber::snapshot(scene);
    solid::file::write(url,file);
    require([fm removeItemAtURL:model error:nil],"remove test OBJ");
    [self setupExperiment:solid::preset(0)];
    require(scene.bodies().empty(),"empty experiment");
    [self openURL:url];waitFile();
    require(scene.bodies().size()==1 && scene.bodies()[0].mesh &&
        origMesh->samples==scene.bodies()[0].mesh->samples && scene.bodies()[0].label=="斜面.obj" &&
        scene.x==file.heater.x && scene.heat==file.heater.z && scene.zoom==file.camera.z && scene.time()==0,
        "restore without source model");
    [self undoObjects:nil];require(scene.bodies().empty() && scene.x==0,"layout undo");
    [self redoObjects:nil];require(scene.bodies().size()==1 && scene.x==file.heater.x,"layout redo");
    require([fm removeItemAtURL:folder error:nil],"test cleanup");
    scene.advance(3);scene.sync();
    auto center=project(scene.bodies().front().center);
    require(scene.pick(center.x,center.y,NSWidth(_film.frame),NSHeight(_film.frame))==0,"imported mesh pick");
    printf("PASS: seven experiments, async OBJ, exact field and settings without source, whole-layout undo/redo.\n");
    for(NSString *bad in @[@"{}",@"null",@"[]",@"bad JSON"]){
        bool rejected=false;
        try{solid::file::decode([bad dataUsingEncoding:NSUTF8StringEncoding]);}
        catch(const std::invalid_argument&){rejected=true;}
        require(rejected,"invalid document accepted");
    }
    for(int trial=0;trial<14;++trial){
        auto coded=solid::file::encode(solid::preset(1));
        NSMutableDictionary *doc=[NSJSONSerialization JSONObjectWithData:coded options:NSJSONReadingMutableContainers error:nil];
        NSMutableDictionary *o=doc[@"objects"][0];
        switch(trial){
          case 0:o[@"grid"]=@[@0,@1,@1];break;
          case 1:o[@"grid"]=@[@2.25,@1,@1];break;
          case 2:o[@"visible"]=@1;break;
          case 3:o[@"center"]=@[@0,@1,@1];break;
          case 4:o[@"size"]=@[@0,@1,@1];break;
          case 5:o[@"degrees"]=@[@0,@182,@1];break;
          case 6:o[@"shape"]=@"mesh";o[@"sdf96"]=@"a";break;
          case 7:o[@"label"]=[NSNull null];break;
          case 8:o[@"material"]=@(-1);break;
          case 9:o[@"shape"]=@"ghost";break;
          case 10:doc[@"heater"]=@[@NO,@0,@1];break;
          case 11:doc[@"camera"]=@[@0,@0];break;
          case 12:doc[@"format"]=@"KASUMI/2";break;
          case 13:for(int n=0;n<24;++n)[doc[@"objects"] addObject:o];break;
        }
        bool rejected=false;
        try{solid::file::decode([NSJSONSerialization dataWithJSONObject:doc options:0 error:nil]);}
        catch(const std::invalid_argument&){rejected=true;}
        require(rejected,"invalid layout accepted");
    }
    require(scene.bodies().size()==1 && scene.bodies()[0].mesh,"bad load changed objects");
    for(NSSize size:{NSMakeSize(760,428),NSMakeSize(828,514),NSMakeSize(960,600),NSMakeSize(1440,840)}){
        [self setFrameSize:size];[self layout];[self layoutSubtreeIfNeeded];
        require(!NSIntersectsRect(_film.frame,_editor->dock.frame) && NSMaxX(_objects.frame)<NSMinX(_mode.frame),"layout overlap");
        require(NSWidth(_film.frame)>=460 && NSHeight(_editor->scroll.frame)>=278,"compact screen");
        require([self hitTest:[self convertPoint:NSMakePoint(23,60) fromView:_editor->paper]]==_editor->tiles[0],"shape hit target");
        [_editor->paper scrollPoint:NSMakePoint(0,624)];
        require(NSMaxY(_editor->paper.visibleRect)>=623,"last row unreachable");
        [_editor->paper scrollPoint:NSZeroPoint];
    }
    auto owner=scene.selected;
    auto stamp=scene.time();
    scene.paused=true;
    NSData *still=prismPNG(scene,_film.device);
    auto source=CGImageSourceCreateWithData((__bridge CFDataRef)still,nil);
    require(source!=nullptr,"PNG decode");
    NSDictionary* props=CFBridgingRelease(CGImageSourceCopyPropertiesAtIndex(source,0,nil));
    CFRelease(source);
    require([props[(__bridge NSString*)kCGImagePropertyPixelWidth] intValue]==7680 &&
            [props[(__bridge NSString*)kCGImagePropertyPixelHeight] intValue]==4320 &&
            [props[(__bridge NSString*)kCGImagePropertyDepth] intValue]==16,"8K dimensions and depth");
    require(scene.selected==owner && scene.time()==stamp && scene.paused && scene.quality==7,"still changed state");
    printf("PASS: 18 malformed layouts rejected, four window sizes, 16-bit 8K still.\n");
}
