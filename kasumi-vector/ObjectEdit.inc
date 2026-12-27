// Included inside KAPlayer. Only the main thread installs snapshots.
- (BOOL)hasFocus {
    return _scene && _ed.focus>=0 && _ed.focus<int(_scene->bodies().size());
}
- (void)refreshObjects {
    if(!_scene)return;
    if(![self hasFocus])_ed.focus=int(_scene->bodies().size())-1;
    _scene->selected=_ed.open?_ed.focus:-1;
    _pausedImage=false;
    if(_ed.open)[_editor refresh:_ed scene:*_scene];
    _objects.accented=_ed.open;
    _objects.needsDisplay=YES;
    [self updateButtons];[self wake];
}
- (void)inspect:(BOOL)open {
    if(!open)[self.window makeFirstResponder:self];
    _ed.open=open;
    _ed.drag=false;
    _scene->stopCamera();
    _pausedImage=false;
    if(!_editor){
        _editor=[[KAControls alloc] initWithTarget:self];
        [self addSubview:_editor->dock];
    }
    _editor->dock.hidden=!open;
    self.needsLayout=YES;
    [self refreshObjects];
}
- (void)objects:(id)sender {
    [self inspect:!_ed.open];
    if(_ed.open)[self manual];
}
- (void)remember:(BOOL)whole {
    rememberChange(_ed.undo,{solid::Chamber::snapshot(*_scene),_ed.focus,bool(whole)});
    _ed.redo.clear();
    if(_editor){_editor->undo.enabled=YES;_editor->redo.enabled=NO;}
}
- (void)restore:(History&)from to:(History&)to {
    [self.window makeFirstResponder:self];
    if(from.empty())return;
    auto prior=std::move(from.back());from.pop_back();
    rememberChange(to,{solid::Chamber::snapshot(*_scene),_ed.focus,prior.whole});
    _ed.focus=prior.focus;
    if(prior.whole){prior.before.install(*_scene);_lastFrame=0;}
    else _scene->setBodies(prior.before.bodies);
    [self inspect:YES];
}
- (void)undoObjects:(id)sender { [self restore:_ed.undo to:_ed.redo]; }
- (void)redoObjects:(id)sender { [self restore:_ed.redo to:_ed.undo]; }
- (void)setupExperiment:(const solid::Chamber&)experiment {
    [self.window makeFirstResponder:self];
    experiment.check();
    [self remember:YES];
    experiment.install(*_scene);
    _ed.focus=int(experiment.bodies.size())-1;
    _lastFrame=0;
    [self inspect:YES];
    [_editor->paper scrollPoint:NSZeroPoint];
}
- (void)startObjects {
    [self setupExperiment:solid::preset(2)];
    _ed.undo.clear();
    [self refreshObjects];
}
- (void)example:(NSPopUpButton *)sender {
    int n=(int)sender.indexOfSelectedItem-1;
    if(n>=0 && n<=6)[self setupExperiment:solid::preset(n)];
}
- (void)chooseObject:(NSPopUpButton *)sender {
    _ed.focus=(int)sender.indexOfSelectedItem;
    [self refreshObjects];
}
- (void)placeObject:(solid::Body)body {
    [self.window makeFirstResponder:self];
    auto list=_scene->bodies();
    if(list.size()>=solid::capacity){NSBeep();return;}
    [self remember:NO];
    body.visible=true;
    list.push_back(std::move(body));
    _ed.focus=int(list.size())-1;
    _scene->setBodies(list);
    if(!_ed.open)[self inspect:YES];
    else [self refreshObjects];
}
- (void)dropBody:(solid::Body)body {
    // Keep a new part clear of an existing centre where space permits.
    body.center={_scene->x,.40f,_scene->z};
    for(float dx:{0.f,-.32f,.32f,-.54f,.54f}){
        float x=std::clamp(_scene->x+dx,-.62f,.62f);
        body.center.x=x;
        bool free=true;
        for(const auto& other:_scene->bodies())
            if(other.visible && simd_length(body.center-other.center)<.20f){free=false;break;}
        if(free)break;
    }
    [self placeObject:body];
}
- (void)addObject:(NSControl *)sender {
    if(sender.tag<0||sender.tag>=int(solid::Kind::Mesh))return;
    [self dropBody:solid::initial(solid::Kind(sender.tag),int(_scene->bodies().size()))];
}
- (void)copyObject:(id)sender {
    if(![self hasFocus])return;
    auto b=_scene->bodies()[_ed.focus];
    b.center.x+=b.center.x>0?-.125f:.125f;
    b.center.y+=b.center.y>.78f?-.08f:.08f;
    [self placeObject:b];
}
- (void)removeObject:(id)sender {
    if(![self hasFocus])return;
    auto list=_scene->bodies();
    [self remember:NO];
    list.erase(list.begin()+_ed.focus);
    _scene->setBodies(list);
    [self refreshObjects];
}
- (void)hideObject:(id)sender {
    if(![self hasFocus])return;
    auto list=_scene->bodies();
    [self remember:NO];
    list[_ed.focus].visible=!list[_ed.focus].visible;
    _scene->setBodies(list);
    [self refreshObjects];
}
- (void)aimObject:(id)sender {
    if(![self hasFocus])return;
    auto list=_scene->bodies();auto& b=list[_ed.focus];
    [self remember:NO];
    [self manual];
    b.center.x=_scene->x;b.center.z=_scene->z;
    _scene->setBodies(list);
    [self refreshObjects];
}
- (void)colorObject:(NSControl *)sender {
    if(![self hasFocus] || sender.tag<0 || sender.tag>=solid::finishes)return;
    auto list=_scene->bodies();
    if(list[_ed.focus].material==sender.tag)return;
    [self remember:NO];
    list[_ed.focus].material=int(sender.tag);
    _scene->setBodies(list);
    [self refreshObjects];
}
- (void)linkObject:(id)sender { _ed.link=!_ed.link;[self refreshObjects]; }
- (void)changeAxis:(KAAxis *)sender {
    if(![self hasFocus])return;
    auto list=_scene->bodies();auto& b=list[_ed.focus];
    int i=int(sender.tag),j=i%3;
    float v=sender.floatValue;
    if(!std::isfinite(v) || i<0 || i>=9)return;
    if(i<3)b.center[j]=v;
    else if(i<6){
        if(_ed.link){
            float scale=std::clamp(v/b.size[j],solid::narrow/simd_reduce_min(b.size),solid::wide/simd_reduce_max(b.size));
            b.size*=scale;
            for(int a=0;a<3;++a)b.size[a]=std::clamp(b.size[a],solid::narrow,solid::wide);
        }else b.size[j]=v;
    }else b.degrees[j]=v;
    if(!sender.dragging || !sender.dirtyDrag)[self remember:NO];
    sender.dirtyDrag=YES;
    _scene->setBodies(list);
    [_editor setPose:b];
    _pausedImage=false;[self wake];
}
- (void)arrayObject:(NSTextField *)sender {
    if(![self hasFocus]||sender.tag<0||sender.tag>=3)return;
    int j=int(sender.tag);
    auto list=_scene->bodies();auto& body=list[_ed.focus];
    auto scan=[NSScanner scannerWithString:sender.stringValue];
    NSInteger n=0;
    if(![scan scanInteger:&n]||!scan.isAtEnd||n<1||n>solid::rowLimit){
        NSBeep();sender.integerValue=body.grid[j];return;
    }
    if(n==body.grid[j])return;
    [self remember:NO];
    body.grid[j]=unsigned(n);
    _scene->setBodies(list);
    [self refreshObjects];
}
- (void)typeAxis:(NSTextField *)sender {
    if(![self hasFocus]||sender.tag<0||sender.tag>=9)return;
    auto slider=_editor->sliders[sender.tag];
    NSString *old=[NSString stringWithFormat:sender.tag<6?@"%.4f":@"%.2f",slider.floatValue];
    if([sender.stringValue isEqualToString:old])return;
    auto scan=[NSScanner scannerWithString:[sender.stringValue stringByReplacingOccurrencesOfString:@"," withString:@"."]];
    float x=0;
    if(![scan scanFloat:&x]||!scan.isAtEnd||!std::isfinite(x)||x<slider.minValue||x>slider.maxValue){
        NSBeep();sender.stringValue=old;return;
    }
    slider.floatValue=x;
    [self changeAxis:slider];
}
- (void)stepOnce:(id)sender {
    _scene->paused=true;
    _scene->advance(1);_lastFrame=0;
    [self refreshObjects];
}
- (BOOL)pickAt:(NSPoint)p flags:(NSEventModifierFlags)flags {
    _ed.drag=false;
    if(!_ed.open || _orbit || !NSPointInRect(p,_film.frame))return NO;
    NSPoint pt=[_film convertPoint:p fromView:self];
    float w=NSWidth(_film.bounds),h=NSHeight(_film.bounds);
    _scene->stopCamera();
    int index=_scene->pick(pt.x,pt.y,w,h);
    if(index<0)return NO;
    _ed.focus=index;
    _ed.drag=true;_ed.saved=false;
    _ed.depth=bool(flags & NSEventModifierFlagShift);
    _ed.anchor=_scene->bodies()[index].center;
    _ed.view=_scene->view(w/h);
    [self refreshObjects];
    return YES;
}
- (void)moveFocus:(float)dx y:(float)dy {
    if(![self hasFocus])return;
    if(!_ed.saved){[self remember:NO];_ed.saved=true;}
    auto list=_scene->bodies();
    float w=NSWidth(_film.bounds),h=NSHeight(_film.bounds);
    auto point=_ed.depth?_ed.anchor-solid::V{0,0,dy/h}:solid::slide(_ed.view,_ed.anchor,dx/w,dy/h,w/h);
    auto& body=list[_ed.focus];
    body.center=solid::clampPoint(point);
    _scene->setBodies(list);
    [_editor setPose:body];
    _pausedImage=false;
}
- (void)fileError:(NSString *)detail {
    if(!self.window){NSLog(@"KASUMI: %@",detail);return;}
    auto alert=[NSAlert new];alert.messageText=local(@"Could not finish the file operation.");
    alert.informativeText=detail?:local(@"Check the file and try again.");
    [alert beginSheetModalForWindow:self.window completionHandler:nil];
}
- (void)openURL:(NSURL *)url {
    if(!_scene || !url.isFileURL || _ed.importing)return;
    bool layout=[url.pathExtension.lowercaseString isEqualToString:@"kasumi"];
    if(!layout && _scene->bodies().size()>=solid::capacity){
        [self fileError:local(@"Object limit reached")];return;
    }
    if(!_ed.open)[self inspect:YES];
    _ed.importing=true;
    [self refreshObjects];
    // Prepare immutable samples away from the main and render queues.
    __weak KAPlayer *owner=self;
    dispatch_async(dispatch_get_global_queue(QOS_CLASS_USER_INITIATED,0),^{@autoreleasepool{
        solid::Chamber chamber;
        solid::Body body=solid::initial(solid::Kind::Mesh);
        NSString *error=nil;
        try{
            if(layout)chamber=solid::file::read(url);
            else {
                body.mesh=solid::importMesh(url.fileSystemRepresentation);
                NSString *title=[[url.lastPathComponent componentsSeparatedByCharactersInSet:NSCharacterSet.controlCharacterSet] componentsJoinedByString:@" "];
                if(title.length<=255)body.label=title.UTF8String;
            }
        }catch(const std::exception& ex){error=[NSString stringWithUTF8String:ex.what()]?:@"File error";}
        dispatch_async(dispatch_get_main_queue(),^{
            KAPlayer *p=owner;if(!p||!p->_scene)return;
            p->_ed.importing=false;
            if(error){[p refreshObjects];[p fileError:error];}
            else if(layout)[p setupExperiment:chamber];
            else {
                [p dropBody:body];
                [p refreshObjects];
            }
        });
    }});
}
- (void)chooseFile:(BOOL)layout {
    if(!self.window || self.window.attachedSheet || _ed.importing)return;
    auto panel=NSOpenPanel.openPanel;
    NSMutableArray<UTType *> *types=[NSMutableArray array];
    for(NSString *ext in layout?@[@"kasumi",@"stl",@"obj"]:@[@"stl",@"obj"]){
        auto type=[UTType typeWithFilenameExtension:ext];if(type)[types addObject:type];
    }
    if(types.count)panel.allowedContentTypes=types;
    panel.allowsMultipleSelection=NO;panel.canChooseDirectories=NO;
    [panel beginSheetModalForWindow:self.window completionHandler:^(NSModalResponse result){
        if(result==NSModalResponseOK && self->_scene)[self openURL:panel.URL];
    }];
}
- (void)openObjectFile:(id)sender { [self chooseFile:YES]; }
- (void)importObject:(id)sender { [self chooseFile:NO]; }
- (void)saveObjects:(id)sender {
    if(!self.window || self.window.attachedSheet)return;
    [self.window makeFirstResponder:self];
    auto snapshot=solid::Chamber::snapshot(*_scene);
    auto panel=NSSavePanel.savePanel;
    auto type=[UTType typeWithFilenameExtension:@"kasumi"];
    if(type)panel.allowedContentTypes=@[type];
    panel.nameFieldStringValue=@"Chamber.kasumi";
    panel.message=local(@"Saves objects, heater and view. Smoke restarts on open.");
    [panel beginSheetModalForWindow:self.window completionHandler:^(NSModalResponse result){
        if(!self->_scene || result!=NSModalResponseOK)return;
        try{solid::file::write(panel.URL,snapshot);}
        catch(const std::exception& ex){[self fileError:[NSString stringWithUTF8String:ex.what()]];}
    }];
}
- (NSURL *)dragURL:(id<NSDraggingInfo>)sender {
    if(!_scene || _ed.importing || self.window.attachedSheet)return nil;
    NSArray* items=[sender.draggingPasteboard readObjectsForClasses:@[NSURL.class]
         options:@{NSPasteboardURLReadingFileURLsOnlyKey:@YES}];
    if(items.count!=1)return nil;
    NSURL* url=items.firstObject;
    return [@[@"obj",@"stl",@"kasumi"] containsObject:url.pathExtension.lowercaseString]?url:nil;
}
- (NSDragOperation)draggingEntered:(id<NSDraggingInfo>)sender {
    return [self dragURL:sender]?NSDragOperationCopy:NSDragOperationNone;
}
- (BOOL)performDragOperation:(id<NSDraggingInfo>)sender {
    NSURL *url=[self dragURL:sender];if(!url)return NO;
    [self openURL:url];return YES;
}
