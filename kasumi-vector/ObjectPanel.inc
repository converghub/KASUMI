// AppKit panel coordinates are top-down. Placement uses the bottom-up film.
namespace {
constexpr CGFloat dockWidth=284, cardWidth=278;
NSArray<NSString *> *shapeNames(){
    return @[local(@"Ball"),local(@"Box"),local(@"Cylinder"),local(@"Ring"),local(@"Tube"),local(@"Mesh")];
}
NSArray<NSString *> *surfaceNames(){
    return @[local(@"Brass"),local(@"Glaze"),local(@"Chalk"),local(@"Brick"),local(@"Graphite")];
}
NSColor *swatch(int index){
    static const float colors[][3]={{.92,.64,.33},{.2,.69,.79},{.83,.87,.91},{.78,.33,.20},{.26,.31,.37}};
    auto rgb=colors[index];
    return [NSColor colorWithSRGBRed:rgb[0] green:rgb[1] blue:rgb[2] alpha:1];
}
struct Change {
    solid::Chamber before;
    int focus;
    bool whole;
};
using History=std::vector<Change>;
void rememberChange(History& history,Change change){
    // Limit history even when loading many distinct imported fields.
    history.push_back(std::move(change));
    size_t count=0;
    for(size_t i=0;i<history.size();++i){
        for(const auto& b:history[history.size()-1-i].before.bodies)if(b.mesh)++count;
        if(i>=64 || count>96){
            history.erase(history.begin(),history.end()-i);
            break;
        }
    }
}
NSString *bodyName(const solid::Body& b,int index){
    NSString *name=b.label.empty()?shapeNames()[int(b.kind)]:[NSString stringWithUTF8String:b.label.c_str()];
    return [NSString stringWithFormat:@"%02d   %@%@",index+1,name,b.visible?@"":local(@"  (off)")];
}
struct EditSession {
    History undo,redo;
    int focus=-1;
    bool open=false,link=true,importing=false;
    bool drag=false,saved=false,depth=false;
    solid::V anchor={};
    solid::View view={};
};
}

@interface KAInspector : NSView
@end
@implementation KAInspector
- (BOOL)isFlipped { return YES; }
- (void)drawRect:(NSRect)rect {
    auto bg=[NSColor colorWithSRGBRed:.044 green:.069 blue:.086 alpha:.985];
    [bg setFill];NSRectFill(rect);
    [ink(.11) setFill];NSRectFill(NSMakeRect(0,0,1,NSHeight(self.bounds)));
}
- (void)scrollWheel:(NSEvent *)event {}
- (void)mouseDown:(NSEvent *)event { [self.window makeFirstResponder:self.superview]; }
@end

@interface KAPaper : NSView
@end
@implementation KAPaper
- (BOOL)isFlipped { return YES; }
- (void)drawRect:(NSRect)dirty {
    [ink(.12) setFill];
    for(int y:{138,222,322,422,522})NSRectFill(NSMakeRect(15,y,cardWidth-30,1));
}
@end

@interface KATile : NSButton
@property BOOL paint, chosen;
@end
@implementation KATile
- (void)drawRect:(NSRect)dirty{
    CGFloat x=NSMidX(self.bounds),y=NSMidY(self.bounds);
    BOOL pressed=self.isHighlighted;
    CGFloat a=self.enabled?1:.32;
    if(_paint){
        NSRect line=NSMakeRect(x-13,y-13,26,26);
        if(_chosen){
            [copper(a) setStroke];auto path=[NSBezierPath bezierPathWithOvalInRect:line];path.lineWidth=1.45;[path stroke];
        }
        [[swatch((int)self.tag) colorWithAlphaComponent:pressed?.62:a] setFill];
        [[NSBezierPath bezierPathWithOvalInRect:NSInsetRect(line,3,3)] fill];
        if(_chosen)drawSymbol(symbol(@"checkmark",9,self.tag==4?ink():night()),NSMakePoint(x,y));
        return;
    }
    rounded(NSInsetRect(self.bounds,1,1),8,pressed?copper(.26):ink(.066*a));
    CGFloat top=y+7;
    [ink(.95*a) setStroke];
    auto path=[NSBezierPath bezierPath];
    auto move=[&](CGFloat dx,CGFloat dy){[path moveToPoint:NSMakePoint(x+dx,top+dy)];};
    auto line=[&](CGFloat dx,CGFloat dy){[path lineToPoint:NSMakePoint(x+dx,top+dy)];};
    auto oval=[&](CGFloat w,CGFloat h,CGFloat dy){
        [path appendBezierPathWithOvalInRect:NSMakeRect(x-w,top+dy-h,2*w,2*h)];
    };
    switch(self.tag){
        case 0:
            oval(9,9,0);move(-5,1);
            [path curveToPoint:NSMakePoint(x,top+6) controlPoint1:NSMakePoint(x-5,top+4) controlPoint2:NSMakePoint(x-2,top+6)];break;
        case 1:
            move(-10,5);line(3,8);line(10,4);line(10,-5);line(-3,-8);line(-10,-4);[path closePath];
            move(-10,5);line(-3,1);line(10,4);move(-3,1);line(-3,-8);break;
        case 2:case 4:
            oval(7,2.8,6);move(-7,6);line(-7,-6);
            [path curveToPoint:NSMakePoint(x+7,top-6) controlPoint1:NSMakePoint(x-7,top-10) controlPoint2:NSMakePoint(x+7,top-10)];
            line(7,6);if(self.tag==4)oval(3.3,1,6);break;
        case 3:oval(11,6.6,0);oval(5.3,2.9,1);break;
    }
    path.lineJoinStyle=NSLineJoinStyleRound;path.lineCapStyle=NSLineCapStyleRound;path.lineWidth=1.42;
    [path stroke];
    label(self.title,NSMakePoint(x,11),[NSFont systemFontOfSize:10.5 weight:NSFontWeightMedium],ink(a*.86));
}
@end

@interface KAAxis : NSSlider
@property BOOL dragging,dirtyDrag;
@end
@implementation KAAxis
- (void)mouseDown:(NSEvent *)event {
    [self.window makeFirstResponder:self];
    _dirtyDrag=NO;_dragging=YES;
    [super mouseDown:event];
    _dragging=NO;
}
@end

@interface KAControls : NSObject {
@public
    KAInspector *dock;
    NSScrollView *scroll;
    KAPaper *paper;
    NSTextField *count,*help,*status;
    NSPopUpButton *choice,*cases;
    KAButton *undo,*redo,*clear,*copyObject,*hide,*aim,*link,*load,*open,*save;
    KAAxis *sliders[9];
    NSTextField *fields[9],*repeats[3];
    KATile *tiles[5],*paints[5];
}
- (instancetype)initWithTarget:(id)target;
- (void)refresh:(const EditSession&)edit scene:(Scene&)scene;
- (void)setPose:(const solid::Body&)body;
@end

@implementation KAControls
- (instancetype)initWithTarget:(id)target {
    if(!(self=[super init]))return nil;
    dock=[[KAInspector alloc] initWithFrame:NSMakeRect(0,0,dockWidth,654)];
    dock.appearance=[NSAppearance appearanceNamed:NSAppearanceNameDarkAqua];
    dock.wantsLayer=YES;
    dock.layer.cornerRadius=13;dock.layer.masksToBounds=YES;
    scroll=[[NSScrollView alloc] initWithFrame:NSMakeRect(0,41,dockWidth,613)];
    scroll.drawsBackground=NO;
    scroll.hasVerticalScroller=YES;
    scroll.scrollerStyle=NSScrollerStyleOverlay;
    scroll.autohidesScrollers=YES;
    scroll.verticalScrollElasticity=NSScrollElasticityNone;
    scroll.autoresizingMask=NSViewWidthSizable|NSViewHeightSizable;
    paper=[[KAPaper alloc] initWithFrame:NSMakeRect(0,0,cardWidth,624)];
    scroll.documentView=paper;
    [dock addSubview:scroll];
    auto caption=[](NSView *parent,NSString *key,CGFloat x,CGFloat y,CGFloat w,CGFloat size,BOOL strong=NO){
        auto f=[NSTextField labelWithString:local(key)];f.frame=NSMakeRect(x,y,w,18);
        f.font=[NSFont systemFontOfSize:size weight:strong?NSFontWeightSemibold:NSFontWeightRegular];
        f.textColor=strong?ink(.97):ink(.74);
        f.lineBreakMode=NSLineBreakByTruncatingTail;
        [parent addSubview:f];return f;
    };
    auto button=[&](NSView *parent,CGFloat x,CGFloat y,CGFloat w,NSString *glyph,NSString *name,NSString *hint,SEL action){
        auto b=[[KAButton alloc] initWithFrame:NSMakeRect(x,y,w,32)];
        b.bordered=NO;b.target=target;b.action=action;
        [b setButtonType:NSButtonTypeMomentaryChange];[b configure:glyph text:name help:hint];
        [parent addSubview:b];return b;
    };
    auto popup=[&](NSRect rect,NSString *hint,SEL action,BOOL down){
        auto p=[[NSPopUpButton alloc] initWithFrame:rect pullsDown:down];
        p.controlSize=NSControlSizeRegular;
        p.font=[NSFont systemFontOfSize:12 weight:NSFontWeightMedium];
        p.target=target;p.action=action;
        p.toolTip=local(hint);[p setAccessibilityLabel:local(hint)];
        [paper addSubview:p];return p;
    };
    caption(dock,@"Objects",15,13,100,14,YES);
    count=caption(dock,@"",88,14,60,11);count.textColor=copper();
    undo=button(dock,155,4,36,@"arrow.uturn.backward",@"",@"Undo edit  ·  ⌘Z",@selector(undoObjects:));
    redo=button(dock,194,4,36,@"arrow.uturn.forward",@"",@"Redo edit  ·  ⇧⌘Z",@selector(redoObjects:));
    button(dock,239,4,36,@"xmark",@"",@"Close inspector  ·  O",@selector(objects:));
    cases=popup(NSMakeRect(12,0,175,28),@"Load a fresh experiment",@selector(example:),YES);
    for(NSString *key in @[@"Experiments",@"Empty chamber",@"Split around a ball",@"Funnel and ball",@"Tube and ring",@"Under a bridge",@"288 fixed balls",@"27,648 fixed balls"])
        [cases addItemWithTitle:local(key)];
    open=button(paper,190,-2,35,@"folder",@"",@"Open layout…  ·  ⌘O",@selector(openObjectFile:));
    save=button(paper,230,-2,35,@"square.and.arrow.down",@"",@"Save layout…  ·  ⇧⌘S",@selector(saveObjects:));
    for(int j=0;j<5;++j){
        auto tile=[&](BOOL paint){
            auto b=[[KATile alloc] initWithFrame:NSMakeRect(13+j*50.3,paint?187:35,50,paint?31:54)];
            b.paint=paint;b.bordered=NO;b.target=target;b.tag=j;
            b.action=paint?@selector(colorObject:):@selector(addObject:);
            b.title=paint?surfaceNames()[j]:shapeNames()[j];
            b.toolTip=paint?b.title:[NSString stringWithFormat:local(@"Place %@"),b.title];
            [b setAccessibilityLabel:b.toolTip];[paper addSubview:b];return b;
        };
        tiles[j]=tile(NO);paints[j]=tile(YES);
    }
    load=button(paper,12,96,254,@"plus.viewfinder",@"Import OBJ / STL…",@"Drop a file or choose a mesh",@selector(importObject:));
    load.accented=YES;
    choice=popup(NSMakeRect(12,149,136,28),@"Selected object",@selector(chooseObject:),NO);
    hide=button(paper,149,147,29,@"eye",@"",@"Disable or enable",@selector(hideObject:));
    aim=button(paper,178,147,29,@"scope",@"",@"Center over heater",@selector(aimObject:));
    copyObject=button(paper,207,147,29,@"plus.square.on.square",@"",@"Duplicate  ·  ⌘D",@selector(copyObject:));
    clear=button(paper,236,147,29,@"trash",@"",@"Remove selected object",@selector(removeObject:));
    link=button(paper,229,319,36,@"link",@"",@"Constrain proportions",@selector(linkObject:));
    auto groups=@[local(@"Position"),local(@"Size"),local(@"Rotation   ·   °")];
    for(int g=0;g<3;++g){
        CGFloat y=230+g*100;
        caption(paper,groups[g],15,y,201,11.8,YES);
        for(int j=0;j<3;++j){
            int i=g*3+j;
            CGFloat row=y+20+23*j;
            NSString *axis=@[@"X",@"Y",@"Z"][j];
            auto hint=[NSString stringWithFormat:@"%@ %@",groups[g],axis];
            auto f=caption(paper,axis,16,row+2,14,11,YES);
            f.textColor=j==0?copper():j==1?[NSColor colorWithSRGBRed:.46 green:.85 blue:.78 alpha:1]:[NSColor colorWithSRGBRed:.53 green:.73 blue:1 alpha:1];
            auto s=sliders[i]=[[KAAxis alloc] initWithFrame:NSMakeRect(33,row,158,18)];
            s.controlSize=NSControlSizeSmall;
            s.trackFillColor=f.textColor;
            s.minValue=g==0?solid::minimum[j]:(g==1?solid::narrow:-180.f);
            s.maxValue=g==0?solid::maximum[j]:(g==1?solid::wide:180.f);
            s.target=target;s.action=@selector(changeAxis:);s.tag=i;s.continuous=YES;
            s.toolTip=hint;[s setAccessibilityLabel:hint];[paper addSubview:s];
            auto t=fields[i]=[NSTextField textFieldWithString:@"0"];
            t.frame=NSMakeRect(196,row-1,66,19);
            t.alignment=NSTextAlignmentRight;t.bezelStyle=NSTextFieldRoundedBezel;
            t.font=[NSFont monospacedDigitSystemFontOfSize:11 weight:NSFontWeightMedium];
            t.tag=i;t.target=target;t.action=@selector(typeAxis:);
            [(NSTextFieldCell *)t.cell setSendsActionOnEndEditing:YES];
            t.toolTip=hint;[t setAccessibilityLabel:hint];[paper addSubview:t];
        }
    }
    caption(paper,@"Array",15,534,66,11.8,YES);
    for(int j=0;j<3;++j){
        NSString *a=@[@"X",@"Y",@"Z"][j];
        caption(paper,a,74+65*j,534,16,11,YES);
        auto t=repeats[j]=[NSTextField textFieldWithString:@"1"];
        t.frame=NSMakeRect(90+65*j,531,41,20);t.alignment=NSTextAlignmentCenter;
        t.font=[NSFont monospacedDigitSystemFontOfSize:11 weight:NSFontWeightMedium];
        t.bezelStyle=NSTextFieldRoundedBezel;t.tag=j;t.target=target;t.action=@selector(arrayObject:);
        [(NSTextFieldCell *)t.cell setSendsActionOnEndEditing:YES];
        t.toolTip=local(@"Count 1–64. Size covers the whole array.");
        [t setAccessibilityLabel:[NSString stringWithFormat:@"%@ %@",local(@"Array"),a]];
        [paper addSubview:t];
    }
    status=caption(paper,@"",14,560,254,11,YES);
    status.textColor=copper();
    help=caption(paper,@"Drag an object to move it. Hold Shift for depth. Option-drag to orbit.",14,581,254,11);
    help.frame=NSMakeRect(14,579,254,44);help.maximumNumberOfLines=3;
    help.lineBreakMode=NSLineBreakByWordWrapping;
    return self;
}
- (void)updateCopies:(const solid::Body&)body {
    if(body.visible && body.count()>1)
        status.stringValue=[NSString stringWithFormat:local(simd_reduce_min(body.pitch())<4.f/128?
             @"%u copies  ·  check grid spacing":@"%u fixed copies   /   size spans array"),body.count()];
}
- (void)setPose:(const solid::Body&)body {
    [self updateCopies:body];
    for(int i=0;i<9;++i){
        float v=(i<3?body.center:i<6?body.size:body.degrees)[i%3];
        sliders[i].floatValue=v;
        fields[i].stringValue=[NSString stringWithFormat:i<6?@"%.4f":@"%.2f",v];
    }
}
- (void)refresh:(const EditSession&)edit scene:(Scene&)scene {
    const auto& bodies=scene.bodies();
    bool selected=edit.focus>=0 && edit.focus<int(bodies.size());
    bool more=bodies.size()<solid::capacity;
    count.stringValue=[NSString stringWithFormat:@"%zu / %d",bodies.size(),solid::capacity];
    undo.enabled=!edit.undo.empty();redo.enabled=!edit.redo.empty();
    load.enabled=more && !edit.importing;
    open.enabled=cases.enabled=!edit.importing;
    link.accented=edit.link;
    [link configure:edit.link?@"link":@"link.badge.plus" text:@"" help:@"Constrain proportions"];
    [link setAccessibilityValue:@(edit.link)];
    clear.enabled=aim.enabled=hide.enabled=choice.enabled=link.enabled=selected;
    copyObject.enabled=selected && more;
    [choice removeAllItems];
    for(int j=0;j<int(bodies.size());++j)[choice addItemWithTitle:bodyName(bodies[j],j)];
    if(selected)[choice selectItemAtIndex:edit.focus];
    else [choice addItemWithTitle:local(@"No object")];
    const solid::Body* body=selected?&bodies[edit.focus]:nullptr;
    [hide configure:body&&!body->visible?@"eye.slash":@"eye" text:@"" help:@"Disable or enable"];
    for(int i=0;i<5;++i){
        paints[i].enabled=selected;
        paints[i].chosen=selected && body->material==i;
        [paints[i] setAccessibilityValue:@(paints[i].chosen)];
        paints[i].needsDisplay=YES;
        tiles[i].enabled=more;
    }
    for(int i=0;i<9;++i)sliders[i].enabled=fields[i].enabled=selected;
    for(int i=0;i<3;++i){
        repeats[i].enabled=selected;
        repeats[i].integerValue=body?body->grid[i]:1;
    }
    if(body)[self setPose:*body];
    else for(int i=0;i<9;++i){sliders[i].floatValue=0;fields[i].stringValue=@"—";}
    [load configure:@"plus.viewfinder" text:edit.importing?@"Reading model…":@"Import OBJ / STL…" help:@"Drop a file or choose a mesh"];
    status.stringValue=local(edit.importing?@"Building the distance field…":
        !more?@"Object limit reached":!body?@"Pick a shape or drop a model here":
        !body->visible?@"Disabled in flow and view":body->mesh?
            (body->mesh->shell?@"Mesh  ·  includes a thickened shell":@"Mesh  ·  filled volume"):
            @"Fixed wall   /   closed faces");
    if(body && !edit.importing)[self updateCopies:*body];
}
@end
