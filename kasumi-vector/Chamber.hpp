#pragma once
#import <Foundation/Foundation.h>
#include "Render.hpp"
#include <bit>
#include <cstring>

// A chamber is an experiment's initial condition, not a GPU checkpoint.
// All imported fields live in the file. Reading never follows a reference.
namespace solid {
struct Chamber {
    Layout bodies;
    V heater={0,0,1};        // x, z, power
    V camera={.18f,.14f,1};  // yaw, pitch in radians, zoom
    bool automatic=false;
    void check()const{
        validate(bodies);
        auto between=[](float x,float a,float b){return a<=x && x<=b;};
        if(!between(heater.x,-.57f,.57f)||!between(heater.y,-.21f,.21f)||!between(heater.z,0.f,1.5f)||
           !between(camera.x,-.62f,.62f)||!between(camera.y,.03f,.42f)||!between(camera.z,.8f,1.65f))
            throw std::invalid_argument("Heater or camera is outside its range");
    }
    void install(Scene& scene)const{
        check();
        scene.setBodies(bodies);
        scene.x=heater.x;scene.z=heater.y;scene.heat=heater.z;
        scene.yaw=camera.x;scene.pitch=camera.y;scene.zoom=camera.z;
        scene.automatic=automatic;
        scene.selected=-1;
        scene.reset();
    }
    static Chamber snapshot(const Scene& scene){
        return {scene.bodies(),{scene.x,scene.z,scene.heat},{scene.yaw,scene.pitch,scene.zoom},scene.automatic};
    }
};

inline Chamber preset(int index){
    Chamber out;
    auto& list=out.bodies;
    auto add=[&](Kind kind,V center,V size,V angles,int material){
        Body b=initial(kind);
        b.center=center;b.size=size;b.degrees=angles;b.material=material;
        list.push_back(b);
    };
    switch(index){
    case 0:break;
    case 1:list.push_back(initial(Kind::Ball));break;
    case 2:
        add(Kind::Block,V{-.27f,.39f,0},V{.55f,.057f,.50f},V{0,0,-24},1);
        add(Kind::Block,V{ .27f,.39f,0},V{.55f,.057f,.50f},V{0,0,24},1);
        add(Kind::Ball,V{0,.63f,0},V{.175f,.175f,.175f},V{0,0,0},0);
        break;
    case 3:
        add(Kind::Tube,V{-.026f,.34f,0},V{.32f,.31f,.32f},V{0,0,15},0);
        add(Kind::Ring,V{-.11f,.67f,0},V{.48f,.48f,.48f},V{18,0,-28},1);
        break;
    case 4:
        add(Kind::Cylinder,V{-.23f,.24f,0},V{.086f,.48f,.086f},V{0,0,0},2);
        add(Kind::Cylinder,V{ .23f,.24f,0},V{.086f,.48f,.086f},V{0,0,0},2);
        add(Kind::Block,V{0,.508f,0},V{.64f,.065f,.28f},V{0,0,0},0);
        break;
    case 5:case 6:{
        bool dense=index==6;
        Body b=initial(Kind::Ball);
        b.size=dense?V{1.5f,.75f,.75f}:V{1.125f,.375f,.5625f};
        b.grid=dense?Tiling{48,24,24}:Tiling{12,4,6};
        b.center={0,dense?.5625f:.5f,0};
        list.push_back(b);
        break;
    }
    default:throw std::invalid_argument("Unknown experiment");
    }
    return out;
}

namespace file {
static_assert(std::endian::native==std::endian::little);
constexpr NSUInteger maxLength=64*1024*1024;
inline void require(bool ok){
    if(!ok)throw std::invalid_argument("Invalid KASUMI layout");
}
inline NSArray<NSString*>* kinds(){return @[@"ball",@"box",@"cylinder",@"ring",@"tube",@"mesh"];}
inline NSArray* triple(V v){return @[@(v.x),@(v.y),@(v.z)];}
inline float number(id value){
    require([value isKindOfClass:NSNumber.class] && CFGetTypeID((__bridge CFTypeRef)value)!=CFBooleanGetTypeID());
    float x=[value floatValue];
    require(std::isfinite(x));
    return x;
}
inline bool flag(id value){
    require([value isKindOfClass:NSNumber.class] && CFGetTypeID((__bridge CFTypeRef)value)==CFBooleanGetTypeID());
    return [value boolValue];
}
inline V vector(id value){
    require([value isKindOfClass:NSArray.class] && [value count]==3);
    return {number(value[0]),number(value[1]),number(value[2])};
}
inline NSData* encode(const Chamber& c){
    c.check();
    auto objects=[NSMutableArray array];
    for(const auto& b:c.bodies){
        auto label=[NSString stringWithUTF8String:b.label.c_str()];
        require(label && label.length<=255 && b.label.size()==[label lengthOfBytesUsingEncoding:NSUTF8StringEncoding]);
        NSMutableDictionary* item=[@{@"shape":kinds()[int(b.kind)],@"center":triple(b.center),@"size":triple(b.size),
                     @"degrees":triple(b.degrees),@"material":@(b.material),@"visible":@(b.visible),
                     @"label":label} mutableCopy];
        if(b.count()>1)item[@"grid"]=@[@(b.grid[0]),@(b.grid[1]),@(b.grid[2])];
        if(b.mesh){
            auto data=[NSData dataWithBytes:b.mesh->samples.data() length:meshVoxels*sizeof(int16_t)];
            item[@"sdf96"]=[data base64EncodedStringWithOptions:0];
            item[@"shell"]=@(b.mesh->shell);
        }
        [objects addObject:item];
    }
    auto doc=@{@"format":@"KASUMI/1",@"objects":objects,@"heater":triple(c.heater),
               @"camera":triple(c.camera),@"automatic":@(c.automatic)};
    // Decimal round trips must preserve the original Metal float coordinates.
    auto data=[NSJSONSerialization dataWithJSONObject:doc options:NSJSONWritingPrettyPrinted|NSJSONWritingSortedKeys|NSJSONWritingWithoutEscapingSlashes error:nil];
    require(data && data.length<=maxLength);
    return data;
}
inline Chamber decode(NSData* data){
    require(data && data.length<=maxLength);
    NSDictionary* doc=[NSJSONSerialization JSONObjectWithData:data options:0 error:nil];
    require([doc isKindOfClass:NSDictionary.class] && [@"KASUMI/1" isEqual:doc[@"format"]]);
    Chamber c;
    c.heater=vector(doc[@"heater"]);
    c.camera=vector(doc[@"camera"]);
    c.automatic=flag(doc[@"automatic"]);
    NSArray* items=doc[@"objects"];
    require([items isKindOfClass:NSArray.class] && items.count<=capacity);
    for(NSDictionary* d in items){
        require([d isKindOfClass:NSDictionary.class] && [d[@"shape"] isKindOfClass:NSString.class]);
        NSUInteger index=[kinds() indexOfObject:d[@"shape"]];
        require(index!=NSNotFound);
        Body b;
        b.kind=Kind(index);
        b.center=vector(d[@"center"]);b.size=vector(d[@"size"]);b.degrees=vector(d[@"degrees"]);
        float m=number(d[@"material"]);
        require(0<=m && m<finishes && m==std::floor(m));
        b.material=int(m);
        b.visible=flag(d[@"visible"]);
        NSString* name=d[@"label"]?:@"";
        require([name isKindOfClass:NSString.class] && name.length<=255 && name.UTF8String &&
                [name rangeOfCharacterFromSet:NSCharacterSet.controlCharacterSet].location==NSNotFound);
        b.label=name.UTF8String;
        if(d[@"grid"]){
            V counts=vector(d[@"grid"]);
            for(int j=0;j<3;++j){
                require(counts[j]>=1 && counts[j]<=rowLimit && counts[j]==std::floor(counts[j]));
                b.grid[j]=unsigned(counts[j]);
            }
        }
        if(b.kind==Kind::Mesh){
            NSString* encoded=d[@"sdf96"];
            require([encoded isKindOfClass:NSString.class] && encoded.length==((meshVoxels*2+2)/3)*4);
            auto field=std::make_shared<Field>();
            field->shell=flag(d[@"shell"]);
            auto raw=[[NSData alloc] initWithBase64EncodedString:encoded options:0];
            require(raw.length==meshVoxels*sizeof(int16_t));
            field->samples.resize(meshVoxels);
            std::memcpy(field->samples.data(),raw.bytes,raw.length);
            auto range=std::minmax_element(field->samples.begin(),field->samples.end());
            require(*range.first<0 && *range.second>0);
            b.mesh=field;
        }else require(!d[@"sdf96"]&&!d[@"shell"]);
        c.bodies.push_back(std::move(b));
    }
    c.check();
    return c;
}
inline Chamber read(NSURL* url){
    require(url.isFileURL);
    NSNumber* size=nil;
    require([url getResourceValue:&size forKey:NSURLFileSizeKey error:nil] && size && size.unsignedLongLongValue<=maxLength);
    return decode([NSData dataWithContentsOfURL:url options:NSDataReadingMappedIfSafe error:nil]);
}
inline void write(NSURL* url,const Chamber& c){
    if(!url.isFileURL || ![encode(c) writeToURL:url options:NSDataWritingAtomic error:nil])
        throw std::runtime_error("Could not write KASUMI layout");
}
} // namespace file
} // namespace solid
