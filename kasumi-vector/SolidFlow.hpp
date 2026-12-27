#pragma once
#import <Metal/Metal.h>
#include "Solids.hpp"
#include <initializer_list>

// The regular-box Dual tables do not apply once a face has closed.
// Use a pressure hierarchy built from the actual open faces instead.
class SolidFlow final {
    using Tex=id<MTLTexture>;
    using PSO=id<MTLComputePipelineState>;
    using Encoder=id<MTLComputeCommandEncoder>;
    struct Level { Tex mask=nil, a=nil, b=nil; };
    struct Cache {
        std::weak_ptr<const solid::Field> owner;
        Tex texture=nil;
    };
    std::vector<Cache> meshes;
    std::vector<Level> grid;
    id<MTLDevice> device;
    PSO primitives,combine,faces,margin,coarsen,clip;
    PSO predict,confine,rhs,bottom,relax,restrictPS,prolong,project,transport,correct;
    Tex field,other,auxiliary,tracer=nil,extra=nil;
    Tex volume(int h,MTLPixelFormat format){
        auto d=[MTLTextureDescriptor new];
        d.textureType=MTLTextureType3D;
        d.storageMode=MTLStorageModePrivate;
        d.usage=MTLTextureUsageShaderRead|MTLTextureUsageShaderWrite;
        d.pixelFormat=format;
        d.width=h*3/2;d.height=h;d.depth=h*3/4;
        auto t=[device newTextureWithDescriptor:d];
        if(!t)throw std::runtime_error("Cannot allocate obstacle grid");
        return t;
    }
    Tex upload(const std::shared_ptr<const solid::Field>& source){
        using namespace solid;
        for(const auto& m:meshes)if(m.owner.lock()==source)return m.texture;
        auto d=[MTLTextureDescriptor new];
        d.textureType=MTLTextureType3D;
        d.storageMode=MTLStorageModeShared;
        d.pixelFormat=MTLPixelFormatR16Snorm;
        d.usage=MTLTextureUsageShaderRead;
        d.width=d.height=d.depth=meshSide;
        auto t=[device newTextureWithDescriptor:d];
        if(!t)throw std::runtime_error("Cannot allocate imported model");
        [t replaceRegion:MTLRegionMake3D(0,0,0,meshSide,meshSide,meshSide) mipmapLevel:0 slice:0
          withBytes:source->samples.data() bytesPerRow:2*meshSide bytesPerImage:2*meshSide*meshSide];
        meshes.push_back({source,t});
        return t;
    }
    static void pass(Encoder e,PSO k,Tex dst,std::initializer_list<Tex> args){
        [e setComputePipelineState:k];
        NSUInteger i=0;
        for(Tex t:args)[e setTexture:t atIndex:i++];
        [e dispatchThreads:MTLSizeMake(dst.width,dst.height,dst.depth)
            threadsPerThreadgroup:MTLSizeMake(8,4,4)];
    }
    void makeFaces(Encoder e,Tex dst,Tex tmp){
        pass(e,faces,tmp,{field,tmp});
        for(uint32_t axis=0;axis<3;++axis){
            [e setBytes:&axis length:sizeof(axis) atIndex:1];
            pass(e,margin,dst,{tmp,dst});
            std::swap(tmp,dst);
        }
    }
    void smooth(Encoder e,Level& g,int count){
        for(int i=0;i<count;++i){
            float omega=i%2?.56f:1.52f;
            [e setBytes:&omega length:sizeof(omega) atIndex:1];
            pass(e,relax,g.b,{g.a,g.mask,g.b});
            std::swap(g.a,g.b);
        }
    }
    void vcycle(Encoder e){
        for(size_t i=0;i+1<grid.size();++i){
            auto& g=grid[i];auto& next=grid[i+1];
            smooth(e,g,2);
            pass(e,restrictPS,next.a,{g.a,g.mask,next.a});
        }
        auto& last=grid.back();
        [e setComputePipelineState:bottom];
        [e setTexture:last.a atIndex:0];[e setTexture:last.mask atIndex:1];[e setTexture:last.b atIndex:2];
        [e dispatchThreadgroups:MTLSizeMake(1,1,1) threadsPerThreadgroup:MTLSizeMake(512,1,1)];
        std::swap(last.a,last.b);
        for(size_t i=grid.size()-1;i>0;--i){
            auto& g=grid[i-1];
            pass(e,prolong,g.b,{g.a,grid[i].a,g.b,grid[i].mask});
            std::swap(g.a,g.b);
            smooth(e,g,2);
        }
    }
public:
    SolidFlow(id<MTLDevice> dev,id<MTLLibrary> lib,int n,int t):device(dev){
        auto pipe=[&](NSString* name){
            auto f=[lib newFunctionWithName:name];
            if(!f)throw std::runtime_error(name.UTF8String);
            NSError* err=nil;
            auto k=[device newComputePipelineStateWithFunction:f error:&err];
            if(!k)throw std::runtime_error(err.localizedDescription.UTF8String);
            return k;
        };
        primitives=pipe(@"solidPrimitives");combine=pipe(@"solidMesh");
        faces=pipe(@"solidFaces");margin=pipe(@"solidMargin");
        coarsen=pipe(@"solidCoarsen");clip=pipe(@"solidClip");
        predict=pipe(@"solidPredict");confine=pipe(@"solidConfine");
        bottom=pipe(@"solidBottom");
        if(bottom.maxTotalThreadsPerThreadgroup<512)throw std::runtime_error("Solid solver needs 512 threads");
        rhs=pipe(@"flowRHS");relax=pipe(@"solidRelax");restrictPS=pipe(@"solidRestrict");
        prolong=pipe(@"solidProlong");project=pipe(@"solidProject");
        transport=pipe(@"solidTransport");correct=pipe(@"solidCorrect");
        field=volume(n,MTLPixelFormatRG16Float);
        other=volume(n,MTLPixelFormatRG16Float);
        auxiliary=volume(n,MTLPixelFormatRGBA8Snorm);
        if(t){
            tracer=volume(t,MTLPixelFormatRGBA8Snorm);
            extra=volume(t,MTLPixelFormatRGBA8Snorm);
        }
        for(int h=n;;h/=2){
            grid.push_back({volume(h,h==n?MTLPixelFormatRGBA8Snorm:MTLPixelFormatRGBA16Float),
                            volume(h,MTLPixelFormatRG32Float),volume(h,MTLPixelFormatRG32Float)});
            if(h<=12)break;
        }
    }

    void rebuild(id<MTLCommandBuffer> cb,const solid::Layout& bodies){
        using namespace solid;
        std::array<Instance,capacity> items={};
        uint32_t count=0;
        std::vector<std::pair<Instance,Tex>> models;
        std::erase_if(meshes,[](const Cache& m){return m.owner.expired();});
        for(size_t i=0;i<bodies.size();++i){
            const Body& b=bodies[i];
            if(!b.visible)continue;
            if(b.mesh)models.emplace_back(place(b,int(i)),upload(b.mesh));
            else items[count++]=place(b,int(i));
        }
        auto e=[cb computeCommandEncoder];
        e.label=@"Solid boundaries and face conductance";
        [e setBytes:items.data() length:sizeof(items) atIndex:1];
        [e setBytes:&count length:sizeof(count) atIndex:2];
        pass(e,primitives,field,{field});
        for(const auto& [pose,model]:models){
            [e setBytes:&pose length:sizeof(pose) atIndex:1];
            pass(e,combine,other,{field,model,other});
            std::swap(field,other);
        }
        makeFaces(e,grid[0].mask,auxiliary);
        if(tracer)makeFaces(e,tracer,extra);
        for(size_t j=1;j<grid.size();++j)
            pass(e,coarsen,grid[j].mask,{grid[j-1].mask,grid[j].mask});
        [e endEncoding];
    }
    Tex distanceField()const{return field;}
    Tex openings()const{return grid.front().mask;}
    Tex passiveOpenings()const{return tracer;}
    Tex pressure()const{return grid.front().a;}
    void clearCovered(id<MTLCommandBuffer> cb,Tex v,Tex vout,Tex dye,Tex dout,Tex fine,Tex fout) {
        auto e=[cb computeCommandEncoder];
        e.label=@"Clear newly covered volume";
        uint32_t face=1;
        [e setBytes:&face length:sizeof(face) atIndex:1];
        pass(e,clip,vout,{openings(),v,vout});
        face=0;
        [e setBytes:&face length:sizeof(face) atIndex:1];
        pass(e,clip,dout,{openings(),dye,dout});
        if(tracer)pass(e,clip,fout,{tracer,fine,fout});
        [e endEncoding];
    }
    void step(Encoder e,Tex v,Tex next,Tex temp,Tex dye,Tex out,Tex fine,Tex fout,Tex predicted){
        Tex open=openings();
        pass(e,predict,next,{v,dye,next,temp,open});
        pass(e,confine,v,{next,temp,v,open});
        pass(e,rhs,grid.front().a,{v,grid.front().a});
        for(int i=0;i<5;++i)vcycle(e);
        pass(e,project,next,{v,grid.front().a,open,next});
        pass(e,transport,temp,{next,dye,temp,open});
        pass(e,correct,out,{next,dye,temp,out,open});
        if(tracer){
            pass(e,transport,predicted,{next,fine,predicted,tracer});
            pass(e,correct,fout,{next,fine,predicted,fout,tracer});
        }
    }
};
