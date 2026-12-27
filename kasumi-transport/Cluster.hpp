#pragma once
#include "Contact.hpp"

// All terms except correction.zw are joules, summed over bodies. An
// individual body's D(local) may be negative. Only the total is bounded.
struct ClusterLedger {
    float4 loss;       // D(degree), D(local), rebound loss, friction loss
    float4 correction; // overlap work, wall loss, changed edge count, max t
    float4 check;      // baseline pair work, local pair work, t*C/2, |delta|^2/2
};
static_assert(sizeof(ClusterLedger)==48);

// A Contact-compatible encoder. Use the same tracked queue for successive
// steps. Buffers returned below are valid only until this encoder is reused.
// Pass correct=false to execute the unmodified ctApply kernel instead.
class Cluster final {
    using Buffer=id<MTLBuffer>;
    using Pipeline=id<MTLComputePipelineState>;
    ContactParams p_;
    NSUInteger n_,bins_=1;
    Buffer heads_,links_,rows_,diagnostics_,proposals_,ledger_,active_;
    Pipeline insert_,sort_,find_,degree_,predict_,plan_,resolve_;
    bool audit_,grouped_,hasLedger_=false;
public:
    Cluster(id<MTLDevice> dev,id<MTLLibrary> lib,ContactParams p,bool audit=false,bool grouped=true)
        :p_(p),n_(p.bins.w),audit_(audit),grouped_(grouped){
        if(!dev || !lib || !n_ || n_>0xffffff || !(p.law.x>0 && p.law.y>=0 &&
            p.law.z>=0 && p.law.z<=1 && p.law.w>=0 && p.law.w<=1))
            throw std::invalid_argument("Invalid cluster device, library, count or law");
        for(int k=0;k<4;++k){
            if(!std::isfinite(p.law[k]) || !std::isfinite(p.box[k]) || p.box[k]<=0)
                throw std::invalid_argument("Invalid cluster domain, time step or material");
            if(k==3)break;
            auto n=p.bins[k];
            if(!n || n>0xffffff || n<std::ceil(p.box[k]/p.law.x) || bins_>0xffffffffu/n)
                throw std::invalid_argument("Invalid cluster bin coverage");
            bins_*=n;
        }
        auto alloc=[&](NSUInteger bytes,NSString* label,bool shared=false){
            if(bytes>dev.maxBufferLength)throw std::invalid_argument("Cluster buffer too large");
            Buffer x=[dev newBufferWithLength:bytes options:
                shared?MTLResourceStorageModeShared:MTLResourceStorageModePrivate];
            if(!x)throw std::runtime_error("Cluster allocation failed");
            x.label=label;
            return x;
        };
        heads_=alloc((bins_+1)*sizeof(uint32_t),@"Cluster bin heads");
        links_=alloc(n_*sizeof(uint32_t),@"Cluster bin links");
        rows_=alloc(n_*sizeof(uint4),@"Cluster rows");
        diagnostics_=alloc(n_*sizeof(float4),@"Cluster diagnostics",true);
        proposals_=alloc(n_*2*sizeof(float4),@"Degree proposal");
        ledger_=alloc((audit_?n_:1)*sizeof(ClusterLedger),@"Cluster ledger",audit_);
        active_=alloc((grouped_?n_:1)*3*sizeof(float4),@"Eligible contact groups");
        auto load=[&](NSString* name){
            auto f=[lib newFunctionWithName:name];
            if(!f)throw std::runtime_error(name.UTF8String);
            NSError* error=nil;
            auto x=[dev newComputePipelineStateWithFunction:f error:&error];
            if(!x)throw std::runtime_error(error?error.localizedDescription.UTF8String:"Cluster pipeline");
            return x;
        };
        insert_=load(@"ctInsert");sort_=load(@"ctSort");find_=load(@"ctFind");
        degree_=load(@"ctApply");predict_=load(@"clPredict");resolve_=load(@"clResolve");plan_=load(@"clPlan");
    }
    Cluster(const Cluster&)=delete;
    Cluster& operator=(const Cluster&)=delete;

    void step(id<MTLCommandBuffer> cb,Buffer input,Buffer output,float dt=0,bool correct=true){
        if(!cb || input==output || input.length<n_*sizeof(Grain) || output.length<n_*sizeof(Grain))
            throw std::invalid_argument("Cluster requires separate input and output arrays");
        ContactParams p=p_;
        if(dt!=0.f){
            if(!(dt>0.f && std::isfinite(dt)))throw std::invalid_argument("Invalid cluster step");
            p.box.w=dt;
        }
        hasLedger_=audit_ && correct;
        auto b=[cb blitCommandEncoder];
        [b fillBuffer:heads_ range:NSMakeRange(0,heads_.length) value:0];
        [b fillBuffer:output range:NSMakeRange(0,sizeof(uint32_t)) value:0];
        [b endEncoding];
        auto e=[cb computeCommandEncoder];
        e.label=@"Simultaneous rigid contact";
        auto pass=[&](Pipeline pipe,NSUInteger count){
            [e setComputePipelineState:pipe];
            [e dispatchThreads:MTLSizeMake(count,1,1) threadsPerThreadgroup:
                MTLSizeMake(std::min(NSUInteger(128),pipe.maxTotalThreadsPerThreadgroup),1,1)];
        };
        [e setBuffer:input offset:0 atIndex:0];[e setBuffer:heads_ offset:0 atIndex:1];
        [e setBuffer:links_ offset:0 atIndex:2];[e setBytes:&p length:sizeof(p) atIndex:3];
        pass(insert_,n_);
        [e setBuffer:heads_ offset:0 atIndex:0];[e setBuffer:links_ offset:0 atIndex:1];
        [e setBuffer:output offset:0 atIndex:5];
        pass(sort_,bins_);
        [e setBuffer:input offset:0 atIndex:0];[e setBuffer:heads_ offset:0 atIndex:1];
        [e setBuffer:rows_ offset:0 atIndex:4];[e setBuffer:diagnostics_ offset:0 atIndex:6];
        pass(find_,n_);
        if(correct){
            uint32_t audit=audit_?1:0, grouped=grouped_?1:0;
            [e setBuffer:proposals_ offset:0 atIndex:7];
            [e setBuffer:active_ offset:0 atIndex:10];
            [e setBytes:&grouped length:sizeof(grouped) atIndex:11];
            pass(predict_,n_);
            if(grouped_)pass(plan_,n_);
            [e setBuffer:ledger_ offset:0 atIndex:8];
            [e setBytes:&audit length:sizeof(audit) atIndex:9];
            pass(resolve_,n_);
        }else pass(degree_,n_);
        [e endEncoding];
    }
    Buffer diagnostics()const{return diagnostics_;}
    Buffer ledger()const{return hasLedger_?ledger_:nil;}
};
