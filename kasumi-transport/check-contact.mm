// Standalone tests of the same Metal kernels used by the transport driver.
// No fluid, body forces or stored reference trajectory enter these tests.
#include "Contact.hpp"
#include <array>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstring>
#include <memory>
#include <numbers>
#include <string>
#include <vector>

namespace {
using D=simd_double3;
using M=simd_double3x3;
using Grains=std::vector<Grain>;
using Buffer=id<MTLBuffer>;
using Clock=std::chrono::steady_clock;

void check(bool ok,const std::string& message){
    if(!ok)throw std::runtime_error(message);
}
D v(float4 x){return {x.x,x.y,x.z};}
float4 four(D x,float last){return {float(x.x),float(x.y),float(x.z),last};}
D axis(int i){D n={};n[i]=1;return n;}
D unit(D x){return x/simd_length(x);}
double norm2(D x){return simd_dot(x,x);}
M spectral(D n,double perpendicular,double parallel){
    M a;
    for(int i=0;i<3;++i)
        a.columns[i]=perpendicular*axis(i)+(parallel-perpendicular)*n[i]*n;
    return a;
}
Grain grain(D x,D u={},D n={0,1,0},D l={},double a=.04,double c=.036,double rho=1000){
    return {four(x,a),four(u,rho),four(unit(n),c),four(l,19)};
}
ContactParams params(unsigned count,float correction=0){
    return {{20,20,20,count},{2,2,2,.003f},{.1f,.2f,.05f,correction}};
}

struct Particle {
    D x,u,n,l;
    double a,c,m;
    M shape,inv;
    void matrices(){
        shape=spectral(n,a*a,c*c);
        inv=simd_inverse(spectral(n,(a*a+c*c)/5,2*a*a/5));
    }
    explicit Particle(Grain g):x(v(g.x)),u(v(g.u)),n(unit(v(g.n))),l(v(g.ell)),
        a(g.x.w),c(g.n.w),m(4*std::numbers::pi/3*a*a*c*g.u.w){matrices();}
    D support(D w)const{
        D p=simd_mul(shape,w);
        return p/std::sqrt(simd_dot(w,p));
    }
    D velocity(D r)const{return u+simd_cross(simd_mul(inv,l),r);}
    double energy(D vel,D ell)const{
        return .5*m*(norm2(vel)+simd_dot(ell,simd_mul(inv,ell)));
    }
    double kinetic()const{return energy(u,l);}
    double normalMassInverse(D r,D n)const{
        D t=simd_cross(r,n);
        return (1.+simd_dot(t,simd_mul(inv,t)))/m;
    }
    void push(D r,D j){
        u+=j/m;
        l+=simd_cross(r,j)/m;
    }
};

// Independent oracle. Enumerate every pair, with no spatial bins or bounding
// sphere rejection. Bisect the derivative of t(1-t) d^T C^-1 d in double
// using a general 3-by-3 inverse. Use the optimum value for classification.
struct Pair {int i,j;D n;double depth;};
Pair geometry(const Particle& a,const Particle& b,int i,int j){
    D d=b.x-a.x;
    check(norm2(d)>0,"oracle requires distinct centres");
    double lo=0,hi=1,lambda=0;
    D w={};
    for(int k=0;k<56;++k){
        lambda=.5*(lo+hi);
        M c;
        for(int q=0;q<3;++q)c.columns[q]=(1-lambda)*a.shape.columns[q]+lambda*b.shape.columns[q];
        w=simd_mul(simd_inverse(c),d);
        double f=(1-2*lambda)*simd_dot(w,d)
            -lambda*(1-lambda)*simd_dot(w,simd_mul(b.shape,w)-simd_mul(a.shape,w));
        if(f>0)lo=lambda;else hi=lambda;
    }
    if(lambda*(1-lambda)*simd_dot(w,d)>=1)return {i,j,{},0};
    D n=unit(w);
    double depth=simd_dot(n,a.support(n)+b.support(n)-d);
    check(depth>=-1.e-12,"PW sign inconsistency");
    return {i,j,n,depth};
}
struct Delta { D u={},l={};double separate=0; };
struct Budget {
    double in=0,out=0,rebound=0,friction=0,correction=0,consensus=0,wall=0,cap=0,correctionLimit=0;
    double predicted()const{return in-rebound-friction+correction-consensus-wall;}
};
// CPU-only experiment. For each body use the row sums of the absolute
// Gram matrix of its normalized incident kicks in the kinetic metric.
// Combining the two ends gives a common scalar for action and reaction.
struct Alternative {
    struct End{size_t body;D u,l;double cost,row;};
    std::vector<std::vector<size_t>> incident;
    std::vector<End> end;
    std::vector<double> pairWork;
    std::vector<Delta> sum;
    double loss=0,work=0,finalK=0;
    int larger=0;
    explicit Alternative(size_t n):incident(n),sum(n){}
    void add(size_t i,size_t j,const Particle& a,const Particle& b,const std::vector<Particle>& before){
        auto put=[&](size_t idx,const Particle& p){
            D du=p.u-before[idx].u,dl=p.l-before[idx].l;
            incident[idx].push_back(end.size());
            end.push_back({idx,du,dl,p.energy(du,dl),1.});
        };
        put(i,a);put(j,b);
        pairWork.push_back(a.kinetic()+b.kinetic()-before[i].kinetic()-before[j].kinetic());
    }
    void verify(const std::vector<Particle>& before,double start){
        for(size_t i=0;i<before.size();++i){
            const auto& list=incident[i];const auto& p=before[i];
            for(auto k:list){
                auto& a=end[k];
                // Use the degree bound when computing every cross term is
                // too expensive. No contacts are removed.
                if(list.size()>32){a.row=list.size();continue;}
                if(a.cost==0)continue;
                D w=simd_mul(p.inv,a.l);
                for(auto j:list)if(j!=k && end[j].cost>0){
                    const auto& b=end[j];
                    double dot=.5*p.m*(simd_dot(a.u,b.u)+simd_dot(w,b.l));
                    a.row+=std::abs(dot)/std::sqrt(a.cost*b.cost);
                }
            }
        }
        for(size_t k=0;k<pairWork.size();++k){
            const auto& a=end[2*k];const auto& b=end[2*k+1];
            double reference=1./std::max(incident[a.body].size(),incident[b.body].size());
            double denom=a.row*a.cost+b.row*b.cost;
            double scale=denom>0?(a.cost+b.cost)/denom:reference;
            check(scale>=reference-1.e-14 && scale<=1+1.e-14,"alternative weight bounds");
            larger+=scale>reference+1.e-14;
            auto put=[&](const End& src){
                auto& s=sum[src.body];
                s.u+=scale*src.u;s.l+=scale*src.l;
                s.separate+=src.row*scale*scale*src.cost;
            };
            put(a);put(b);
            work+=scale*pairWork[k];
        }
        for(size_t i=0;i<before.size();++i){
            const auto& p=before[i];const auto& s=sum[i];
            double difference=s.separate-p.energy(s.u,s.l);
            check(difference>=-1.e-12*(1+s.separate),"negative alternative dissipation");
            loss+=difference;
            finalK+=p.energy(p.u+s.u,p.l+s.l);
        }
        check(std::abs(finalK-(start+work-loss))<=1.e-11*(1+start+finalK),"alternative energy identity");
    }
};
// A second CPU-only experiment has a stronger guarantee. Group active
// impulses, then search along the existing update direction. Within each
// connected component A*s-B*s^2 is the exact many-body dissipation.
struct Rescale {
    double loss=0,work=0,finalK=0;
    size_t active=0,changed=0;
    void verify(const std::vector<Particle>& before,const std::vector<Delta>& base,
                const Alternative& input,double start,bool unbiased){
        struct Component {double a=0,b=0,work=0,cap=INFINITY,scale=1;};
        std::vector<Component> totals(before.size());
        std::vector<size_t> index(before.size());
        for(size_t i=0;i<index.size();++i)index[i]=i;
        auto find=[&](size_t i){
            while(index[i]!=i){
                index[i]=index[index[i]];
                i=index[i];
            }
            return i;
        };
        auto each=[&](auto process){
            for(size_t k=0;k<input.pairWork.size();++k){
                auto& a=input.end[2*k];auto& b=input.end[2*k+1];
                if(a.cost+b.cost>0)process(a.body,b.body,input.pairWork[k]);
            }
        };
        each([&](size_t i,size_t j,double){
            auto a=find(i),b=find(j);
            index[std::max(a,b)]=std::min(a,b);
        });
        each([&](size_t i,size_t j,double w){
            double d=std::max(input.incident[i].size(),input.incident[j].size());
            auto& c=totals[find(i)];
            c.work+=w/d;
            c.cap=std::min(c.cap,d);
        });
        for(size_t i=0;i<before.size();++i){
            auto& c=totals[find(i)];
            c.a+=base[i].separate;
            c.b+=before[i].energy(base[i].u,base[i].l);
        }
        for(auto& c:totals)if(c.a>0){
            ++active;
            if(c.b>0 && (unbiased || c.work<=0)){
                double s=std::min(c.a/c.b,c.cap);
                // Reject a cap that leaves us above the original loss.
                if(s>1 && c.a<=(s+1)*c.b)c.scale=s;
            }
            changed+=c.scale>1+1.e-12;
            double residual=c.scale*(c.a-c.scale*c.b);
            double eps=1.e-11*(1+c.a+c.b);
            check(c.scale>=1 && c.scale<=c.cap && residual>=-eps &&
                residual<=c.a-c.b+eps,"component dissipation bounds");
            check(c.scale*c.work<=std::max(0.,c.work)+eps,"positive work amplification");
            loss+=residual;work+=c.scale*c.work;
        }
        for(size_t i=0;i<before.size();++i){
            double s=totals[find(i)].scale;
            auto& p=before[i];
            finalK+=p.energy(p.u+s*base[i].u,p.l+s*base[i].l);
        }
        check(std::abs(finalK-(start+work-loss))<=1.e-11*(1+start+finalK),"component energy identity");
    }
};
struct Oracle {
    std::vector<Particle> pts;
    std::vector<int> degree,walls;
    std::vector<double> depth;
    std::vector<Pair> pairs;
    Budget budget;
    Alternative alternative;
    Rescale rescaled;
    explicit Oracle(const Grains& input,ContactParams config):
        degree(input.size()),walls(input.size()),depth(input.size()),alternative(input.size()){
        int n=int(input.size());
        for(auto g:input){pts.emplace_back(g);budget.in+=pts.back().kinetic();}
        for(int i=0;i<n;++i)for(int j=i+1;j<n;++j){
            Pair e=geometry(pts[i],pts[j],i,j);
            if(e.depth>0){
                ++degree[i];++degree[j];
                depth[i]=std::max(depth[i],e.depth);depth[j]=std::max(depth[j],e.depth);
                pairs.push_back(e);
            }
        }
        double mu=config.law.y,e=config.law.z,dt=config.box.w,stabilize=config.law.w;
        std::vector<Delta> updates(n);
        for(auto edge:pairs){
            int i=edge.i,j=edge.j;
            Particle a=pts[i],b=pts[j];
            D axis=edge.n;
            D contact=.5*(a.x+a.support(axis)+b.x-b.support(axis));
            D ra=contact-a.x,rb=contact-b.x;
            double weight=1./std::max(degree[i],degree[j]);
            auto eff=[&](D v){return a.normalMassInverse(ra,v)+b.normalMassInverse(rb,v);};
            double g=simd_dot(b.velocity(rb)-a.velocity(ra),axis);
            double k=eff(axis),target=stabilize*edge.depth/dt;
            double impulse=std::max(0.,target-g-e*std::min(g,0.))/k;
            a.push(ra,-impulse*axis);b.push(rb,impulse*axis);
            double afterNormal=a.kinetic()+b.kinetic();
            double rebound=.5*(1-e*e)*std::pow(std::min(0.,g),2)/k;
            budget.rebound+=weight*rebound;
            budget.correction+=weight*(afterNormal-pts[i].kinetic()-pts[j].kinetic()+rebound);
            // The speed-dependent correction bound stays finite even at e=1.
            double limit=target*(target-2*e*std::min(g,0.))/(2*k);
            budget.correctionLimit+=weight*limit;
            budget.cap+=weight*(e<1?std::min(limit,target*target/(2*k*(1-e*e))):limit);
            D relative=b.velocity(rb)-a.velocity(ra);
            D tangent=relative-simd_dot(relative,axis)*axis;
            if(norm2(tangent)>1.e-22){
                D t=unit(tangent);
                double magnitude=std::min(impulse*mu,simd_length(tangent)/eff(t));
                a.push(ra,magnitude*t);b.push(rb,-magnitude*t);
            }
            budget.friction+=weight*(afterNormal-a.kinetic()-b.kinetic());
            auto accumulate=[&](int index,const Particle& q){
                D du=q.u-pts[index].u,dl=q.l-pts[index].l;
                updates[index].u+=weight*du;updates[index].l+=weight*dl;
                updates[index].separate+=weight*q.energy(du,dl);
            };
            accumulate(i,a);accumulate(j,b);
            alternative.add(i,j,a,b,pts);
        }
        alternative.verify(pts,budget.in);
        rescaled.verify(pts,updates,alternative,budget.in,stabilize==0);
        check(rescaled.finalK<=budget.in+budget.cap+1.e-11*(1+budget.in+rescaled.finalK),
              "component correction cap");
        for(int i=0;i<n;++i){
            auto& q=pts[i];const auto& delta=updates[i];
            q.u+=delta.u;q.l+=delta.l;
            budget.consensus+=delta.separate-q.energy(delta.u,delta.l);
            q.x+=dt*q.u;
            if(norm2(q.l)>0){
                auto rotation=simd_quaternion(5*dt*simd_length(q.l)/(q.a*q.a+q.c*q.c),unit(q.l));
                q.n=unit(simd_act(rotation,q.n));q.matrices();
            }
            for(int j=0;j<3;++j){
                D n=axis(j);
                if(q.x[j]<.5*config.box[j])n=-n;
                D arm=q.support(n);
                double extent=std::abs(arm[j]);
                if(std::min(q.x[j],config.box[j]-q.x[j])>extent)continue;
                q.x[j]=n[j]<0?extent:config.box[j]-extent;
                ++walls[i];
                double s=simd_dot(q.velocity(arm),n);
                if(s<=0)continue;
                double before=q.kinetic();
                double impulse=(1+e)*s/q.normalMassInverse(arm,n);
                q.push(arm,-impulse*n);
                D v=q.velocity(arm);
                D tangent=v-simd_dot(v,n)*n;
                if(norm2(tangent)>1.e-22){
                    D t=unit(tangent);
                    double magnitude=std::min(impulse*mu,simd_length(tangent)/q.normalMassInverse(arm,t));
                    q.push(arm,-magnitude*t);
                }
                budget.wall+=before-q.kinetic();
            }
            budget.out+=q.kinetic();
        }
        double eps=1.e-11*(1+budget.in+budget.out);
        check(budget.rebound>=-eps && budget.friction>=-eps && budget.consensus>=-eps &&
              budget.wall>=-eps && budget.correction>=-eps,"energy term sign");
        check(budget.correction<=budget.correctionLimit+eps,"positive correction bound");
        check(std::isfinite(budget.cap) && budget.out<=budget.in+budget.cap+eps,"net energy bound");
        check(std::abs(budget.out-budget.predicted())<=eps,"independent energy identity");
    }
};

struct Resources{
    id<MTLDevice> device;
    id<MTLLibrary> lib;
    id<MTLCommandQueue> queue;
    explicit Resources(const char* path){
        device=MTLCreateSystemDefaultDevice();
        check(device!=nil,"no Metal device");
        NSError* err=nil;
        lib=[device newLibraryWithURL:[NSURL fileURLWithFileSystemRepresentation:path isDirectory:NO relativeToURL:nil] error:&err];
        if(!lib)throw std::runtime_error(err?err.localizedDescription.UTF8String:"Metal library");
        queue=[device newCommandQueue];
        check(queue!=nil,"no command queue");
    }
    Buffer buffer(NSUInteger bytes){
        auto b=[device newBufferWithLength:bytes options:MTLResourceStorageModeShared];
        check(b!=nil,"buffer allocation");return b;
    }
};
struct Run{
    Resources& gpu;
    Contact contact;
    Buffer a,b;
    size_t count;
    Run(Resources& r,ContactParams p):gpu(r),contact(r.device,r.lib,p),
        a(r.buffer(sizeof(Grain)*p.bins.w)),b(r.buffer(a.length)),count(p.bins.w){}
    void put(const Grains& v){
        check(v.size()==count,"input count");
        std::memcpy(a.contents,v.data(),a.length);
    }
    double step(float dt=0){
        @autoreleasepool{
            auto cmd=[gpu.queue commandBuffer];
            if(dt)contact.step(cmd,a,b,dt);else contact.step(cmd,a,b);
            [cmd commit];[cmd waitUntilCompleted];
            if(cmd.status!=MTLCommandBufferStatusCompleted)
                throw std::runtime_error(cmd.error?cmd.error.localizedDescription.UTF8String:"command buffer");
            std::swap(a,b);
            return (cmd.GPUEndTime-cmd.GPUStartTime)*1.e3;
        }
    }
    const Grain* bodies()const{return static_cast<const Grain*>(a.contents);}
    const float4* diag()const{return static_cast<const float4*>(contact.diagnostics().contents);}
    Grains get()const{return {bodies(),bodies()+count};}
};
struct Totals{
    D momentum={},angular={};
    double kinetic=0,pnorm=0,anorm=0;
    explicit Totals(const Grains& states){
        for(auto g:states){
            Particle p(g);
            D r=p.m*p.u, l=p.m*p.l+simd_cross(p.x,r);
            momentum+=r;angular+=l;
            pnorm+=simd_length(r);anorm+=simd_length(l);
            kinetic+=p.kinetic();
        }
    }
};
struct Comparison{
    double dx=0,du=0,dn=0,dl=0,depth=0,dk=0,dp=0,da=0;
    int64_t pairs=0,tests=0,walls=0;
    int degree=0,larger=0;
    double alternativeLoss=0,rescaledLoss=0,rescaledWork=0;
    size_t active=0,changed=0;
    double rebound=0,friction=0,correction=0,consensus=0,wall=0,cap=0,correctionLimit=0;
    void compare(const std::string& name,const Grains& input,const Run& run,ContactParams p){
        const Oracle truth(input,p);
        int nwalls=0;
        auto out=run.bodies();auto report=run.diag();
        for(size_t j=0;j<input.size();++j){
            std::string id=name+"["+std::to_string(j)+"]";
            check(report[j].w==0,id+" contact error "+std::to_string(report[j].w));
            check(report[j].x==truth.degree[j],id+" degree GPU "+std::to_string(report[j].x)+" CPU "+std::to_string(truth.degree[j]));
            check(report[j].z==truth.walls[j],id+" wall count GPU "+std::to_string(report[j].z)+" CPU "+std::to_string(truth.walls[j]));
            check(out[j].x.w==input[j].x.w && out[j].n.w==input[j].n.w &&
                  out[j].u.w==input[j].u.w && out[j].ell.w==input[j].ell.w,id+" grain parameters changed");
            check(std::abs(norm2(v(out[j].n))-1.)<5.e-7,id+" unit normal");
            const auto& a=truth.pts[j];
            auto measure=[&](double& maximum,double error,double tol,const char* label){
                maximum=std::max(maximum,error);
                check(error<=tol,id+" "+label+" error "+std::to_string(error));
            };
            measure(depth,std::abs(truth.depth[j]-report[j].y),1.5e-7,"depth");
            measure(dx,simd_length(a.x-v(out[j].x)),2.e-6,"position");
            measure(du,simd_length(a.u-v(out[j].u)),2.e-5,"velocity");
            measure(dn,simd_length(a.n-v(out[j].n)),3.e-6,"axis");
            measure(dl,simd_length(a.l-v(out[j].ell)),1.5e-6,"specific angular momentum");
            degree=std::max(degree,truth.degree[j]);
            nwalls+=truth.walls[j];
        }
        auto before=Totals(input),after=Totals(run.get());
        if(!nwalls){
            double pErr=simd_length(before.momentum-after.momentum)/(1+before.pnorm+after.pnorm);
            double aErr=simd_length(before.angular-after.angular)/(1+before.anorm+after.anorm);
            dp=std::max(dp,pErr);da=std::max(da,aErr);
            check(pErr<1.e-6 && aErr<1.e-6,name+" global momentum error");
        }
        const auto& q=truth.budget;
        double balance=std::abs(q.predicted()-after.kinetic)/(1+before.kinetic+after.kinetic);
        dk=std::max(dk,balance);
        check(balance<2.e-6,name+" energy ledger");
        check(after.kinetic<=before.kinetic+q.cap+2.e-6*(1+before.kinetic+after.kinetic),name+" energy cap");
        rebound+=q.rebound;friction+=q.friction;correction+=q.correction;
        consensus+=q.consensus;wall+=q.wall;cap+=q.cap;correctionLimit+=q.correctionLimit;
        larger+=truth.alternative.larger;alternativeLoss+=truth.alternative.loss;
        active+=truth.rescaled.active;changed+=truth.rescaled.changed;
        rescaledLoss+=truth.rescaled.loss;rescaledWork+=truth.rescaled.work;
        pairs+=truth.pairs.size();tests+=input.size()*(input.size()-1)/2;walls+=nwalls;
    }
    void print(const char* name)const{
        printf("%s all_pairs=%lld contacts=%lld max_degree=%d wall_hits=%lld\n",name,tests,pairs,degree,walls);
        printf("  max dx=%.4g du=%.4g dn=%.4g dl=%.4g depth=%.4g dK=%.4g dP=%.4g dL=%.4g\n",
            dx,du,dn,dl,depth,dk,dp,da);
        printf("  normal_loss=%.9g friction_loss=%.9g degree_loss=%.9g wall_loss=%.9g correction=%.9g correction_limit=%.9g cap=%.9g\n",
            rebound,friction,consensus,wall,correction,correctionLimit,cap);
        printf("  CPU Gram larger_edges=%d degree_loss=%.9g\n",larger,alternativeLoss);
        printf("  CPU rescale changed=%zu/%zu degree_loss=%.9g work=%.9g\n",
               changed,active,rescaledLoss,rescaledWork);
    }
};

struct Sample{
    uint32_t state=0x1240af33;
    double uniform(){
        state=state*1664525u+1013904223u;
        return (state>>8)*(1./16777216.);
    }
    double range(double lo,double hi){return lo+(hi-lo)*uniform();}
    D vector(double scale){return {scale*range(-1,1),scale*range(-1,1),scale*range(-1,1)};}
    Grain body(D centre){
        double a=range(.019,.046),c=std::min(.049,a*range(.6,1.5));
        return grain(centre,vector(.5),vector(1),vector(.001),a,c,range(400,1500));
    }
};

void alternativeCases(){
    // These states are independent, with no feedback from the GPU solver.
    for(double beta:{0.,.18}){
        Sample r;
        double original=0,directional=0,rescaled=0,work=0,baseWork=0;
        size_t changed=0,active=0,contacts=0,larger=0;
        for(int k=0;k<64;++k){
            Grains g;
            for(int i=0;i<32;++i)g.push_back(r.body(D{1,1,1}+r.vector(.125)));
            auto p=params(g.size(),beta);
            p.law.y=k%2?.35f:0.f;p.law.z=k%4<2?1.f:.05f;
            Oracle o(g,p);
            original+=o.budget.consensus;directional+=o.alternative.loss;
            rescaled+=o.rescaled.loss;changed+=o.rescaled.changed;active+=o.rescaled.active;
            work+=o.rescaled.work;
            baseWork+=o.budget.correction-o.budget.friction-o.budget.rebound;
            contacts+=o.pairs.size();larger+=o.alternative.larger;
        }
        check(changed>0 && active>changed && larger>0,"CPU alternative branch coverage");
        check(rescaled<original,"CPU rescaled loss");
        printf("CPU beta=%.2f contacts=%zu larger_edges=%zu changed=%zu/%zu "
               "loss=%.9g Gram=%.9g rescale=%.9g work=%.9g scaled_work=%.9g\n",
               beta,contacts,larger,changed,active,original,directional,rescaled,baseWork,work);
    }
}

// Determine signs from stored endpoints. These fixtures have components
// in [-1,1] and integral in units 2^-28. Reject, don't round, outside it.
int64_t dyadic(float x){
    double scaled=std::ldexp(double(x),28);
    check(std::abs(x)<=1 && std::trunc(scaled)==scaled,"unsupported dyadic component");
    return int64_t(scaled);
}
struct Signs{
    int gain=0,loss=0,equal=0;
    double maxAbs=0;
    void add(__int128_t delta,double rel){
        if(delta>0)++gain;else if(delta<0)++loss;else ++equal;
        maxAbs=std::max(maxAbs,std::abs(rel));
        check(std::isfinite(rel) && std::abs(rel)<2.e-6,"elastic or free-spin energy drift");
    }
    void print(const char* kind)const{
        printf("%s exact gains=%d losses=%d unchanged=%d max_relative=%.9g\n",kind,gain,loss,equal,maxAbs);
    }
};
void endpointSigns(Resources& gpu){
    Grains pairs,free;
    Sample r;
    for(int j=0;j<256;++j){
        D mid={.125+.5*(j%4),.125+.25*(j/4%8),.125+.25*(j/32)};
        double u=r.range(.16,.85),v=-r.range(.16,.85);
        pairs.push_back(grain(mid,D{u,0,0},axis(1),D{},.04,.04));
        pairs.push_back(grain(mid+D{.0625,0,0},D{v,0,0},axis(1),D{},.04,.04));
        free.push_back(grain(mid,D{},D{r.range(.45,.8),r.range(.45,.8),r.range(.45,.8)},
                             D{0,0,r.range(.003,.012)},.04,.03));
    }
    auto p=params(pairs.size());
    p.law.y=0;p.law.z=1;
    Run run(gpu,p);run.put(pairs);run.step();
    Signs impacts;
    int hidden=0,reverse=0;
    auto exact=[](const Grain& a,const Grain& b){
        auto x=dyadic(a.u.x),y=dyadic(b.u.x);
        return x*x+y*y;
    };
    auto rounded=[](const Grain& a,const Grain& b){return a.u.x*a.u.x+b.u.x*b.u.x;};
    for(size_t j=0;j<pairs.size();j+=2){
        for(size_t i=j;i<=j+1;++i){
            Grain g=run.bodies()[i];
            check(run.diag()[i].x==1 && run.diag()[i].w==0 && run.diag()[i].z==0 &&
                  g.u.y==0 && g.u.z==0 && norm2(v(g.ell))==0 &&
                  g.x.w==pairs[0].x.w && g.n.w==g.x.w && g.u.w==pairs[0].u.w,
                  "elastic axial assumptions");
        }
        const auto& a=pairs[j];const auto& b=pairs[j+1];
        auto u=run.bodies()[j],w=run.bodies()[j+1];
        auto initial=exact(a,b),delta=exact(u,w)-initial;
        impacts.add(delta,double(delta)/initial);
        float diff=rounded(u,w)-rounded(a,b);
        hidden+=delta!=0 && diff==0;
        reverse+=(delta>0 && diff<0)||(delta<0 && diff>0);
    }
    impacts.print("elastic pairs");
    printf("  rounded binary32 energy sum missed=%d reversed=%d\n",hidden,reverse);
    Run rot(gpu,params(free.size()));rot.put(free);rot.step();
    Signs spin;
    for(size_t i=0;i<free.size();++i){
        auto a=free[i],b=rot.bodies()[i];
        check(rot.diag()[i].x==0 && rot.diag()[i].z==0 && rot.diag()[i].w==0 &&
              norm2(v(b.u))==0 && norm2(v(a.ell)-v(b.ell))==0 && a.x.w==b.x.w &&
              a.n.w==b.n.w && a.u.w==b.u.w && b.x.w>b.n.w,"free-spin assumptions");
        auto square=[](float x){auto n=dyadic(x);return n*n;};
        auto sum=[&](float4 n){return square(n.x)+square(n.y)+square(n.z);};
        int64_t sa=sum(a.n),sb=sum(b.n);
        // c<a, so increasing axial projection at fixed angular momentum
        // decreases energy. Each product needs fewer than 116 bits.
        __int128_t delta=__int128_t(square(a.n.z))*sb-__int128_t(square(b.n.z))*sa;
        double x=double(a.x.w)*a.x.w,y=double(a.n.w)*a.n.w;
        double d=(x-y)/(2*x);
        double rel=d*double(delta)/(double(sa)*sb)/(1.-d*double(square(a.n.z))/sa);
        spin.add(delta,rel);
    }
    spin.print("free spin");
}

// Exact arithmetic predicts a loss of 8/9 of all translational kinetic
// energy in this symmetric, perfectly elastic simultaneous impact.
void tetrahedron(Resources& gpu){
    const double h=463./16384.;
    const std::array<D,4> offsets={D{h,h,h},D{h,-h,-h},D{-h,h,-h},D{-h,-h,h}};
    Grains balls;
    for(auto x:offsets)balls.push_back(grain(D{1,1,1}+x,-16*x,axis(1),D{},.04,.04));
    auto p=params(4);p.law.y=0;p.law.z=1;
    Run run(gpu,p);run.put(balls);run.step();
    Oracle oracle(balls,p);
    auto& ledger=oracle.budget;
    check(oracle.pairs.size()==6 && std::abs(ledger.consensus/ledger.in-8./9.)<1.e-12,
          "tetrahedron reference");
    double ratio=Totals(run.get()).kinetic/ledger.in;
    check(std::abs(ratio-1./9.)<2.e-6,"tetrahedron GPU loss");
    check(std::abs(oracle.alternative.finalK/ledger.in-1.)<1.e-12,"tetrahedron Gram weight energy");
    check(std::abs(oracle.rescaled.finalK/ledger.in-1.)<1.e-12,"tetrahedron rescaled energy");
    for(int i=0;i<4;++i){
        const auto d=run.diag()[i];
        check(d.x==3 && d.y>0 && d.y<1.e-4 && d.z==0 && d.w==0,"tetrahedron diagnostics");
        const Particle a(balls[i]);
        check(simd_length(v(run.bodies()[i].u)+a.u/3.)<1.e-6,"tetrahedron radial response");
        D reflected=a.u+oracle.alternative.sum[i].u;
        check(simd_length(reflected+a.u)<1.e-12,"complete graph radial mode");
    }
    printf("Tetrahedron elastic depth=%.9g GPU_K_ratio=%.9g CPU_Gram_K_ratio=%.9g CPU_rescale_K_ratio=%.9g\n",
           run.diag()[0].y,ratio,oracle.alternative.finalK/ledger.in,oracle.rescaled.finalK/ledger.in);
}

void cases(Resources& gpu){
    Sample r;
    auto exercise=[&](Comparison& stats,const std::string& name,const Grains& g,ContactParams p){
        Run run(gpu,p);run.put(g);run.step();
        stats.compare(name,g,run,p);
        return run.get();
    };
    Comparison isolated;
    for(float correction:{0.f,.18f})for(float friction:{0.f,.4f})for(float bounce:{0.f,.65f,1.f}){
        auto p=params(2,correction);p.law.y=friction;p.law.z=bounce;
        Grains pair{grain(D{.75,1,1},D{.47,.13,-.18},D{.7,-.2,.1},D{.00017,.0001,.0001},.047,.030),
                    grain(D{.818,1,1},D{-.3,-.4,.1},D{0,1,0},D{},.046,.045,1200)};
        exercise(isolated,"tilted",pair,p);
    }
    auto elastic=params(2);elastic.law.y=0;elastic.law.z=1;
    Grains equal{grain(D{.94,1,1},D{.8,0,0},D{0,1,0},D{},.04,.04),
                 grain(D{1.01,1,1},D{-.54,0,0},D{0,1,0},D{},.04,.04)};
    auto swapped=exercise(isolated,"elastic",equal,elastic);
    check(std::abs(swapped[0].u.x-equal[1].u.x)<1.e-6 && std::abs(swapped[1].u.x-equal[0].u.x)<1.e-6,
        "equal spheres must swap normal velocity");
    Grains pause=equal;pause[0].u.x=pause[1].u.x=0;
    auto noBias=exercise(isolated,"neutral",pause,params(2));
    check(norm2(v(noBias[0].u))==0 && norm2(v(noBias[1].u))==0,"neutral penetration");
    auto biased=exercise(isolated,"bias",pause,params(2,.18));
    check(Totals(biased).kinetic>0,"penetration correction must appear in ledger");
    Grains wall;
    for(int j=0;j<3;++j)for(int sign:{-1,1}){
        auto a=axis(j)*sign;
        wall.push_back(grain(D{1,1,1}+.965*a,1.6*a+r.vector(.1),r.vector(1),r.vector(.001)));
    }
    wall.push_back(grain(D{.030,.031,.033},D{-.7,-.6,-.8},D{1,2,3},D{.001,0,.001}));
    exercise(isolated,"walls",wall,params(wall.size(),.18f));
    check(isolated.walls>=9,"wall coverage");
    // Exactly representable tangent spheres, an inward ULP and an outward
    // ULP. These centres lie at bin faces with diameter equal to bin width.
    auto q=params(2);q.law.x=.125f;
    float x=1.125f;
    for(float end:{std::nextafter(x,0.f),x,std::nextafter(x,2.f)}){
        Grains touch{grain(D{1,1,1},D{1,0,0},D{0,1,0},D{},.0625,.0625),
                     grain(D{end,1,1},D{-1,0,0},D{0,1,0},D{},.0625,.0625)};
        exercise(isolated,"binary tangency",touch,q);
    }
    Grains renorm{grain(D{1,1,1},D{.9,-.1,.2},D{.7,.4,.1},D{.001,.001,0},.044,.029),
                  grain(D{1.065,1,1},D{-.9,.3,.1},D{.2,.8,-.4},D{.001,-.001,0},.039,.048)};
    renorm[0].n.xyz*=1.0003f;renorm[1].n.xyz*=.9997f;
    exercise(isolated,"rounded axis",renorm,params(2,.18f));
    isolated.print("isolated");
    Comparison near;
    for(int trial=0;trial<24;++trial)@autoreleasepool{
        Grains batch;
        for(int j=0;j<32;++j){
            D mid={.28+.4*(j%4),.28+.4*(j/4%4),.28+.4*(j/16)};
            D n=unit(r.vector(1));
            auto a=r.body(mid),b=r.body(mid);
            if(j<3){
                a.x.w=.032f;a.n.w=(j%2?.6f:1.5f)*a.x.w;
                b.x.w=.032f;b.n.w=(j%2?1.5f:.6f)*b.x.w;
            }
            double gap=(j%2?1:-1)*((trial%2)?4.e-7:4.e-6);
            b.x=four(mid+Particle(a).support(n)+Particle(b).support(n)+gap*n,b.x.w);
            batch.push_back(a);batch.push_back(b);
        }
        exercise(near,"grazing",batch,params(batch.size(),.18f));
    }
    check(near.pairs==384 && near.degree==1,"constructed grazing count");
    near.print("grazing");
    Comparison pile;
    Grains random;
    for(int j=0;j<127;++j)random.push_back(r.body(D{1,1,1}+r.vector(.165)));
    auto p=params(random.size(),.18f);
    for(int k=0;k<15;++k)random=exercise(pile,"random",random,p);
    p.law.w=0;
    for(int k=0;k<15;++k)random=exercise(pile,"zero bias",random,p);
    pile.print("pile");
    check(pile.larger>0 && pile.alternativeLoss>0,"alternative weights coverage");
    check(pile.changed>0 && pile.rescaledLoss<pile.consensus,"component improvement coverage");
    check(pile.degree>3 && pile.consensus>0 && pile.rebound>0 && pile.friction>0,"multibody coverage");
    Comparison crowded;
    Grains clique;
    for(int i=0;i<512;++i)clique.push_back(grain(D{1.05,1.05,1.05}+r.vector(.009),
        r.vector(.4),r.vector(1),r.vector(.001)));
    auto c=params(clique.size());
    auto one=exercise(crowded,"crowded",clique,c);
    check(crowded.degree==511 && crowded.pairs==130816,"same-bin all pairs lost");
    crowded.print("crowded");
    Run repeat(gpu,c);
    for(int i=0;i<8;++i){
        repeat.put(clique);repeat.step();
        check(!std::memcmp(one.data(),repeat.bodies(),one.size()*sizeof(Grain)),"nondeterministic impulse order");
    }
    auto over=clique;
    while(over.size()<513)over.push_back(clique[0]);
    over.back().x.x=1.06f;
    Run overflow(gpu,params(over.size()));
    overflow.put(over);overflow.step();
    check(!std::memcmp(over.data(),overflow.bodies(),over.size()*sizeof(Grain)),"overloaded step changed data");
    for(size_t i=0;i<over.size();++i)check(overflow.diag()[i].w==16,"missing crowding signal");
    for(size_t i=0;i<over.size();++i)
        over[i].x.xyz=float3{.2f+.13f*(i%10),.2f+.13f*(i/10%10),.2f+.13f*(i/100)};
    overflow.put(over);overflow.step();
    for(size_t i=0;i<over.size();++i)check(overflow.diag()[i].w==0,"stale crowding signal");
    Run invalid(gpu,params(2));
    invalid.put({equal[0],equal[0]});invalid.step();
    check(invalid.diag()[0].w==2 && invalid.diag()[1].w==2,"coincident centre diagnostic");
    auto bad=equal[1];bad.n.w=.051f;
    invalid.put({equal[0],bad});invalid.step();
    check(invalid.diag()[1].w==1 && invalid.diag()[0].x==0,"oversized radius diagnostic");
    bad=equal[1];bad.x.y=NAN;
    invalid.put({equal[0],bad});invalid.step();
    check(invalid.diag()[1].w==1,"nonfinite centre diagnostic");
    bool rejected=false;
    try {auto wrong=params(2);wrong.bins.z=1;Contact x(gpu.device,gpu.lib,wrong);}
    catch(const std::invalid_argument&){rejected=true;}
    check(rejected,"short bin grid accepted");
    rejected=false;
    try{invalid.contact.step([gpu.queue commandBuffer],invalid.a,invalid.a);}
    catch(const std::invalid_argument&){rejected=true;}
    check(rejected,"aliased input/output accepted");
    rejected=false;
    try{invalid.step(-.01f);}
    catch(const std::invalid_argument&){rejected=true;}
    check(rejected,"negative contact time step accepted");
    // A discrete overlap sample can miss an entire high-speed impact.
    // This negative control must remain visible. Eight substeps recover it.
    Grains fast{grain(D{.9,1,1},D{50,0,0},axis(1),D{},.04,.04),
                grain(D{1.1,1,1},D{-50,0,0},axis(1),D{},.04,.04)};
    auto shortStep=elastic; shortStep.box.w*=.125f;
    Run longRun(gpu,elastic),reference(gpu,shortStep);
    longRun.put(fast);longRun.step();
    check(longRun.diag()[0].x==0 && longRun.bodies()[0].x.x>longRun.bodies()[1].x.x,"missed crossing control");
    int stepsInContact=0;
    longRun.put(fast);reference.put(fast);
    for(int k=0;k<8;++k){
        longRun.step(shortStep.box.w);reference.step();
        check(!std::memcmp(longRun.bodies(),reference.bodies(),2*sizeof(Grain)) &&
              !std::memcmp(longRun.diag(),reference.diag(),2*sizeof(float4)),"contact time step override");
        if(longRun.diag()[0].x>0)++stepsInContact;
    }
    check(stepsInContact>0 && longRun.bodies()[0].u.x<0,"substep recovery");
    longRun.put(fast);longRun.step();
    check(longRun.bodies()[0].x.x>longRun.bodies()[1].x.x,"step override did not reset");
    printf("High-speed crossing missed in one step, hit in %d/8 substeps.\n",stepsInContact);
}
double elapsed(Clock::time_point a){
    return std::chrono::duration<double,std::milli>(Clock::now()-a).count();
}
double quantile(std::vector<double> a,double q){
    std::sort(a.begin(),a.end());
    if(q==.5)return .5*(a[(a.size()-1)/2]+a[a.size()/2]);
    return a[size_t(std::ceil(q*a.size()))-1];
}
void benchmark(Resources& gpu,int n,int steps,const std::string& order,Resources* byIndex=nullptr,bool log=false){
    check(n>=1024 && n<=2000000 && steps>=50 && steps<=10000,"benchmark range");
    check(order=="ordered" || order=="shuffled" || order=="cluster","benchmark order");
    Sample r;
    ContactParams p={{200,50,200,unsigned(n)},{20,5,20,.003f},{.1f,.2f,.05f,.18f}};
    Run run(gpu,p);
    std::unique_ptr<Run> control;
    if(byIndex)control=std::make_unique<Run>(*byIndex,p);
    Grains initial;initial.reserve(n);
    for(int i=0;i<n;++i){
        int y=i/40000,z=i/200%200,x=i%200;
        D pos={.05+.1*x,.05+.09*y,.05+.1*z};
        if(order=="cluster"){
            // Close packing in part of the box deliberately stresses lists.
            pos=D{1,1,1}+pos*D{.8,.88,.8};
            pos+=r.vector(.005);
        }
        D u=r.vector(.25);u.x+=x%2?-.45:.45;
        D normal=r.vector(1);
        D ell=r.vector(.0006);
        double a=r.range(.040,.045),c=r.range(.032,.040);
        initial.push_back(grain(pos,u,normal,ell,a,c));
    }
    if(order=="shuffled"){
        for(int i=n-1;i>0;--i)std::swap(initial[i],initial[int(r.uniform()*(i+1))]);
    }
    auto warm=[&](Run& r){
        r.put(initial);for(int k=0;k<3;++k)r.step();r.put(initial);
    };
    warm(run);
    if(control)warm(*control);
    std::vector<double> gpuTimes,hostTimes,controlTimes;
    gpuTimes.reserve(steps);hostTimes.reserve(steps);controlTimes.reserve(steps);
    int peakDegree=0,activeSteps=0;
    long long contacts=0,walls=0;
    float worst=0;
    auto start=Clock::now();
    for(int k=0;k<steps;++k){
        if(control && k%2==0)controlTimes.push_back(control->step());
        auto t=Clock::now();
        gpuTimes.push_back(run.step());
        auto result=run.diag();
        long long count=0;
        bool bad=false;
        for(int i=0;i<n;++i){
            float4 d=result[i];
            bad|=(d.w!=0) || !std::isfinite(d.y);
            count+=int(d.x);walls+=int(d.z);
            peakDegree=std::max(peakDegree,int(d.x));
            worst=std::max(worst,d.y);
        }
        check(!bad && count%2==0,"failed diagnostics at step "+std::to_string(k+1));
        if(count)++activeSteps;
        contacts+=count/2;
        hostTimes.push_back(elapsed(t));
        if(control){
            if(k%2)controlTimes.push_back(control->step());
            check(!std::memcmp(run.bodies(),control->bodies(),n*sizeof(Grain)) &&
                  !std::memcmp(run.diag(),control->diag(),n*sizeof(float4)),
                  "query order changed a state or diagnostic at step "+std::to_string(k+1));
        }
    }
    auto duration=elapsed(start);
    check(contacts>0 && activeSteps>=steps/2,"too few contacts");
    double maxSpeed=0,maxTurn=0;
    int moved=0;
    const Grain* last=run.bodies();
    for(int i=0;i<n;++i){
        Grain g=last[i];
        check(std::abs(norm2(v(g.n))-1)<5.e-7 && g.ell.w==initial[i].ell.w,"invalid final axis or metadata");
        Particle q(g);bool contained=true;
        for(int j=0;j<3;++j){
            double h=std::sqrt(q.shape.columns[j][j]);
            contained&=q.x[j]>=h-2.e-6 && q.x[j]<=p.box[j]-h+2.e-6;
        }
        check(contained,"end state crosses wall");
        if(norm2(q.x-v(initial[i].x))>1.e-12)++moved;
        maxSpeed=std::max(maxSpeed,simd_length(q.u));
        maxTurn=std::max(maxTurn,simd_length(simd_mul(q.inv,q.l)));
    }
    check(moved>.95*n,"too few moving bodies");
    if(log && control){
        printf("step,spatial_ms,index_ms\n");
        for(int k=0;k<steps;++k)printf("%d,%.9f,%.9f\n",k+1,gpuTimes[k],controlTimes[k]);
    }
    if(control){
        int wins=0;
        for(int k=0;k<steps;++k)wins+=gpuTimes[k]<controlTimes[k];
        printf("identical_state_and_diagnostic_records=%lld spatial_wins=%d index_median_ms=%.6f index_p95_ms=%.6f speedup=%.5f\n",
            (long long)n*steps,wins,quantile(controlTimes,.5),quantile(controlTimes,.95),
            quantile(controlTimes,.5)/quantile(gpuTimes,.5));
    }
    printf("case,n,steps,active_steps,moved,pairs,wall_hits,degree,depth_m,speed_m_s,spin_rad_s,gpu_ms_p50,gpu_ms_p95,gpu_ms_max,host_check_ms_p50,host_s\n");
    printf("%s,%d,%d,%d,%d,%lld,%lld,%d,%.9g,%.7g,%.7g,%.6f,%.6f,%.6f,%.6f,%.6f\n",
        order.c_str(),n,steps,activeSteps,moved,contacts,walls,peakDegree,worst,maxSpeed,maxTurn,
        quantile(gpuTimes,.5),quantile(gpuTimes,.95),quantile(gpuTimes,1),quantile(hostTimes,.5),duration/1000);
}

}
int main(int argc,char** argv)try{
    @autoreleasepool{
        if(argc==2 && std::string(argv[1])=="--cpu"){
            alternativeCases();
            return 0;
        }
        Resources r(argc>1?argv[1]:"build/contact/test.metallib");
        printf("Metal device %s\n",r.device.name.UTF8String);
        if(argc==6 && std::string(argv[2])=="--bench")
            benchmark(r,std::stoi(argv[3]),std::stoi(argv[4]),argv[5]);
        else if((argc==7 || (argc==8 && std::string(argv[7])=="--log")) && std::string(argv[2])=="--compare"){
            Resources control(argv[3]);
            benchmark(r,std::stoi(argv[4]),std::stoi(argv[5]),argv[6],&control,argc==8);
        }else {
            check(argc<=2,"usage: check-contact [--cpu | file.metallib [--bench N STEPS ORDER | --compare index.metallib N STEPS ORDER [--log]]]");
            cases(r);
            alternativeCases();
            endpointSigns(r);
            tetrahedron(r);
            puts("PASS all-pairs, state, conservation, energy, fallback, diagnostics, ordering and alternatives.");
        }
    }
    return 0;
}catch(const std::exception& e){
    std::fprintf(stderr,"check-contact: %s\n",e.what());return 1;
}
