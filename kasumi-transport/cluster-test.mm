// Independent double precision oracle, energy checks and a paired benchmark.
#include "Cluster.hpp"
#include <array>
#include <chrono>
#include <cstdio>
#include <cstring>
#include <memory>
#include <numbers>
#include <string>
#include <vector>

namespace {
using V=simd_double3;
using M=simd_double3x3;
using Grains=std::vector<Grain>;
using Buffer=id<MTLBuffer>;
using Clock=std::chrono::steady_clock;
void require(bool ok,const std::string& why){if(!ok)throw std::runtime_error(why);}
V xyz(float4 x){return {x.x,x.y,x.z};}
float4 saved(V v,float w){return {float(v.x),float(v.y),float(v.z),w};}
V basis(int i){V a={};a[i]=1.;return a;}
double sq(V x){return simd_dot(x,x);}
V unit(V x){return x/std::sqrt(sq(x));}
Grain grain(V x,V u,V n={0,1,0},V l={},double a=.04,double c=.04,double rho=1000){
    return {saved(x,a),saved(u,rho),saved(unit(n),c),saved(l,19)};
}
ContactParams params(unsigned n,float beta=0,float friction=0,float restitution=1){
    return {{20,20,20,n},{2,2,2,.003f},{.1f,friction,restitution,beta}};
}
struct Rand {
    // The sequence in check-contact.mm permits a common comparison set.
    uint32_t state=0x1240af33;
    double range(double lo,double hi){
        state=state*1664525u+1013904223u;
        return lo+(hi-lo)*((state>>8)*(1./16777216.));
    }
    V vector(double scale){return {scale*range(-1,1),scale*range(-1,1),scale*range(-1,1)};}
    Grain body(V centre){
        double a=range(.019,.046),c=std::min(.049,a*range(.6,1.5));
        V u=vector(.5),n=vector(1),l=vector(.001);
        return grain(centre,u,n,l,a,c,range(400,1500));
    }
};
struct Kick {
    V u={},l={};
    Kick operator+(Kick x)const{return {u+x.u,l+x.l};}
    Kick operator-(Kick x)const{return {u-x.u,l-x.l};}
    Kick operator*(double a)const{return {a*u,a*l};}
};
struct Body {
    V x,n;
    Kick velocity;
    double a,c,m;
    M shape,inv;
    explicit Body(Grain g):x(xyz(g.x)),n(unit(xyz(g.n))),velocity{xyz(g.u),xyz(g.ell)},
        a(g.x.w),c(g.n.w),m((4*std::numbers::pi/3)*a*a*c*g.u.w){refresh();}
    void refresh(){
        M inertia;
        for(int k=0;k<3;++k){
            shape.columns[k]=a*a*basis(k)+(c*c-a*a)*n[k]*n;
            inertia.columns[k]=((a*a+c*c)*basis(k)+(a*a-c*c)*n[k]*n)/5.;
        }
        inv=simd_inverse(inertia);
    }
    V support(V normal)const{
        V z=simd_mul(shape,normal);
        return z/std::sqrt(simd_dot(normal,z));
    }
    V contact(V arm)const{return velocity.u+simd_cross(simd_mul(inv,velocity.l),arm);}
    double dot(Kick x,Kick y)const{
        return m*(simd_dot(x.u,y.u)+simd_dot(x.l,simd_mul(inv,y.l)));
    }
    double q(Kick z)const{return dot(z,z);}
    double kinetic()const{return .5*q(velocity);}
    Kick push(V r,V j)const{return {j/m,simd_cross(r,j)/m};}
    double inverseMass(V r,V normal)const{
        V t=simd_cross(r,normal);
        return (1+simd_dot(t,simd_mul(inv,t)))/m;
    }
};
struct Edge {
    size_t i,j;
    double depth,g,bias,rebound,correction,friction;
    V n,ri,rj;
    Kick di,dj;
    bool active=false;
    double work()const{return correction-friction-rebound;}
};
bool intersect(const Body& a,const Body& b,Edge& edge){
    // No bins or support-based culling. Maximize the PW function by
    // bisection with a dense 3x3 inverse, then classify by its value.
    V d=b.x-a.x;
    require(sq(d)>0,"oracle requires distinct centres");
    double lo=0,hi=1,t=0;
    V w={};
    for(int k=0;k<54;++k){
        t=(lo+hi)*.5;
        M mat;
        for(int q=0;q<3;++q)mat.columns[q]=(1-t)*a.shape.columns[q]+t*b.shape.columns[q];
        w=simd_mul(simd_inverse(mat),d);
        double deriv=(1-2*t)*simd_dot(w,d)
                  -t*(1-t)*simd_dot(w,simd_mul(b.shape,w)-simd_mul(a.shape,w));
        if(deriv>0)lo=t;else hi=t;
    }
    if(t*(1-t)*simd_dot(w,d)>=1)return false;
    edge.n=unit(w);
    V pa=a.x+a.support(edge.n),pb=b.x-b.support(edge.n);
    edge.depth=simd_dot(edge.n,pa-pb);
    require(edge.depth>=-1.e-12,"PW inconsistency");
    if(edge.depth<=0)return false;
    V point=.5*(pa+pb);
    edge.ri=point-a.x;
    edge.rj=point-b.x;
    return true;
}
void isolated(Edge& e,Body a,Body b,ContactParams p){
    double initial=a.kinetic()+b.kinetic();
    auto inv=[&](V dir){return a.inverseMass(e.ri,dir)+b.inverseMass(e.rj,dir);};
    e.g=simd_dot(b.contact(e.rj)-a.contact(e.ri),e.n);
    e.bias=p.law.w*e.depth/p.box.w;
    double z=p.law.z;
    double closing=std::min(e.g,0.);
    double normal=std::max(0.,e.bias-e.g-z*closing)/inv(e.n);
    e.active=normal>0;
    if(!e.active)return;
    V j=normal*e.n;
    e.rebound=(1-z*z)*closing*closing/(2*inv(e.n));
    a.velocity=a.velocity+a.push(e.ri,-j);
    b.velocity=b.velocity+b.push(e.rj,j);
    double after=a.kinetic()+b.kinetic();
    e.correction=after-initial+e.rebound;
    V v=b.contact(e.rj)-a.contact(e.ri);
    V slip=v-simd_dot(v,e.n)*e.n;
    if(sq(slip)>1.e-22){
        V t=unit(slip);
        double magnitude=std::min(normal*p.law.y,simd_length(slip)/inv(t));
        V tangential=-magnitude*t;
        a.velocity=a.velocity+a.push(e.ri,-tangential);
        b.velocity=b.velocity+b.push(e.rj,tangential);
        j+=tangential;
    }
    e.friction=after-a.kinetic()-b.kinetic();
    e.di=a.push(e.ri,-j);
    e.dj=b.push(e.rj,j);
}
int drift(Body& a,ContactParams p,double& wall){
    int hits=0;
    a.x+=double(p.box.w)*a.velocity.u;
    double speed=simd_length(a.velocity.l);
    if(speed>0){
        auto r=simd_quaternion(5*p.box.w*speed/(a.a*a.a+a.c*a.c),a.velocity.l/speed);
        a.n=unit(simd_act(r,a.n));
        a.refresh();
    }
    for(int k=0;k<3;++k){
        double side=a.x[k]<=.5*p.box[k]?-1:1;
        V n=side*basis(k),arm=a.support(n);
        double extent=std::abs(arm[k]);
        if(std::min(a.x[k],p.box[k]-a.x[k])>extent)continue;
        ++hits;
        a.x[k]=side<0?extent:p.box[k]-extent;
        double g=simd_dot(a.contact(arm),n);
        if(g<=0)continue;
        double before=a.kinetic();
        double normal=(1.+p.law.z)*g/a.inverseMass(arm,n);
        a.velocity=a.velocity+a.push(arm,-normal*n);
        V v=a.contact(arm);
        V tangential=v-simd_dot(v,n)*n;
        if(sq(tangential)>1.e-22){
            V t=unit(tangential);
            double mag=std::min(p.law.y*normal,simd_length(tangential)/a.inverseMass(arm,t));
            a.velocity=a.velocity+a.push(arm,-mag*t);
        }
        wall+=before-a.kinetic();
    }
    return hits;
}

struct Entry {
    int degree=0,active=0,walls=0;
    double depth=0,A=0,B=0,T=0,separate=0;
    Kick mean={},update={};
};
struct Stats {
    double baseline=0,loss=0,rebound=0,friction=0,correction=0,wall=0;
    double work0=0,work=0,marginal=0,quadratic=0;
    double change()const{return -loss-rebound-friction+correction-wall;}
    double balance()const{return baseline-loss-marginal-quadratic;}
    double peak=0;
    uint64_t changed=0;
    void add(const Stats& s){
        baseline+=s.baseline;loss+=s.loss;rebound+=s.rebound;friction+=s.friction;
        correction+=s.correction;wall+=s.wall;work0+=s.work0;work+=s.work;
        marginal+=s.marginal;quadratic+=s.quadratic;
        peak=std::max(peak,s.peak);changed+=s.changed;
    }
    void absorb(ClusterLedger z){
        baseline+=z.loss.x;loss+=z.loss.y;rebound+=z.loss.z;friction+=z.loss.w;
        correction+=z.correction.x;wall+=z.correction.y;changed+=uint64_t(z.correction.z);
        peak=std::max(peak,double(z.correction.w));
        work0+=z.check.x;work+=z.check.y;marginal+=z.check.z;quadratic+=z.check.w;
    }
    double deviation(const Stats& s)const{
        return std::max({std::abs(baseline-s.baseline),std::abs(loss-s.loss),std::abs(rebound-s.rebound),
          std::abs(friction-s.friction),std::abs(correction-s.correction),std::abs(wall-s.wall),
          std::abs(work0-s.work0),std::abs(work-s.work),std::abs(marginal-s.marginal),
          std::abs(quadratic-s.quadratic)});
    }
};

struct Oracle {
    std::vector<Body> bodies;
    std::vector<Entry> rows;
    std::vector<Edge> edges;
    Stats stats;
    double in=0,out=0,beforeDrift=0,afterDegree=0,cap=0;
    unsigned special=0,eligible=0,blocked=0,closing0=0,closing=0,walls=0,groups=0,fallback=0;
    // Build complete eligible components independently by union-find, with
    // no bounded BFS. Return -1 to use the individual-edge certificate.
    std::vector<double> grouping(ContactParams p){
        size_t n=rows.size();
        std::vector<size_t> parent(n);
        for(size_t k=0;k<n;++k)parent[k]=k;
        auto root=[&](size_t k){
            while(parent[k]!=k){parent[k]=parent[parent[k]];k=parent[k];}
            return k;
        };
        struct Region {
            double a=0,b=0,c=0,t=0,limit=INFINITY;
            int count=0,maxDegree=0;
        };
        std::vector<Region> region(n);
        std::vector<Kick> eligibleKick(n);
        std::vector<double> energy(n),cap(n,INFINITY),result(n,-1.);
        for(auto& e:edges)if(e.active && e.bias<=(1.-p.law.z)*std::max(0.,-e.g)){
            int d=std::max(rows[e.i].degree,rows[e.j].degree);
            if(d==1)continue;
            auto x=root(e.i),y=root(e.j);
            parent[std::max(x,y)]=std::min(x,y);
            for(auto k:{e.i,e.j}){
                Kick kick=k==e.i?e.di:e.dj;
                eligibleKick[k]=eligibleKick[k]+kick*(1./d);
                energy[k]+=bodies[k].q(kick)/d;
                cap[k]=std::min(cap[k],d-1.);
            }
        }
        for(size_t k=0;k<n;++k){
            auto& c=region[root(k)];
            c.limit=std::min(c.limit,cap[k]);
            ++c.count;c.maxDegree=std::max(c.maxDegree,rows[k].degree);
            c.a+=bodies[k].q(eligibleKick[k]);
            c.b+=2*bodies[k].dot(rows[k].mean,eligibleKick[k])-energy[k];
            c.c+=rows[k].A-rows[k].B;
        }
        for(auto& c:region)if(c.count>1){
            if(c.count>8 || c.maxDegree>7){c.t=-1;++fallback;continue;}
            ++groups;
            if(!(c.a>0 && c.c>0 && c.a*c.limit+c.b>0))continue;
            double lo=0.,hi=c.limit;
            for(int it=0;it<64;++it){
                double mid=.5*(lo+hi);
                if(c.a*mid*mid+c.b*mid<=c.c)lo=mid;else hi=mid;
            }
            c.t=lo;
            require(c.t*(c.a*c.t+c.b)>=-1.e-11*(1+c.c),"group increase");
        }
        for(size_t k=0;k<n;++k)result[k]=region[root(k)].t;
        return result;
    }
    explicit Oracle(const Grains& input,ContactParams p,bool grouped=true):rows(input.size()){
        for(auto g:input){bodies.emplace_back(g);in+=bodies.back().kinetic();}
        for(size_t i=0;i<input.size();++i)for(size_t j=i+1;j<input.size();++j){
            Edge e={};
            if(!intersect(bodies[i],bodies[j],e))continue;
            e.i=i;e.j=j;
            isolated(e,bodies[i],bodies[j],p);
            edges.push_back(e);
            for(auto k:{i,j}){
                rows[k].degree++;
                rows[k].active+=e.active;
                rows[k].depth=std::max(rows[k].depth,e.depth);
            }
        }
        for(auto& e:edges){
            int d=std::max(rows[e.i].degree,rows[e.j].degree);
            for(auto k:{e.i,e.j}){
                Kick kick=k==e.i?e.di:e.dj;
                auto& r=rows[k];
                r.mean=r.mean+kick*(1./d);
                r.A+=bodies[k].q(kick)/d;
            }
            double g=std::min(e.g,0.);
            double k=bodies[e.i].inverseMass(e.ri,e.n)+bodies[e.j].inverseMass(e.rj,e.n);
            cap+=e.bias*(e.bias-2*p.law.z*g)/(2*k*d);
        }
        for(size_t i=0;i<rows.size();++i){
            auto& r=rows[i];
            r.B=bodies[i].q(r.mean);
            r.T=r.B?std::clamp(r.A/r.B-1,0.,1.):0.;
            stats.baseline+=.5*(r.A-r.B);
        }
        auto plan=grouped?grouping(p):std::vector<double>(input.size(),-1.);
        for(auto& e:edges){
            if(!e.active)continue;
            auto& x=rows[e.i];auto& y=rows[e.j];
            int d=std::max(x.degree,y.degree);
            double q=0,C=0,b=0,c=0;
            for(auto k:{e.i,e.j}){
                auto& a=bodies[k];auto& r=rows[k];
                Kick kick=k==e.i?e.di:e.dj;
                double qi=a.q(kick),ci=2*a.dot(r.mean,kick)-qi;
                double v=double(d)*r.B/r.degree-ci;
                require(v>=-1.e-11*(1+r.B+qi),"negative allocated variance");
                q+=qi;C+=ci;
                b+=ci+r.T*(ci-qi);
                c+=std::max(0.,v)*(1-r.T*r.T);
            }
            double t=0;
            if(d>1 && e.bias<=(1.-p.law.z)*std::max(0.,-e.g)){
                ++eligible;
                if(x.active==1 && y.active==1)++special;
                require(plan[e.i]==plan[e.j],"asymmetric plan");
                if(plan[e.i]>=0)t=plan[e.i];
                else if(x.active==1 && y.active==1)t=d-1;
                else if(C>=0 && q>0){
                    // Locate the rightmost admissible point by bisection;
                    // this is independent of the GPU quadratic formula.
                    double lo=0.,hi=1.;
                    for(int it=0;it<64;++it){
                        double m=(lo+hi)/2;
                        if(q*m*m+b*m<=c)lo=m;else hi=m;
                    }
                    t=lo;
                    require(q*t*t+b*t<=c+1.e-13*(q+std::abs(b)+c),"quadratic infeasible");
                }
            }else if(d>1)++blocked;
            require(t>=0 && 1+t<=d,"individual edge weight");
            require(t*e.work()<=1.e-11*(1+e.rebound+e.correction+e.friction),"positive work amplified");
            stats.changed+=t>0;stats.peak=std::max(stats.peak,t);
            double w=(1+t)/d;
            x.update=x.update+e.di*w;
            y.update=y.update+e.dj*w;
            x.separate+=w*bodies[e.i].q(e.di);
            y.separate+=w*bodies[e.j].q(e.dj);
            stats.rebound+=w*e.rebound;stats.correction+=w*e.correction;
            stats.friction+=w*e.friction;
            stats.work0+=e.work()/d;stats.work+=w*e.work();
            stats.marginal+=.5*t*C/d;
        }
        auto closingAfter=[&](const Edge& e,bool local){
            auto vel=[&](size_t k,V arm){
                Body b=bodies[k];
                b.velocity=b.velocity+(local?rows[k].update:rows[k].mean);
                return b.contact(arm);
            };
            return simd_dot(vel(e.j,e.rj)-vel(e.i,e.ri),e.n)<-1.e-9;
        };
        for(auto& e:edges){closing0+=closingAfter(e,false);closing+=closingAfter(e,true);}
        for(size_t k=0;k<bodies.size();++k){
            auto& a=bodies[k];auto& r=rows[k];
            stats.loss+=.5*(r.separate-a.q(r.update));
            stats.quadratic+=.5*a.q(r.update-r.mean);
            afterDegree+=.5*a.q(a.velocity+r.mean);
            a.velocity=a.velocity+r.update;
            beforeDrift+=a.kinetic();
            r.walls=drift(a,p,stats.wall);walls+=r.walls;
            out+=a.kinetic();
        }
        double tol=2.e-11*(1+in+out+stats.baseline+stats.correction);
        require(stats.loss>=-tol && stats.loss<=stats.baseline+tol,"dissipation interval");
        require(stats.work<=stats.work0+tol,"positive work increase");
        require(stats.rebound>=-tol && stats.correction>=-tol && stats.friction>=-tol &&
                stats.wall>=-tol && out<=in+cap+tol,"work signs/cap");
        require(std::abs(afterDegree-in+stats.baseline-stats.work0)<=tol,"degree budget");
        require(std::abs(beforeDrift-in+stats.loss-stats.work)<=tol,"corrected budget");
        require(std::abs(out-in-stats.change())<=tol,"drift budget");
        require(std::abs(stats.balance())<=tol,"marginal identity");
    }
};

struct GPU {
    id<MTLDevice> dev;
    id<MTLLibrary> lib;
    id<MTLCommandQueue> queue;
    explicit GPU(const char* path){
        dev=MTLCreateSystemDefaultDevice();
        require(dev!=nil,"missing GPU");
        NSError* error=nil;
        lib=[dev newLibraryWithURL:[NSURL fileURLWithFileSystemRepresentation:path isDirectory:NO relativeToURL:nil]
                          error:&error];
        if(!lib)throw std::runtime_error(error?error.localizedDescription.UTF8String:"missing library");
        queue=[dev newCommandQueue];require(queue!=nil,"missing command queue");
        fprintf(stderr,"%s\n",dev.name.UTF8String);
    }
    Buffer buffer(NSUInteger bytes){
        auto b=[dev newBufferWithLength:bytes options:MTLResourceStorageModeShared];
        require(b!=nil,"buffer allocation");
        return b;
    }
    template<class F> double command(F encode){
        @autoreleasepool{
            auto cb=[queue commandBuffer];encode(cb);[cb commit];[cb waitUntilCompleted];
            if(cb.status!=MTLCommandBufferStatusCompleted)
                throw std::runtime_error(cb.error?cb.error.localizedDescription.UTF8String:"command buffer failed");
            return 1.e3*(cb.GPUEndTime-cb.GPUStartTime);
        }
    }
};
struct Simulation {
    GPU& gpu;
    Cluster cluster;
    Buffer src,dst;
    Simulation(GPU& g,ContactParams p,bool audit,bool grouped=true):gpu(g),cluster(g.dev,g.lib,p,audit,grouped),
        src(g.buffer(p.bins.w*sizeof(Grain))),dst(g.buffer(src.length)){}
    void load(const Grains& v){
        require(src.length==v.size()*sizeof(Grain),"input size");
        std::memcpy(src.contents,v.data(),src.length);
    }
    double step(bool local=true,float dt=0){
        return gpu.command([&](auto cb){cluster.step(cb,src,dst,dt,local);});
    }
    const Grain* bodies()const{return static_cast<const Grain*>(dst.contents);}
    const float4* diagnostics()const{return static_cast<const float4*>(cluster.diagnostics().contents);}
    const ClusterLedger* ledger()const{return static_cast<const ClusterLedger*>(cluster.ledger().contents);}
    Grains result()const{return {bodies(),bodies()+dst.length/sizeof(Grain)};}
};
struct Conserved {
    V p={},l={};
    double nP=0,nL=0,K=0;
    explicit Conserved(const Grains& v){
        for(auto g:v){
            Body b(g);
            V momentum=b.m*b.velocity.u;
            V angular=b.m*b.velocity.l+simd_cross(b.x,momentum);
            K+=b.kinetic();p+=momentum;l+=angular;
            nP+=simd_length(momentum);nL+=simd_length(angular);
        }
    }
};

// Optional binary readback for exact, solver-independent checks. A complete
// trace is identified by a zero-sized record carrying the record count.
class Trace {
    FILE* f=nullptr;
    uint32_t count=0;
    void put(const void* data,size_t len){
        require(f && std::fwrite(data,1,len,f)==len,"trace write failed");
    }
public:
    Trace()=default;
    Trace(const Trace&)=delete;
    Trace& operator=(const Trace&)=delete;
    ~Trace(){if(f)std::fclose(f);}
    explicit operator bool()const{return f!=nullptr;}
    void start(const char* path){
        f=std::fopen(path,"wbx");
        require(f!=nullptr,"trace requires a new, writable file");
        put("KACBODY1",8);
    }
    void save(const std::string& label,ContactParams p,bool grouped,unsigned walls,
              const Grains& input,const Grains& baseline,const Simulation& result){
        size_t n=input.size();
        require(n==baseline.size() && n==p.bins.w && n<=0xffffff && label.size()<256
             && result.ledger(),"invalid trace record");
        uint32_t key[]={uint32_t(n),uint32_t(label.size()),uint32_t(grouped),walls};
        put(key,sizeof(key));put(&p.law,sizeof(p.law));put(&p.box,sizeof(p.box));
        put(label.data(),label.size());
        put(input.data(),n*sizeof(Grain));put(baseline.data(),n*sizeof(Grain));
        put(result.bodies(),n*sizeof(Grain));put(result.ledger(),n*sizeof(ClusterLedger));
        ++count;
    }
    void finish(){
        uint32_t trailer[]={0,count,0,0};
        put(trailer,sizeof(trailer));
        FILE* stream=f;f=nullptr;
        require(std::fclose(stream)==0,"trace close failed");
    }
};
Trace trace;
unsigned wallCount(const Simulation& run,size_t n){
    unsigned total=0;
    for(size_t i=0;i<n;++i){
        auto d=run.diagnostics()[i];
        require(d.w==0 && d.z>=0 && d.z<=3,"invalid wall record");
        total+=unsigned(d.z);
    }
    return total;
}
struct Comparison {
    Stats cpu,gpu;
    uint64_t n=0,pairs=0,tests=0,special=0,blocked=0,eligible=0,closing0=0,closing=0,walls=0;
    int degree=0;
    bool grouped=true;
    uint64_t groups=0,fallback=0;
    double dK=0,dP=0,dL=0,dV=0,dX=0,dN=0,dEll=0,dDepth=0,dLedger=0,dBalance=0,dLoss=0;
    void compare(const std::string& name,const Grains& initial,ContactParams p,GPU* device,bool compareBase=false){
        Oracle truth(initial,p,grouped);
        groups+=truth.groups;fallback+=truth.fallback;
        ++n;tests+=initial.size()*(initial.size()-1)/2;pairs+=truth.edges.size();
        cpu.add(truth.stats);special+=truth.special;blocked+=truth.blocked;eligible+=truth.eligible;
        closing0+=truth.closing0;closing+=truth.closing;walls+=truth.walls;
        for(auto& r:truth.rows)degree=std::max(degree,r.degree);
        if(!device)return;
        Simulation s(*device,p,true,grouped);s.load(initial);
        Grains baseline;
        unsigned degreeWalls=0;
        if(compareBase || trace){
            s.step(false);
            if(trace){baseline=s.result();degreeWalls=wallCount(s,initial.size());}
        }
        if(compareBase){
            Contact control(device->dev,device->lib,p);
            auto output=device->buffer(s.src.length);
            device->command([&](auto cb){control.step(cb,s.src,output);});
            require(!s.cluster.ledger() && std::memcmp(output.contents,s.dst.contents,s.dst.length)==0 &&
                !std::memcmp(control.diagnostics().contents,s.diagnostics(),initial.size()*sizeof(float4)),
                name+" baseline selector disagrees");
        }
        s.step();
        require(s.cluster.ledger()!=nil,name+" missing work record");
        Grains final=s.result();
        Stats ledger;
        for(size_t k=0;k<initial.size();++k){
            std::string id=name+"["+std::to_string(k)+"]";
            auto& a=truth.bodies[k];
            auto& r=truth.rows[k];
            auto g=final[k];auto d=s.diagnostics()[k];
            require(d.w==0,id+" error "+std::to_string(d.w));
            require(d.x==r.degree && d.z==r.walls,id+" contact or wall count");
            require(g.n.w==initial[k].n.w && g.x.w==initial[k].x.w && g.u.w==initial[k].u.w &&
                    g.ell.w==initial[k].ell.w,id+" metadata");
            require(std::abs(sq(xyz(g.n))-1)<5.e-7,id+" orientation");
            auto accept=[&](double& maximum,double x,double eps,const std::string& field){
                maximum=std::max(maximum,x);
                if(!(x<=eps))fprintf(stderr,"%s %s %.12g > %.12g\n",id.c_str(),field.c_str(),x,eps);
                require(x<=eps,id+" mismatch "+field);
            };
            accept(dDepth,std::abs(d.y-r.depth),1.5e-7,"depth");
            accept(dV,simd_length(xyz(g.u)-a.velocity.u),2.e-5,"velocity");
            accept(dX,simd_length(xyz(g.x)-a.x),2.e-6,"position");
            accept(dN,simd_length(xyz(g.n)-a.n),3.e-6,"axis");
            accept(dEll,simd_length(xyz(g.ell)-a.velocity.l),1.5e-6,"angular momentum");
            auto terms=s.ledger()[k];
            require(terms.loss.z>=0 && terms.loss.w>=0 && terms.correction.x>=0,
                    id+" unsigned single-contact work");
            require((p.law.y!=0 || terms.loss.w==0) && (p.law.z!=1 || terms.loss.z==0) &&
                    (p.law.w!=0 || terms.correction.x==0),id+" zero material coefficient");
            ledger.absorb(terms);
        }
        if(trace)trace.save(name,p,grouped,degreeWalls+truth.walls,initial,baseline,s);
        gpu.add(ledger);
        Conserved before(initial),after(final);
        double scale=1+before.K+after.K;
        dK=std::max({dK,std::abs(after.K-truth.out)/scale,
                       std::abs(after.K-before.K-ledger.change())/scale});
        dLedger=std::max(dLedger,ledger.deviation(truth.stats)/scale);
        dBalance=std::max(dBalance,std::abs(ledger.balance())/scale);
        dLoss=std::max({dLoss,-ledger.loss/scale,(ledger.loss-ledger.baseline)/scale,
                          (ledger.work-ledger.work0)/scale});
        require(dK<2.e-6 && dLedger<2.e-6 && dBalance<2.e-6 && dLoss<2.e-6,name+" energy");
        require(after.K<=before.K+truth.cap+2.e-6*scale,name+" work cap");
        if(!truth.walls){
            dP=std::max(dP,simd_length(after.p-before.p)/(1+after.nP+before.nP));
            dL=std::max(dL,simd_length(after.l-before.l)/(1+after.nL+before.nL));
            require(dP<1.e-6 && dL<1.e-6,name+" momentum");
        }
        if(compareBase){
            Simulation noLedger(*device,p,false,grouped);noLedger.load(initial);noLedger.step();
            require(!noLedger.cluster.ledger() && !std::memcmp(noLedger.bodies(),s.bodies(),s.dst.length) &&
                 !std::memcmp(noLedger.diagnostics(),s.diagnostics(),initial.size()*sizeof(float4)),
                 name+" enabling ledger changed the trajectory");
            s.step();
            require(!std::memcmp(s.bodies(),final.data(),s.dst.length),name+" nondeterministic update");
        }
    }
    void print(const char* label,bool device)const{
        printf("%s inputs=%llu tests=%llu pairs=%llu max_degree=%d eligible=%llu guarded=%llu "
               "single=%llu changed=%llu closing=%llu->%llu walls=%llu groups=%llu fallback=%llu\n",label,n,tests,pairs,degree,
               eligible,blocked,special,cpu.changed,closing0,closing,walls,groups,fallback);
        auto show=[&](const char* target,const Stats& s){
            printf("  %s D0=%.10g D=%.10g work0=%.10g work=%.10g R=%.10g F=%.10g C=%.10g H=%.10g "
                "changed=%llu peak_t=%.9g\n",target,s.baseline,s.loss,s.work0,s.work,s.rebound,
                s.friction,s.correction,s.wall,s.changed,s.peak);
        };
        show("CPU",cpu);
        if(device){
            show("GPU",gpu);
            printf("  max dx=%.8g du=%.8g dn=%.8g dell=%.8g depth=%.8g dK=%.8g dP=%.8g dL=%.8g "
                   "ledger=%.8g marginal=%.8g signs=%.8g\n",dX,dV,dN,dEll,dDepth,dK,dP,dL,
                   dLedger,dBalance,dLoss);
        }
    }
};

Grains tetra(V center=V{1,1,1},bool one=false){
    constexpr double h=463./16384.;
    Grains g;
    for(auto offset:{V{h,h,h},V{h,-h,-h},V{-h,h,-h},V{-h,-h,h}}){
        double speed=one && g.size()>=2?32:-16;
        g.push_back(grain(center+offset,speed*offset));
    }
    return g;
}
void symmetric(GPU* device){
    Comparison tests;
    for(int n=2;n<=4;++n){
        Grains g;
        if(n==4)g=tetra();
        else for(int i=0;i<n;++i){
            double angle=i*2*std::numbers::pi/n;
            V offset=(.078/(2*std::sin(std::numbers::pi/n)))*V{std::cos(angle),0,std::sin(angle)};
            g.push_back(grain(V{1,1,1}+offset,-16*offset));
        }
        auto p=params(n);
        tests.compare("simplex",g,p,device,true);
        Oracle truth(g,p);
        require(truth.edges.size()==size_t(n*(n-1)/2),"incomplete simplex");
        double expected=1./((n-1)*(n-1));
        require(std::abs(truth.afterDegree/truth.in-expected)<3.e-6 &&
            std::abs(truth.out/truth.in-1)<3.e-6,"simplex ratio");
        printf("simplex N=%d K0/Kin=%.12g K/Kin=%.12g",n,truth.afterDegree/truth.in,truth.out/truth.in);
        if(device){
            Simulation run(*device,p,true);run.load(g);
            run.step(false);
            double baseline=Conserved(run.result()).K/truth.in;
            run.step();
            double ratio=Conserved(run.result()).K/truth.in;
            require(std::abs(baseline-expected)<3.e-6 && std::abs(ratio-1)<3.e-6,"GPU simplex ratio");
            for(size_t i=0;i<g.size();++i)
                require(simd_length(xyz(run.bodies()[i].u)+xyz(g[i].u))<3.e-6,"reflected simplex");
            printf(" GPU_base=%.12g GPU_corrected=%.12g",baseline,ratio);
        }
        puts("");
    }
    auto single=tetra(V{1,1,1},true);
    tests.compare("one active",single,params(4),device,true);
    require(tests.special==1 && tests.cpu.peak==2,"active pair in degree-three graph");
    auto rest=tetra();
    for(auto& g:rest)g.u.xyz=float3{};
    tests.compare("stationary bias",rest,params(4,.18,.2,.05),device,true);
    require(tests.cpu.correction>0 && tests.blocked==6,"bias work guard");
    tests.print("symmetric and controls",device);
}

// Exact sign for the two stored states, even for tiny angular residues.
// Every float with |x|<=1 is m*2^(s-149), where m fits in 24 bits.
// The sum 2^596 sum(2 a²|u|² + 5|ell|²) fits in 603 bits for four balls.
struct Exact {
    std::array<uint64_t,10> words={};
    void add(__uint128_t m,int shift){
        for(;m;m>>=1,++shift)if(m&1){
            size_t index=size_t(shift/64);
            uint64_t value=uint64_t(1)<<(shift%64);
            do {
                require(index<words.size(),"exact sum overflow");
                auto& word=words[index++];
                word+=value;
                value=word<value;
            }while(value);
        }
    }
    int compare(const Exact& b)const{
        for(size_t i=words.size();i>0;--i){
            auto lhs=words[i-1],rhs=b.words[i-1];
            if(lhs!=rhs)return lhs>rhs?1:-1;
        }
        return 0;
    }
};
struct Part {
    __uint128_t m;
    int s;
    explicit Part(float value){
        require(std::abs(value)<=1.f,"tetra input bound");
        int e=0;
        m=static_cast<uint32_t>(std::ldexp(std::frexp(std::abs(double(value)),&e),24));
        s=e+125;
        while(m && !(m&1)){m>>=1;++s;}
        require(s>=0 && std::ldexp(double(m),s-149)==std::abs(double(value)),"float decomposition");
    }
};
Exact exactTetra(const Grain* state){
    Exact sum;
    for(int i=0;i<4;++i){
        auto a=state[i];
        require(a.x.w==.04f && a.n.w==.04f && a.u.w==1000,"tetra equal masses");
        Part radius(a.x.w);
        for(int j=0;j<3;++j){
            Part v(a.u[j]),l(a.ell[j]);
            sum.add(radius.m*radius.m*v.m*v.m,1+2*radius.s+2*v.s);
            sum.add(5*l.m*l.m,298+2*l.s);
        }
    }
    return sum;
}
void restitutionSweep(GPU* device){
    auto g=tetra();
    for(float e:{0.f,.05f,.125f,std::nextafter(.2f,0.f),.2f,std::nextafter(.2f,1.f),
                 .25f,.5f,.75f,1.f}){
        auto p=params(4,0,0,e);
        Oracle model(g,p);
        double base=std::pow((1.-2.*e)/3,2),target=double(e)*e;
        require(std::abs(model.afterDegree/model.in-base)<1.e-11 &&
                std::abs(model.out/model.in-target)<1.e-11,"tetrahedron threshold formula");
        if(!device)continue;
        Simulation run(*device,p,true);run.load(g);
        run.step(false);double before=Conserved(run.result()).K/model.in;
        auto savedDegree=run.result();
        auto original=exactTetra(run.bodies());
        run.step();double revised=Conserved(run.result()).K/model.in;
        int delta=exactTetra(run.bodies()).compare(original);
        if(trace)trace.save("sweep",p,true,wallCount(run,4),g,savedDegree,run);
        require(std::abs(before-base)<3.e-6 && std::abs(revised-target)<3.e-6,
                "GPU restitution threshold");
        if(std::abs(double(e)-.2)>1.e-6)
            require((delta>0)==(double(e)>.2) && delta!=0,"wrong exact sign away from the threshold");
        Stats ledger;
        for(int i=0;i<4;++i)ledger.absorb(run.ledger()[i]);
        require(std::abs(ledger.loss/model.in)<3.e-6,"tetrahedron corrected loss");
        printf("sweep e=%.12g K0=%.11g K=%.11g D0=%.11g D=%.11g W=%.11g exact_sign=%d ratio_delta=%.11g\n",
            e,before,revised,ledger.baseline/model.in,ledger.loss/model.in,ledger.work/model.in,
            delta,revised-before);
    }
}
void randomCases(GPU* device){
    for(bool grouped:{false,true})for(float beta:{0.f,.18f}){
        Rand r;
        Comparison tests;tests.grouped=grouped;
        for(int k=0;k<64;++k)@autoreleasepool{
            Grains g;for(int i=0;i<32;++i)g.push_back(r.body(V{1,1,1}+r.vector(.125)));
            auto p=params(32,beta,k%2?.35f:0.f,k%4<2?1.f:.05f);
            tests.compare("sample "+std::to_string(k),g,p,device,k%16==0);
        }
        tests.print(grouped?(beta==0?"group beta=0":"group beta=.18"):
                            (beta==0?"edge beta=0":"edge beta=.18"),device);
        require(tests.pairs==1760 && tests.cpu.changed>0 && tests.cpu.loss<tests.cpu.baseline,
                "common cases or improvement missing");
    }
}

void denseCases(GPU* device){
    Rand r;Comparison dense;
    for(int k=0;k<16;++k)@autoreleasepool{
        Grains g;
        for(int i=0;i<127;++i)g.push_back(r.body(V{1,1,1}+r.vector(.165)));
        dense.compare("dense "+std::to_string(k),g,params(127,k%2?.18f:0.f,.2f,.05f),device,k%8==0);
    }
    dense.print("dense",device);
    require(dense.degree>7 && dense.cpu.changed>0,"dense coverage");
    Grains walls;
    for(int j=0;j<3;++j)for(int sign:{-1,1}){
        V axis=double(sign)*basis(j);
        walls.push_back(grain(V{1,1,1}+.964*axis,1.6*axis+r.vector(.05),r.vector(1),r.vector(.001),.04,.036));
    }
    walls.push_back(grain(V{.03,.03,.03},V{-.7,-.6,-.8},V{1,2,3},V{.001,0,.001},.04,.036));
    auto corner=tetra(V{.061,.061,.061});
    for(auto& g:corner)g.x.xyz+=float3{0,.96f,.96f};
    walls.insert(walls.end(),corner.begin(),corner.end());
    Comparison w;
    w.compare("walls",walls,params(walls.size(),.18,.2,.05),device,true);
    w.print("walls",device);
    require(w.walls>=9 && w.cpu.wall>0,"wall coverage");
    Grains pile;
    for(int i=0;i<512;++i){
        V x=V{1.05,1.05,1.05}+r.vector(.009);
        V u=r.vector(.4),n=r.vector(1),l=r.vector(.001);
        pile.push_back(grain(x,u,n,l,.04,.036));
    }
    Comparison big;
    big.compare("one bin",pile,params(512,0,.2,.05),device,true);
    big.print("one bin",device);
    require(big.degree==511 && big.pairs==130816,"lost large rows");
    if(!device)return;
    pile.push_back(grain(V{1.06,1.05,1.05},V{0,0,0}));
    Simulation overflow(*device,params(513),true);overflow.load(pile);overflow.step();
    require(!std::memcmp(overflow.dst.contents,pile.data(),overflow.dst.length),"overload changed state");
    for(int i=0;i<513;++i)require(overflow.diagnostics()[i].w==16,"missing overload");
    auto sample=tetra();
    Simulation run(*device,params(4),true);
    run.load(sample);run.step(true,.001f);
    auto cfg=params(4);cfg.box.w=.001f;
    Simulation fixed(*device,cfg,true);fixed.load(sample);fixed.step();
    require(!std::memcmp(run.dst.contents,fixed.dst.contents,run.dst.length),"dt override");
    sample[0].x.y=NAN;run.load(sample);run.step();
    require(run.diagnostics()[0].w==1,"invalid input flag");
    bool rejected=false;
    try{run.step(true,-.01f);}catch(const std::invalid_argument&){rejected=true;}
    require(rejected,"negative dt accepted");
    printf("overload=513 invalid input and time overrides checked\n");
}
// Fixed 128 x 32 x 128 array of noninteracting tetrahedra. Each group
// has all six simultaneous contacts. Permute the input IDs bijectively.
// This is one step in each mode, not a throughput test or a long trajectory.
void swarm(GPU& gpu){
    constexpr unsigned n=128*32*128*4;
    ContactParams p={{200,50,200,n},{20,5,20,.003f},{.1f,0,1,0}};
    Simulation run(gpu,p,true);
    auto src=static_cast<Grain*>(run.src.contents);
    for(unsigned j=0;j<n/4;++j){
        V center=(5./32)*V{.5+j%128,.5+j/16384,.5+j/128%128};
        auto batch=tetra(center);
        for(unsigned k=0;k<4;++k)
            src[((j*4+k)*2654435761u+0x79b9u)&(n-1)]=batch[k];
    }
    puts("mode,bodies,pairs,changed,max_du,K_ratio,D0_J,D_J,dP_per_mass,dL_per_mass");
    for(bool correct:{false,true}){
        run.step(correct);
        const Grain* after=run.bodies();
        const float4* diag=run.diagnostics();
        const ClusterLedger* logs=run.ledger();
        Stats stats;
        uint64_t degree=0;
        double prior=0,next=0,peak=0;
        V momentum={},angular={};
        for(unsigned i=0;i<n;++i){
            auto x=diag[i];
            if(!(x.x==3 && x.y>0 && x.y<1.e-4f && x.z==0 && x.w==0))
                throw std::runtime_error("swarm graph "+std::to_string(i));
            degree+=uint64_t(x.x);
            if(correct)stats.absorb(logs[i]);
            V start=xyz(src[i].u),finish=xyz(after[i].u),spin=xyz(after[i].ell);
            double r=src[i].x.w;
            prior+=sq(start);
            next+=sq(finish)+2.5*sq(spin)/(r*r);
            if(!std::isfinite(next))throw std::runtime_error("nonfinite swarm energy");
            peak=std::max(peak,simd_length(finish+(correct?1.:1./3.)*start));
            momentum+=finish-start;
            angular+=simd_cross(xyz(after[i].x),finish)+spin-simd_cross(xyz(src[i].x),start);
        }
        require(degree==3ull*n && peak<3.e-6,"swarm velocity");
        double K=.5*(4*std::numbers::pi/3)*1000*std::pow(double(.04f),3)*prior;
        require(!correct || (stats.changed==degree/2 && std::abs(stats.loss)<2.e-6*K),
                "swarm eligible count");
        require(std::abs(next/prior-(correct?1.:1./9.))<3.e-6,"swarm ratio");
        require(simd_length(momentum)<1.e-6*n && simd_length(angular)<2.e-5*n,"swarm momentum");
        printf("%s,%u,%llu,%llu,%.12g,%.12g,",correct?"group":"degree",n,degree/2,stats.changed,peak,next/prior);
        if(correct)printf("%.12g,%.12g,",stats.baseline,stats.loss);else printf(",,");
        printf("%.12g,%.12g\n",simd_length(momentum)/n,simd_length(angular)/n);
    }
}
double quantile(std::vector<double> v,double p){
    std::sort(v.begin(),v.end());
    if(p==.5)return .5*(v[v.size()/2]+v[(v.size()-1)/2]);
    return v[size_t(std::ceil(p*v.size())-1)];
}
void benchmark(GPU& gpu,int n,int steps,const std::string& scene){
    require(n>=1024 && n<=2097152 && steps>=8 && steps<=1024,"benchmark range");
    bool regular=scene=="tetra";
    require(regular || scene=="ordered" || scene=="shuffled" || scene=="cluster","benchmark scene");
    if(regular)require(n%4==0,"tetra count");
    else require(n<=2000000,"array count");
    ContactParams p={{200,50,200,unsigned(n)},{20,5,20,.003f},{.1f,.2f,.05f,.18f}};
    Grains initial;initial.reserve(n);Rand r;
    if(regular){
        p.law={.1f,0,1,0};
        for(int j=0;j<n/4;++j){
            V center=(5./32)*V{.5+j%128,.5+j/16384,.5+j/128%128};
            auto g=tetra(center);
            initial.insert(initial.end(),g.begin(),g.end());
        }
    }else{
        for(int i=0;i<n;++i){
            int x=i%200,y=i/40000,z=i/200%200;
            V q={.05+.1*x,.05+.09*y,.05+.1*z};
            if(scene=="cluster")q=V{1,1,1}+q*V{.8,.88,.8}+r.vector(.005);
            V u=r.vector(.25);u.x+=x%2?-.45:.45;
            V axis=r.vector(1),ell=r.vector(.0006);
            double a=r.range(.040,.045),c=r.range(.032,.040);
            initial.push_back(grain(q,u,axis,ell,a,c));
        }
        if(scene=="shuffled")
            for(int i=n-1;i>0;--i)std::swap(initial[i],initial[int(r.range(0.,i+1.))]);
    }
    Contact base(gpu.dev,gpu.lib,p);
    Cluster edge(gpu.dev,gpu.lib,p,false,false);
    Cluster grouped(gpu.dev,gpu.lib,p,false,true);
    Cluster audited(gpu.dev,gpu.lib,p,true,true);
    auto input=gpu.buffer(n*sizeof(Grain));
    Buffer output[4];
    for(auto& b:output)b=gpu.buffer(input.length);
    std::memcpy(input.contents,initial.data(),input.length);
    auto measure=[&](int i){
        return gpu.command([&](auto cb){
            if(i==0)base.step(cb,input,output[i]);
            else if(i==1)edge.step(cb,input,output[i]);
            else if(i==2)grouped.step(cb,input,output[i]);
            else audited.step(cb,input,output[i]);
        });
    };
    for(int trial=0;trial<3;++trial)for(int method=0;method<4;++method)measure(method);
    std::array<std::vector<double>,4> times;
    Stats total;
    uint64_t pairs=0;
    double residual=0,signs=0,peakDepth=0;
    auto start=Clock::now();
    puts("step,degree_ms,edge_ms,group_ms,audit_ms,pairs,changed,t_max,D0_J,D_J,W0_J,W_J,R_J,F_J,C_J,H_J,max_overlap_m");
    for(int k=0;k<steps;++k)@autoreleasepool{
        for(int j=0;j<4;++j){
            int method=(j+k)%4;
            times[method].push_back(measure(method));
        }
        require(!std::memcmp(output[2].contents,output[3].contents,input.length) &&
                !std::memcmp(grouped.diagnostics().contents,audited.diagnostics().contents,n*sizeof(float4)),
                "auditing changed a stored bit");
        auto b=static_cast<const float4*>(base.diagnostics().contents);
        auto e=static_cast<const float4*>(edge.diagnostics().contents);
        auto g=static_cast<const float4*>(grouped.diagnostics().contents);
        auto logs=static_cast<const ClusterLedger*>(audited.ledger().contents);
        uint64_t incident=0;
        Stats values;
        double depth=0;
        for(int i=0;i<n;++i){
            if(b[i].w!=0 || e[i].w!=0 || g[i].w!=0 || b[i].x!=e[i].x || b[i].x!=g[i].x ||
               b[i].y!=e[i].y || b[i].y!=g[i].y)
                throw std::runtime_error("diagnostic or graph mismatch at "+std::to_string(k)+":"+std::to_string(i));
            depth=std::max(depth,double(g[i].y));
            incident+=uint64_t(g[i].x);
            values.absorb(logs[i]);
        }
        require(!(incident%2),"unbalanced graph");
        double scale=1+std::abs(values.baseline)+values.rebound+values.correction+values.friction;
        residual=std::max(residual,std::abs(values.balance())/scale);
        signs=std::max({signs,-values.loss/scale,(values.loss-values.baseline)/scale,
                            (values.work-values.work0)/scale});
        require(residual<2.e-6 && signs<2.e-6,"bulk energy diagnostics");
        if(regular)require(incident==3ull*n && values.changed==incident/2,"isolated tetrahedra");
        total.add(values);pairs+=incident/2;
        peakDepth=std::max(peakDepth,depth);
        printf("%d,%.8f,%.8f,%.8f,%.8f,%llu,%llu,%.8g,%.10g,%.10g,%.10g,%.10g,%.10g,%.10g,%.10g,%.10g,%.8g\n",
          k,times[0].back(),times[1].back(),times[2].back(),times[3].back(),incident/2,values.changed,
          values.peak,values.baseline,values.loss,values.work0,values.work,values.rebound,values.friction,
          values.correction,values.wall,depth);
        if(!regular)std::swap(input,output[2]);
    }
    double seconds=std::chrono::duration<double>(Clock::now()-start).count();
    if(regular){
        auto before=static_cast<const Grain*>(input.contents);
        auto original=static_cast<const Grain*>(output[0].contents);
        auto revised=static_cast<const Grain*>(output[2].contents);
        double K=0,baseK=0,newK=0,du=0;
        for(int i=0;i<n;++i){
            K+=Body(before[i]).kinetic();
            baseK+=Body(original[i]).kinetic();
            newK+=Body(revised[i]).kinetic();
            du=std::max(du,simd_length(xyz(revised[i].u)+xyz(before[i].u)));
        }
        require(du<3.e-6 && std::abs(baseK/K-1./9.)<3.e-6 && std::abs(newK/K-1)<3.e-6,"bulk tetrahedron");
        fprintf(stderr,"Repeated input, K_base/K_initial=%.12g K_new/K_initial=%.12g max_du=%.9g\n",
                baseK/K,newK/K,du);
    }
    fprintf(stderr,"%s %d bodies %d sweeps %.4f s host, pairs=%llu changed=%llu "
        "D0=%.10g D=%.10g W0=%.10g W=%.10g marginal=%.9g signs=%.9g overlap=%.8g\n",
        scene.c_str(),n,steps,seconds,pairs,total.changed,total.baseline,total.loss,total.work0,
        total.work,residual,signs,peakDepth);
    for(auto& t:times)
        fprintf(stderr,"median=%.7g p95=%.7g max=%.7g ms\n",quantile(t,.5),quantile(t,.95),quantile(t,1));
}
}

int main(int argc,char** argv)try {
    @autoreleasepool{
        if(argc==3 && std::string(argv[2])=="--swarm"){
            GPU gpu(argv[1]);swarm(gpu);return 0;
        }
        if(argc==6 && std::string(argv[2])=="--bench"){
            GPU gpu(argv[1]);benchmark(gpu,std::stoi(argv[3]),std::stoi(argv[4]),argv[5]);return 0;
        }
        if(argc==4 && std::string(argv[1])!="--cpu" && std::string(argv[2])=="--trace")trace.start(argv[3]);
        require(argc==2 || trace,"Use cluster-test --cpu or cluster-test LIBRARY [--trace NEWFILE | --swarm | --bench COUNT STEPS SCENE]");
        std::unique_ptr<GPU> gpu;
        if(std::string(argv[1])!="--cpu")gpu=std::make_unique<GPU>(argv[1]);
        symmetric(gpu.get());restitutionSweep(gpu.get());randomCases(gpu.get());denseCases(gpu.get());
        if(trace)trace.finish();
    }
    return 0;
}catch(const std::exception& e){
    fprintf(stderr,"cluster-test: %s\n",e.what());return 1;
}
