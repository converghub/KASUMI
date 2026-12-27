// Offline pressure certificate for an open-face MAC grid. C++20.
// Only the proposer uses a floating-point solve. The verifier reconstructs
// all balanced flows and Gram entries from dyadic integers. It never solves.
// The Python front end performs the final exact interval arithmetic.
#include <algorithm>
#include <array>
#include <bit>
#include <cfenv>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <limits>
#include <memory>
#include <stdexcept>
#include <string>
#include <vector>
#if defined(__APPLE__) && !defined(WALL_SERIAL)
#include <dispatch/dispatch.h>
#endif

namespace {
using I = int64_t;
using Wide = __int128_t;
using UWide = __uint128_t;
using std::vector;
using std::array;
using std::string;
constexpr int bits = 48;
constexpr I scale = I(1)<<bits;
constexpr I cellBound = I(1)<<57;
static_assert(std::endian::native==std::endian::little);
static_assert(std::numeric_limits<float>::is_iec559 && sizeof(float)==4);
static_assert(std::numeric_limits<double>::is_iec559 && sizeof(double)==8);
static_assert(sizeof(int)==4);
void require(bool ok, const char* why) {
    if(!ok)throw std::runtime_error(why);
}
template<class T> T add(T a,T b) {
    T c;
    if(__builtin_add_overflow(a,b,&c))throw std::overflow_error("integer sum exceeded its exact envelope");
    return c;
}
template<class T> T sub(T a,T b) {
    T c;
    if(__builtin_sub_overflow(a,b,&c))throw std::overflow_error("integer difference exceeded its exact envelope");
    return c;
}
void product(Wide& sum,I x,I y){sum=add(sum,Wide(x)*Wide(y));}
string text(Wide x) {
    UWide a=x<0?UWide(0)-UWide(x):UWide(x);
    string s;
    do{s+=char('0'+a%10);a/=10;}while(a);
    if(x<0)s+='-';
    std::reverse(s.begin(),s.end());
    return s;
}
void emit(const char* key,Wide value){std::cout<<key<<" "<<text(value)<<"\n";}

struct Header { char tag[8]; uint32_t w,h,d,tick,version,flags; };
static_assert(sizeof(Header)==32);
using Mask=array<int8_t,4>;
using Half=array<uint16_t,4>;
using Pressure=array<uint32_t,2>;
using Pair=array<I,2>;
static_assert(sizeof(Mask)==4 && sizeof(Half)==8 && sizeof(Pressure)==8 && sizeof(Pair)==16);

template<class T> void read(std::istream& f, T* p,size_t n=1) {
    require(bool(f.read(reinterpret_cast<char*>(p),sizeof(T)*n)),"truncated input");
}
template<class T> void write(std::ostream& f,const T* p,size_t n=1) {
    require(bool(f.write(reinterpret_cast<const char*>(p),sizeof(T)*n)),"short output");
}
void ended(std::istream& f) {
    require(f.peek()==std::char_traits<char>::eof() && !f.bad(),"unexpected trailing data or I/O failure");
}

// Binary16 represented exactly on 2^-24. Signed zero has one value.
I half24(uint16_t v){
    unsigned e=(v>>10)&31;
    require(e!=31,"nonfinite half");
    I t=e?(I((v&1023)|1024)<<(e-1)):I(v&1023);
    return v>>15?-t:t;
}
I fixed(uint16_t v){
    I t=half24(v);
    require(-cellBound/(scale>>24)<t && t<cellBound/(scale>>24),"velocity outside Q48 envelope");
    return t*(scale>>24);
}
// An exact binary32 mantissa and exponent. No conversion of the original
// GPU pressure to the lower precision of the auxiliary witnesses is needed.
struct Term{I m;int e;};
Term term(uint32_t a){
    int e=(a>>23)&255;
    require(e!=255,"nonfinite pressure");
    I m=(a&0x7fffff)|(e?0x800000:0);
    return {a>>31?-m:m,e?e-150:-149};
}
bool represents(Term raw,I q48){
    if(!q48||!raw.m)return q48==raw.m;
    auto trim=[](Term t){
        int k=std::countr_zero(uint64_t(t.m));
        return Term{t.m>>k,t.e+k};
    };
    Term a=trim(raw),b=trim({q48,-bits});
    return a.m==b.m&&a.e==b.e;
}
int width(I m){return int(std::bit_width(uint64_t(std::abs(m))));}
// Drop k low bits of a nonnegative mantissa. A tie increments only an odd
// retained integer. All mantissas supplied below have at most 50 bits.
I rounded(I mag,int k){
    if(!k)return mag;
    if(k>50)return 0;
    I q=mag>>k,rem=mag-(q<<k),tie=I(1)<<(k-1);
    return q+(rem>tie||(rem==tie&&(q&1)));
}
Term normalize32(Term t){
    if(!t.m)return {0,-149};
    int shift=std::max(width(t.m)-24,-149-t.e);
    I a=std::abs(t.m);
    I q=shift<0?a<<(-shift):rounded(a,shift);
    t.e+=shift;
    if(q==(I(1)<<24)){q>>=1;t.e++;}
    require(t.e<=104,"binary32 overflow in pressure replay");
    return {t.m<0?-q:q,t.e};
}
Term plus32(Term a,Term b){
    if(!a.m)return b;
    if(!b.m)return a;
    if(a.e<b.e)std::swap(a,b);
    // At a power of two the lower gap halves, so require a strict
    // quarter-unit bound. Inputs have canonical binary32 significands.
    int gap=a.e-b.e;
    if(gap>=26)return a;
    return normalize32({a.m*(I(1)<<gap)+b.m,b.e});
}
I storeHalf(Term sum){
    if(!sum.m)return 0;
    require(sum.e+width(sum.m)<=16,"velocity overflows half");
    int drop=std::max({0,width(sum.m)-11,-24-sum.e});
    I mag=rounded(std::abs(sum.m),drop)<<(sum.e+drop+24);
    require(mag<(I(1)<<40),"rounded velocity overflows half");
    return sum.m<0?-mag:mag;
}
I replay(I u24,Term pi,Term pj,Term* difference=nullptr,Term* added=nullptr){
    Term dp=plus32(pi,{-pj.m,pj.e});
    Term sum=plus32(normalize32({u24,-24}),dp);
    if(difference)*difference=dp;
    if(added)*added=sum;
    return storeHalf(sum);
}
struct Sum {
    // e lies in [-298,208] for products of binary32 terms or Q24 inputs.
    array<Wide,507> bin{};
    void put(Term x,Term y,I factor=1) {
        // Q24 signed six-face sums are strictly below 2^36 and mantissas
        // below 2^24. Even 18 terms per cell over 2^24 cells fit here.
        bin[size_t(x.e+y.e+298)]+=Wide(x.m)*y.m*factor;
    }
    // (t + a - b)^2
    void square(Term t,Term a,Term b){
        put(t,t);put(a,a);put(b,b);put(a,b,-2);put(t,a,2);put(t,b,-2);
    }
    void square(I w,Term a,Term b){square({w,-24},a,b);}
    void print(const char* key)const {
        std::cout<<key;
        for(size_t j=0;j<bin.size();++j)
            if(bin[j])std::cout<<" "<<int(j)-298<<":"<<text(bin[j]);
        std::cout<<"\n";
    }
};

// Test the two other binary parenthesizations of u+pi-pj. The optional
// report contains both a uniform-per-axis rejection test and a relaxation
// allowing a different choice on every face whose saved half agrees.
struct Orders {
    int mismatches[2][3]{};
    int ambiguous=0;
    Sum lower,upper;
    static bool smaller(Term a,Term b){
        // Canonical binary32 normal significands have 24 bits, subnormal
        // numbers and zero share the minimum exponent.
        if(a.e!=b.e)return a.e<b.e;
        return std::abs(a.m)<std::abs(b.m);
    }
    void observe(int axis,I u24,Term pi,Term pj,Term standard,I saved){
        Term u=normalize32({u24,-24}),minus{-pj.m,pj.e};
        Term alt[2]={plus32(plus32(u,pi),minus),plus32(plus32(u,minus),pi)};
        Term lo=standard,hi=standard;
        bool different=false;
        for(int k=0;k<2;++k){
            auto z=alt[k];
            // |saved|<512. Candidates outside the half range cannot agree.
            if(z.e+width(z.m)>10||storeHalf(z)!=saved){++mismatches[k][axis];continue;}
            if(z.m!=standard.m||z.e!=standard.e)different=true;
            if(smaller(z,lo))lo=z;
            if(smaller(hi,z))hi=z;
        }
        ambiguous+=different;
        lower.put(lo,lo);upper.put(hi,hi);
    }
    void print()const{
        emit("left_x",mismatches[0][0]);emit("left_y",mismatches[0][1]);emit("left_z",mismatches[0][2]);
        emit("right_x",mismatches[1][0]);emit("right_y",mismatches[1][1]);emit("right_z",mismatches[1][2]);
        emit("ambiguous",ambiguous);
        lower.print("pre_min");upper.print("pre_max");
    }
};

struct Box {
    Header hd{};
    int x=0,y=0,z=0,n=0;
    array<int,3> stride{};
    vector<Mask> m;
    vector<Half> u,v;
    vector<Pressure> p;
    explicit Box(const std::filesystem::path& path){
        std::ifstream f(path,std::ios::binary);
        read(f,&hd);
        require(!std::memcmp(hd.tag,"KASWALL1",8)&&hd.version==1&&!hd.flags,"not a KASWALL1 v1 snapshot");
        constexpr uint32_t cap=1u<<24;
        require(hd.w&&hd.h&&hd.d&&hd.w<=4096&&hd.h<=4096&&hd.d<=4096&&
                uint64_t(hd.w)*hd.h*hd.d<=cap,"invalid or unsupported grid");
        x=int(hd.w);y=int(hd.h);z=int(hd.d);n=x*y*z;
        require(std::filesystem::file_size(path)==32+28*size_t(n),"snapshot length mismatch");
        stride={1,x,x*y};
        m.resize(n);u.resize(n);v.resize(n);p.resize(n);
        read(f,m.data(),n);read(f,u.data(),n);read(f,v.data(),n);read(f,p.data(),n);
        ended(f);
    }
    float pressure(int i)const{return std::bit_cast<float>(p[i][0]);}
    void validate(Orders* orders=nullptr)const{
        Sum ideal,rounding,afterSub,afterAdd,errSub,errAdd,errHalf,errRhs;
        int roundedRhs=0;
        int faces=0,active=0;
        Wide uu=0,vv=0,du=0,dv=0;
        for(int i=0;i<n;++i){
            int pos[]={i%x,i/x%y,i/(x*y)};
            int dim[]={x,y,z};
            bool fluid=m[i][3]>=0;
            active+=fluid;
            half24(u[i][3]);half24(v[i][3]);
            auto pi=term(p[i][0]);
            I a=0,b=0;
            for(int j=0;j<3;++j) {
                int s=stride[j];
                bool open=fluid && pos[j]+1<dim[j] && m[i+s][3]>=0;
                require((m[i][j]>0)==open,"face and solid mask disagree");
                I src=fixed(u[i][j]),saved=fixed(v[i][j]);
                product(uu,src,src);product(vv,saved,saved);
                a-=src;b-=saved;
                if(pos[j]){
                    a+=fixed(u[i-s][j]); b+=fixed(v[i-s][j]);
                }
                if(!open){
                    require(!src&&!saved,"flux through closed face");
                    continue;
                }
                ++faces;
                auto pj=term(p[i+s][0]);
                I u24=half24(u[i][j]),v24=half24(v[i][j]);
                Term dp{},sum{};
                require(replay(u24,pi,pj,&dp,&sum)==v24,"stored face disagrees with pressure replay");
                if(orders)orders->observe(j,u24,pi,pj,sum,v24);
                ideal.square(u24,pi,pj);
                rounding.square(v24-u24,pj,pi);
                // c0=u+pi-pj, c1=u+dp, c2=sum, c3=v. Keep signed energy
                // increments separate from squared norm discrepancies.
                Term vel{u24,-24},savedVel{v24,-24};
                afterSub.put(vel,vel);afterSub.put(vel,dp,2);afterSub.put(dp,dp);
                afterAdd.put(sum,sum);
                errSub.square(dp,pj,pi);
                errAdd.square(sum,{-dp.m,dp.e},vel);
                errHalf.put(savedVel,savedVel);errHalf.put(sum,sum);errHalf.put(savedVel,sum,-2);
            }
            // A pressure texture can contain a rounded RHS. The certification
            // always uses the exact signed incidence sum instead. Accept an
            // inexact field only if a binary32 three-term reduction explains it.
            Term raw=term(p[i][1]);
            if(!represents(raw,a)){
                Term component[3];
                for(int j=0;j<3;++j){
                    I incoming=pos[j]?half24(u[i-stride[j]][j]):0;
                    component[j]=normalize32({incoming-half24(u[i][j]),-24});
                }
                bool found=false;
                for(int j=0;j<3;++j){
                    Term val=plus32(component[j],plus32(component[(j+1)%3],component[(j+2)%3]));
                    if(val.m==raw.m&&val.e==raw.e)found=true;
                }
                require(found,"stored right hand side disagrees with signed incidence and binary32 replay");
                errRhs.square(-a/(scale>>24),raw,{0,-149});
                ++roundedRhs;
            }
            product(du,a,a);product(dv,b,b);
        }
        emit("width",x);emit("height",y);emit("depth",z);emit("tick",hd.tick);
        emit("faces",faces);emit("fluid",active);emit("bits",bits);
        emit("rounded_rhs",roundedRhs);
        emit("uu",uu);emit("vv",vv);emit("du",du);emit("dv",dv);
        errRhs.print("err_rhs");
        ideal.print("ideal");rounding.print("round");
        afterSub.print("after_sub");afterAdd.print("after_add");
        errSub.print("err_sub");errAdd.print("err_add");errHalf.print("err_half");
    }
};

// Each root has no incoming tree edge. The label of a nonroot records
// its parent. A slot at that vertex stores the parent-to-child value.
struct Forest {
    vector<int> parent,order;
    int roots=0;
    explicit Forest(const Box& a):parent(a.n,-2){
        order.reserve(a.n);
        for(int start=0;start<a.n;++start){
            if(a.m[start][3]<0||parent[start]!=-2)continue;
            ++roots;
            size_t b=order.size();
            parent[start]=-1;
            order.push_back(start);
            while(b<order.size()){
                int i=order[b++];
                auto visit=[&](int j){if(parent[j]==-2){parent[j]=i;order.push_back(j);}};
                for(int j=0;j<3;++j){
                    int s=a.stride[j];
                    if(a.m[i][j]>0)visit(i+s);
                    if(i>=s&&a.m[i-s][j]>0)visit(i-s);
                }
            }
        }
    }
    void lift(vector<Pair>& edge)const{
        for(auto it=order.rbegin();it!=order.rend();++it){
            int i=*it,j=parent[i];
            if(j<0)require(!edge[i][0]&&!edge[i][1],"nonzero component sum");
            else for(int d=0;d<2;++d)edge[j][d]=add(edge[j][d],edge[i][d]);
        }
    }
    Pair flow(const vector<Pair>& edge,int i,int j)const{
        if(parent[j]==i)return edge[j];
        if(parent[i]==j)return {sub(I(0),edge[i][0]),sub(I(0),edge[i][1])};
        return {0,0};
    }
};

struct Witness {
    vector<Pair> q; // trial potentials for u and v, respectively
    bool dual=false;
    explicit Witness(int n):q(n){}
    void save(const string& path,const Box& a)const{
        std::ofstream f(path,std::ios::binary);
        auto header=a.hd;
        std::memcpy(header.tag,"KASPROJ1",8);
        header.version=bits;
        header.flags=dual?2:1;
        write(f,&header);
        if(dual)write(f,q.data(),q.size());
        else {
            vector<I> p(q.size());
            for(size_t i=0;i<p.size();++i)p[i]=q[i][0];
            write(f,p.data(),p.size());
        }
        f.close();
        require(bool(f),"certificate write failed");
    }
    void load(const string& path,const Box& a){
        std::ifstream f(path,std::ios::binary);
        Header h{};
        read(f,&h);
        require(!std::memcmp(h.tag,"KASPROJ1",8)&&h.w==a.hd.w&&h.h==a.hd.h&&h.d==a.hd.d&&h.tick==a.hd.tick&&
                h.version==bits&&(h.flags==1||h.flags==2),"certificate header mismatch");
        dual=h.flags==2;
        if(dual)read(f,q.data(),q.size());
        else {
            vector<I> p(q.size());
            read(f,p.data(),p.size());
            for(size_t i=0;i<p.size();++i)q[i]={p[i],0};
        }
        ended(f);
    }
    void check(const Box& a)const{
        for(auto p:q)for(auto x:p)require(-cellBound<x&&x<cellBound,"trial outside Q48 envelope");
        Forest forest(a);
        vector<Pair> tree(a.n);
        // |src|, |trial| < 2^57, so even the sum at a six-face node
        // for a single load is strictly below 18*2^57 < 2^62.
        for(int i=0;i<a.n;++i)for(int d=0;d<3;++d)if(a.m[i][d]>0){
            int j=i+a.stride[d];
            I c=fixed(a.u[i][d])+q[i][0]-q[j][0];
            I t=dual?fixed(a.v[i][d])+q[i][1]-q[j][1]:0;
            tree[j][0]+=c;tree[i][0]-=c;
            tree[j][1]+=t;tree[i][1]-=t;
        }
        forest.lift(tree);
        // Re-evaluate both incidence balances on the original faces.
        // This scan checks the witness even if the tree traversal is wrong.
        vector<array<Wide,2>> net(a.n);
        Wide cc=0,cz=0,aa=0,bb=0,ab=0;
        for(int i=0;i<a.n;++i)for(int d=0;d<3;++d)if(a.m[i][d]>0){
            int j=i+a.stride[d];
            I u=fixed(a.u[i][d]),v=fixed(a.v[i][d]);
            I c=u+(q[i][0]-q[j][0]);
            I z=(2*v-u)+((2*q[i][1]-q[i][0])-(2*q[j][1]-q[j][0]));
            Pair edge=forest.flow(tree,i,j);
            I h=edge[0];
            I k=dual?sub(add(edge[1],edge[1]),h):add(2*(v-c),h);
            product(cc,c,c);product(cz,c,z);
            product(aa,h,h);product(bb,k,k);product(ab,h,k);
            net[i][0]-=Wide(c)-h;net[j][0]+=Wide(c)-h;
            net[i][1]-=Wide(z)-k;net[j][1]+=Wide(z)-k;
        }
        for(auto b:net)require(!b[0]&&!b[1],"incorrect equilibrated face correction");
        emit("dual",dual);emit("components",forest.roots);
        emit("cc",cc);emit("cz",cz);emit("A",aa);emit("B",bb);emit("C",ab);
    }
};

// Everything below this point, up to the command-line dispatch, proposes
// dyadic potentials. Its convergence and floating-point accuracy affect the
// width, never the validity, of an accepted report.
int tasks(int n) {
#if defined(__APPLE__) && !defined(WALL_SERIAL)
    return std::clamp(n/32768,1,24);
#else
    (void)n;
    return 1;
#endif
}
template<class Job> void parallel(int count,Job job){
#if defined(__APPLE__) && !defined(WALL_SERIAL)
    if(count>1){
        dispatch_apply_f(count,DISPATCH_APPLY_AUTO,&job,[](void* p,size_t i){(*static_cast<Job*>(p))(int(i));});
        return;
    }
#endif
    for(int j=0;j<count;++j)job(j);
}
template<class T> struct Field {
    vector<T> data;
    int off;
    Field(int n,int xy):data(n+2*xy),off(xy){}
    T* ptr(){return data.data()+off;}
    const T* ptr()const{return data.data()+off;}
};
struct Face {
    float x=0,y=0,z=0,inv=0;
};
struct Scatter {
    double center,xm,xp,ym,yp,zm,zp;
};
struct Level {
    int x,y,z,s,n,nt;
    double interpolation;
    Field<Face> wall;
    Field<double> b,u,t;
    Field<Scatter> pieces;
    std::unique_ptr<Level> low;
    Level(int w,int h,int d,double step):
        x(w),y(h),z(d),s(x*y),n(s*z),nt(tasks(n)),interpolation(.25/step),
        wall(n,s),b(n,s),u(n,s),t(n,s),pieces(step==1?0:n,s){}
    template<class Job> void cells(Job job)const{
        parallel(nt,[&](int tile){
            int end=n*(tile+1)/nt;
            for(int i=n*tile/nt;i<end;++i)job(i);
        });
    }
    // Called on the coarser level. Each parent owns a row of eight-child blocks.
    template<class Job> void blocks(Job job)const{
        parallel(nt,[&](int tile){
            int end=y*z*(tile+1)/nt;
            for(int r=y*z*tile/nt;r<end;++r){
                int i=2*x*((r/y)*(4*y)+(r%y)*2),j=r*x;
                for(int a=0;a<x;++a,i+=2,++j)job(j,i);
            }
        });
    }
    void prepare(double step=1){
        auto f=wall.ptr();
        cells([&](int i){
            float a=f[i].x+f[i].y+f[i].z+f[i-1].x+f[i-x].y+f[i-s].z;
            f[i].inv=a>0.f?1.f/a:0.f;
        });
        if((x|y|z)&1 || std::min({x,y,z})<6 || n<=864)return;
        low=std::make_unique<Level>(x/2,y/2,z/2,step*2);
        auto g=low->wall.ptr();
        low->blocks([&](int j,int i){
            int a=i+1,b=i+x,c=i+s;
            g[j].x=.5f*(f[a].x+f[a+x].x+f[a+s].x+f[a+x+s].x);
            g[j].y=.5f*(f[b].y+f[b+1].y+f[b+s].y+f[b+s+1].y);
            g[j].z=.5f*(f[c].z+f[c+1].z+f[c+x].z+f[c+x+1].z);
        });
        low->prepare(step*2);
    }
    inline double lap(const double* q,int i)const{
        const Face* f=wall.ptr();
        double c=q[i];
        return (c-q[i+1])*f[i].x+(c-q[i-1])*f[i-1].x+
               (c-q[i+x])*f[i].y+(c-q[i-x])*f[i-x].y+
               (c-q[i+s])*f[i].z+(c-q[i-s])*f[i-s].z;
    }
    void relax(const double* src,double* dst,double omega){
        auto f=wall.ptr();auto load=b.ptr();
        cells([&](int i){dst[i]=src[i]+omega*f[i].inv*(load[i]-lap(src,i));});
    }
    void restrictResidual(const double* r){
        auto hand=low->pieces.ptr();auto rhs=low->b.ptr();
        auto w=low->wall.ptr();
        double a=low->interpolation;
        int p=low->x,q=low->s;
        low->blocks([&](int j,int i){
            double l0=r[i],l1=r[i+1],l2=r[i+x],l3=r[i+x+1];
            double h0=r[i+s],h1=r[i+s+1],h2=r[i+s+x],h3=r[i+s+x+1];
            auto& v=hand[j];
            v.xm=a*w[j-1].x*(l0+l2+h0+h2);v.xp=a*w[j].x*(l1+l3+h1+h3);
            v.ym=a*w[j-p].y*(l0+l1+h0+h1);v.yp=a*w[j].y*(l2+l3+h2+h3);
            v.zm=a*w[j-q].z*(l0+l1+l2+l3);v.zp=a*w[j].z*(h0+h1+h2+h3);
            v.center=l0+l1+l2+l3+h0+h1+h2+h3-v.xm-v.xp-v.ym-v.yp-v.zm-v.zp;
        });
        low->cells([&](int j){
            rhs[j]=hand[j].center+hand[j-1].xp+hand[j+1].xm+hand[j-p].yp+
              hand[j+p].ym+hand[j-q].zp+hand[j+q].zm;
        });
    }
    void prolong(double* dst)const{
        auto v=low->u.ptr();auto w=low->wall.ptr();
        double a=low->interpolation;
        int p=low->x,q=low->s;
        low->blocks([&](int j,int i){
            double c=v[j];
            double xm=a*w[j-1].x*(v[j-1]-c),xp=a*w[j].x*(v[j+1]-c);
            double ym=a*w[j-p].y*(v[j-p]-c),yp=a*w[j].y*(v[j+p]-c);
            double zm=a*w[j-q].z*(v[j-q]-c),zp=a*w[j].z*(v[j+q]-c);
            dst[i]+=c+xm+ym+zm;dst[i+1]+=c+xp+ym+zm;
            dst[i+x]+=c+xm+yp+zm;dst[i+x+1]+=c+xp+yp+zm;
            dst[i+s]+=c+xm+ym+zp;dst[i+s+1]+=c+xp+ym+zp;
            dst[i+s+x]+=c+xm+yp+zp;dst[i+s+x+1]+=c+xp+yp+zp;
        });
    }
    void cycle(){
        auto rhs=b.ptr();auto f=wall.ptr();auto v=u.ptr(),tmp=t.ptr();
        cells([&](int i){tmp[i]=.56*f[i].inv*rhs[i];});
        relax(tmp,v,1.52);
        if(!low){
            int loops=n>4096?2:28;
            for(int k=0;k<loops;++k){relax(v,tmp,.56);relax(tmp,v,1.52);}
            return;
        }
        cells([&](int i){tmp[i]=rhs[i]-lap(v,i);});
        restrictResidual(tmp);low->cycle();prolong(v);
        relax(v,tmp,1.52);relax(tmp,v,.56);
    }
    template<class Job> double reduce(Job job)const {
        array<double,24> partial{};
        parallel(nt,[&](int tile){
            int end=n*(tile+1)/nt;
            double sum=0;
            for(int i=n*tile/nt;i<end;++i)sum+=job(i);
            partial[tile]=sum;
        });
        double result=0;for(double a:partial)result+=a;
        return result;
    }
    void trial(const Box& a,Witness& proof,int which,int steps){
        Field<double> phi(n,s),dir(n,s),prod(n,s);
        double *p=phi.ptr(),*q=dir.ptr(),*ap=prod.ptr(),*r=b.ptr(),*pre=u.ptr();
        const auto& flow=which?a.v:a.u;
        cells([&](int i){p[i]=which?0.:double(a.pressure(i));});
        double initial=reduce([&](int i){
            I load=0;
            for(int j=0;j<3;++j){
                int d=a.stride[j];
                load-=half24(flow[i][j]);
                if(i>=d)load+=half24(flow[i-d][j]);
            }
            r[i]=std::ldexp(double(load),-24)-lap(p,i);
            return r[i]*r[i];
        });
        int k=0;double prev=0,res=initial;
        while(k<steps&&res>std::max(1.e-28,initial*1.e-27)){
            cycle();
            double rho=reduce([&](int i){return pre[i]*r[i];});
            if(!(rho>0&&std::isfinite(rho)))break;
            double beta=k?rho/prev:0.;
            cells([&](int i){q[i]=pre[i]+beta*q[i];});
            double d=reduce([&](int i){ap[i]=lap(q,i);return ap[i]*q[i];});
            if(!(d>0&&std::isfinite(d)))break;
            double alpha=rho/d;
            res=reduce([&](int i){
                p[i]+=alpha*q[i];r[i]-=alpha*ap[i];return r[i]*r[i];
            });
            prev=rho;++k;
        }
        for(int i=0;i<n;++i){
            double t=std::nearbyint(p[i]*double(scale));
            require(std::isfinite(t)&&t>-double(cellBound)&&t<double(cellBound),"proposed pressure outside Q48 envelope");
            proof.q[i][which]=I(t);
        }
        std::cerr<<(which?"saved":"predicted")<<" proposal iterations="<<k
                 <<" initial="<<std::sqrt(initial)<<" recursive="<<std::sqrt(res)<<"\n";
    }
};

int run(int argc,char** argv){
    require(argc>=4,"usage: ledger make SNAPSHOT WITNESS STEPS single|dual | ledger check|orders SNAPSHOT WITNESS");
    string action=argv[1];
    require((action=="make"&&argc==6)||((action=="check"||action=="orders")&&argc==4),"invalid CLI");
    Box a(argv[2]);
    Orders orders;
    a.validate(action=="orders"?&orders:nullptr);
    Witness proof(a.n);
    if(action!="make")proof.load(argv[3],a);
    else {
        require(std::fegetround()==FE_TONEAREST,"use round-to-nearest arithmetic");
        size_t consumed=0;
        int steps=std::stoi(argv[4],&consumed);
        require(consumed==std::strlen(argv[4])&&steps>=0&&steps<=512,"unsupported iteration cap");
        proof.dual=string(argv[5])=="dual";
        require(proof.dual||string(argv[5])=="single","choose single or dual");
        require(!std::filesystem::exists(argv[3]),"witness already exists");
        Level top(a.x,a.y,a.z,1.);
        auto f=top.wall.ptr();
        for(int i=0;i<a.n;++i)
            f[i]={float(a.m[i][0]>0),float(a.m[i][1]>0),float(a.m[i][2]>0),0};
        top.prepare();
        top.trial(a,proof,0,steps);
        if(proof.dual)top.trial(a,proof,1,steps);
    }
    proof.check(a);
    if(action=="orders")orders.print();
    if(action=="make")proof.save(argv[3],a);
    return 0;
}
} // namespace
int main(int argc,char** argv)try{return run(argc,argv);}
catch(const std::exception& e){std::cerr<<"ledger: "<<e.what()<<"\n";return 1;}
