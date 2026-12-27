#pragma once

#include "Solids.hpp"
#include <dispatch/dispatch.h>
#include <xlocale.h>
#include <atomic>
#include <bit>
#include <cerrno>
#include <charconv>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <limits>
#include <numeric>
#include <string_view>

// Convert a local file to one object-space distance field. No material,
// texture, subsidiary file, or external command is opened by these readers.
namespace solid::mesh {
using Text=std::string_view;
using Point=std::array<double,3>;
using Face=std::array<uint32_t,3>;
constexpr size_t maxBytes=64u<<20, maxFaces=500000, maxVertices=3*maxFaces;
constexpr int n=meshSide;
constexpr double margin=5;        // space for a shell and the interpolation stencil
constexpr float thickness=1.75f; // half-width of open components in grid cells

inline void check(bool ok,const char* reason){
    if(!ok)throw std::runtime_error(reason);
}
inline bool sameWord(Text text,Text word){
    if(text.size()!=word.size())return false;
    for(size_t i=0;i<word.size();++i){
        char c=text[i];
        if(c>='A'&&c<='Z')c+='a'-'A';
        if(c!=word[i])return false;
    }
    return true;
}
inline Text take(Text& line){
    auto i=line.find_first_not_of(" \t\v\f");
    if(i==Text::npos){line={};return {};}
    line.remove_prefix(i);
    auto j=line.find_first_of(" \t\v\f");
    auto item=line.substr(0,j);
    line.remove_prefix(item.size());
    return item;
}
struct Lines {
    Text data;
    explicit Lines(Text bytes):data(bytes){
        check(data.find('\0')==Text::npos,"Unexpected binary data in mesh");
        if(data.starts_with("\xef\xbb\xbf"))data.remove_prefix(3);
    }
    Text next(Text& line){
        while(!data.empty()){
            auto end=data.find_first_of("\r\n");
            line=data.substr(0,end);
            data.remove_prefix(line.size()+(end!=Text::npos));
            line=line.substr(0,line.find('#'));
            auto head=take(line);
            if(!head.empty())return head;
        }
        return {};
    }
};
// Floating-point std::from_chars is unavailable on macOS 14. Avoid changing
// the application's locale while importing concurrently.
inline double number(Text token){
    struct Decimal {
        locale_t value=newlocale(LC_NUMERIC_MASK,"C",nullptr);
        ~Decimal(){if(value)freelocale(value);}
    };
    static const Decimal decimal;
    constexpr auto reason="Invalid or out-of-range mesh coordinate";
    char buf[96];
    check(decimal.value && !token.empty() && token.size()<sizeof(buf) &&
          token.find_first_not_of("0123456789+-.eE")==Text::npos,reason);
    std::memcpy(buf,token.data(),token.size());
    buf[token.size()]=0;
    char* end=nullptr;
    errno=0;
    double v=strtod_l(buf,&end,decimal.value);
    check(end==buf+token.size() && errno!=ERANGE && std::abs(v)<=1.e100,reason);
    return v;
}
inline Point readPoint(Text& line){
    return {number(take(line)),number(take(line)),number(take(line))};
}
struct Surface {
    std::vector<Point> vertices;
    std::vector<Face> faces;
    size_t budget=16000000;

    void vertex(Point p){
        check(vertices.size()<maxVertices,"Mesh exceeds 1500000 vertices");
        vertices.push_back(p);
    }
    void triangle(uint32_t a,uint32_t b,uint32_t c){
        check(faces.size()<maxFaces,"Mesh exceeds 500000 triangles");
        faces.push_back({a,b,c});
    }
    void facet(Point a,Point b,Point c){
        uint32_t k=uint32_t(vertices.size());
        vertex(a);vertex(b);vertex(c);
        triangle(k,k+1,k+2);
    }
    // Ear clipping of simple OBJ polygons on their dominant plane. A fan
    // from the first vertex can seal a notch in a concave face.
    void polygon(std::vector<uint32_t>& p){
        check(p.size()>=3,"Incomplete OBJ face");
        p.erase(std::unique(p.begin(),p.end(),[&](uint32_t a,uint32_t b){
            return vertices[a]==vertices[b];
        }),p.end());
        if(p.size()>=2 && vertices[p.front()]==vertices[p.back()])p.pop_back();
        if(p.size()<3)return;
        if(p.size()>3){
            auto orient=[&](int axis,uint32_t a,uint32_t b,uint32_t c){
                int j=(axis+1)%3,k=(axis+2)%3;
                auto &A=vertices[a], &B=vertices[b], &C=vertices[c];
                return (B[j]-A[j])*(C[k]-A[k])-(B[k]-A[k])*(C[j]-A[j]);
            };
            double area=0;
            int axis=0;
            for(int i=0;i<3;++i){
                double sum=0;
                for(size_t j=2;j<p.size();++j)sum+=orient(i,p[0],p[j-1],p[j]);
                if(std::abs(sum)>std::abs(area)){area=sum;axis=i;}
            }
            check(area!=0,"Degenerate or crossing OBJ polygon");
            auto side=[&](uint32_t a,uint32_t b,uint32_t c){
                double det=orient(axis,a,b,c);
                return area>0?det:-det;
            };
            // A self-crossing loop can have nonzero signed area and valid
            // local ears, yet no well-defined face. Reject before clipping.
            constexpr auto complex="OBJ polygons too complex. Triangulate before importing";
            size_t pairs=p.size()*(p.size()-3)/2;
            check(budget>=pairs,complex);
            budget-=pairs;
            auto separated=[&](uint32_t a,uint32_t b,uint32_t c,uint32_t d){
                double u=side(a,b,c),v=side(a,b,d);
                return (u>0 && v>0)||(u<0 && v<0);
            };
            for(size_t i=0;i<p.size();++i)for(size_t j=i+2;j<p.size();++j){
                if(!i && j+1==p.size())continue;
                auto a=p[i],b=p[i+1],c=p[j],d=p[(j+1)%p.size()];
                auto apart=[&](int k){
                    auto x=std::minmax(vertices[a][k],vertices[b][k]);
                    auto y=std::minmax(vertices[c][k],vertices[d][k]);
                    return x.second<y.first || y.second<x.first;
                };
                check(apart((axis+1)%3) || apart((axis+2)%3) ||
                      separated(a,b,c,d) || separated(c,d,a,b),"Crossing OBJ polygon");
            }
            while(p.size()>3){
                bool cut=false;
                for(size_t j=0;j<p.size();++j){
                    auto a=p[(j+p.size()-1)%p.size()], b=p[j], c=p[(j+1)%p.size()];
                    if(side(a,b,c)<=0)continue;
                    check(budget>=p.size(),complex);
                    budget-=p.size();
                    bool occupied=false;
                    for(auto k:p)if(k!=a && k!=b && k!=c &&
                        side(a,b,k)>=0 && side(b,c,k)>=0 && side(c,a,k)>=0){
                        occupied=true;break;
                    }
                    if(occupied)continue;
                    triangle(a,b,c);
                    p.erase(p.begin()+j);
                    cut=true;break;
                }
                check(cut,"Cannot triangulate OBJ polygon");
            }
        }
        triangle(p[0],p[1],p[2]);
    }
};

inline int objIndex(Text s){
    int value=0;
    bool plus=s.starts_with('+');
    if(plus)s.remove_prefix(1);
    auto end=s.data()+s.size();
    auto r=std::from_chars(s.data(),end,value);
    check(r.ec==std::errc{} && r.ptr==end && value!=0 && (!plus || value>0),"Invalid OBJ index");
    return value;
}
inline uint32_t objVertex(Text t,size_t count){
    auto slash=t.find('/');
    int k=objIndex(t.substr(0,slash));
    if(slash!=Text::npos){
        t.remove_prefix(slash+1);
        auto split=t.find('/');
        if(split!=0)objIndex(t.substr(0,split));
        if(split!=Text::npos)objIndex(t.substr(split+1));
    }
    int64_t i=k>0?k-1:int64_t(count)+k;
    check(i>=0 && size_t(i)<count,"OBJ face references a missing vertex");
    return uint32_t(i);
}
inline Surface obj(std::string& bytes){
    // Join backslash-continued face lines before splitting into records.
    for(size_t i=1;i<bytes.size();++i)
        if(bytes[i-1]=='\\' && (bytes[i]=='\r'||bytes[i]=='\n')){
            bool cr=bytes[i]=='\r';
            bytes[i-1]=bytes[i]=' ';
            if(cr && i+1<bytes.size() && bytes[i+1]=='\n')bytes[++i]=' ';
        }
    Surface s;
    Lines lines(bytes);
    std::vector<uint32_t> face;
    Text line,head;
    while(!(head=lines.next(line)).empty()){
        if(head=="v"){
            s.vertex(readPoint(line));
            // Some exporters append weights or RGB(A) to each position.
            for(Text t;!(t=take(line)).empty();)number(t);
        }else if(head=="f"){
            face.clear();
            for(Text t;!(t=take(line)).empty();){
                check(face.size()<2048,"OBJ face exceeds 2048 vertices");
                face.push_back(objVertex(t,s.vertices.size()));
            }
            s.polygon(face);
        }
    }
    return s;
}
inline Surface asciiStl(Text bytes){
    Surface s;
    Lines lines(bytes);
    Text line,head;
    const char* bad="Invalid or incomplete ASCII STL";
    bool inside=false;
    while(!(head=lines.next(line)).empty()){
        if(sameWord(head,"solid")){
            check(!inside,bad);inside=true;
        }else if(sameWord(head,"endsolid")){
            check(inside,bad);inside=false;
        }else{
            check(inside && sameWord(head,"facet") && sameWord(take(line),"normal"),bad);
            readPoint(line);
            check(sameWord(lines.next(line),"outer") && sameWord(take(line),"loop"),bad);
            Point p[3];
            for(auto& v:p){
                check(sameWord(lines.next(line),"vertex"),bad);
                v=readPoint(line);
            }
            check(sameWord(lines.next(line),"endloop") && sameWord(lines.next(line),"endfacet"),bad);
            s.facet(p[0],p[1],p[2]);
        }
    }
    check(!inside,bad);
    return s;
}
inline uint32_t le32(const char* raw){
    const auto* b=reinterpret_cast<const unsigned char*>(raw);
    return uint32_t(b[0])|(uint32_t(b[1])<<8)|(uint32_t(b[2])<<16)|(uint32_t(b[3])<<24);
}
inline Surface stl(Text bytes){
    // Binary headers can start with "solid". Trust the length, not the name.
    uint32_t count=bytes.size()>=84?le32(bytes.data()+80):0;
    if(bytes.size()<84 || bytes.size()!=84+50ull*count)return asciiStl(bytes);
    check(count<=maxFaces,"Mesh exceeds 500000 triangles");
    Surface s;
    s.faces.reserve(count);s.vertices.reserve(3*count);
    for(uint32_t i=0;i<count;++i){
        const char* ptr=bytes.data()+84+i*50;
        Point p[4];
        for(auto& v:p)for(auto& d:v){
            d=std::bit_cast<float>(le32(ptr));ptr+=4;
            check(std::isfinite(d),"Nonfinite binary STL value");
        }
        s.facet(p[1],p[2],p[3]);
    }
    return s;
}
inline Surface load(const std::string& path){
    check(path.find('\0')==std::string::npos,"Invalid mesh path");
    std::filesystem::path file(path);
    auto ext=file.extension().string();
    bool isObj=sameWord(ext,".obj");
    check(isObj||sameWord(ext,".stl"),"Choose a local OBJ or STL file");
    std::error_code ec;
    check(std::filesystem::is_regular_file(file,ec),"Cannot open mesh file");
    std::ifstream stream(file,std::ios::binary|std::ios::ate);
    auto size=stream.tellg();
    check(size>0,"Empty or unreadable mesh file");
    check(size<=std::streamoff(maxBytes),"Mesh file exceeds 64 MiB");
    std::string bytes(size_t(size),'\0');
    check(bool(stream.seekg(0).read(bytes.data(),size)) && stream.peek()==EOF,"Cannot read mesh file");
    return isObj?obj(bytes):stl(bytes);
}

// Snap much more finely than one R16Snorm unit. The same positions govern
// edge incidence, ray crossings, and the closest-triangle calculation.
constexpr int unit=65536;
static_assert(n*unit<(1<<23)); // each coordinate is exact in binary32
using Fixed=std::array<int32_t,3>;
inline int64_t orient(const Fixed& a,const Fixed& b,const Fixed& c,int axis){
    int j=(axis+1)%3,k=(axis+2)%3;
    return int64_t(b[j]-a[j])*(c[k]-a[k])-int64_t(b[k]-a[k])*(c[j]-a[j]);
}
inline std::vector<Fixed> normalize(Surface& s){
    // Ignore stray zero-area facets before fitting the model. A distant
    // discarded point must not shrink an otherwise well-resolved object.
    std::erase_if(s.faces,[&](const Face& f){
        const auto &a=s.vertices[f[0]], &b=s.vertices[f[1]], &c=s.vertices[f[2]];
        for(int j=0;j<3;++j){
            int k=(j+1)%3;
            if((b[j]-a[j])*(c[k]-a[k])!=(b[k]-a[k])*(c[j]-a[j]))return false;
        }
        return true;
    });
    check(!s.faces.empty(),"No triangle faces in mesh");
    Point lo=s.vertices[s.faces[0][0]],hi=lo;
    auto count=s.vertices.size();
    std::vector<uint32_t> indices, key(count);
    indices.reserve(count);
    for(auto& f:s.faces)for(auto k:f)if(!key[k]){
        key[k]=1;
        indices.push_back(k);
        for(int j=0;j<3;++j){
            lo[j]=std::min(lo[j],s.vertices[k][j]);
            hi[j]=std::max(hi[j],s.vertices[k][j]);
        }
    }
    const double span=std::max({hi[0]-lo[0],hi[1]-lo[1],hi[2]-lo[2]});
    check(span>=1.e-100,"Mesh has no measurable extent");
    std::vector<Fixed> points(count);
    for(auto k:indices)for(int j=0;j<3;++j){
        double v=(s.vertices[k][j]-lo[j]-.5*(hi[j]-lo[j]))/span;
        points[k][j]=int32_t(std::lround((v*(n-2*margin)+.5*(n-1))*unit));
    }
    std::vector<Point>().swap(s.vertices);

    // STL repeats every vertex. OBJ may split vertices at a UV seam.
    std::sort(indices.begin(),indices.end(),[&](uint32_t i,uint32_t j){return points[i]<points[j];});
    auto first=indices.front();
    for(auto i:indices){
        if(points[first]!=points[i])first=i;
        key[i]=first;
    }
    for(auto& f:s.faces){
        for(auto& i:f)i=key[i];
        std::sort(f.begin(),f.end());
    }
    auto& faces=s.faces;
    std::erase_if(faces,[&](const Face& f){
        for(int j=0;j<3;++j)if(orient(points[f[0]],points[f[1]],points[f[2]],j))return false;
        return true;
    });
    check(!faces.empty(),"No nondegenerate mesh faces at this resolution");
    std::sort(faces.begin(),faces.end());
    faces.erase(std::unique(faces.begin(),faces.end()),faces.end());
    return points;
}

inline std::vector<uint8_t> openFaces(const std::vector<Face>& faces){
    // A boundary or nonmanifold edge makes its connected component a
    // shell. A separate closed component should still be filled.
    struct Edge { uint32_t a,b,face; };
    std::vector<Edge> edges;
    edges.reserve(faces.size()*3);
    for(uint32_t i=0;i<faces.size();++i){
        auto [a,b,c]=faces[i]; // already sorted
        edges.push_back({a,b,i});edges.push_back({a,c,i});edges.push_back({b,c,i});
    }
    std::sort(edges.begin(),edges.end(),[](const Edge& a,const Edge& b){
        return a.a==b.a?a.b<b.b:a.a<b.a;
    });
    std::vector<uint32_t> parent(faces.size());
    std::iota(parent.begin(),parent.end(),0u);
    auto root=[&](uint32_t i){
        while(parent[i]!=i){
            parent[i]=parent[parent[i]];
            i=parent[i];
        }
        return i;
    };
    std::vector<uint8_t> open(faces.size());
    for(size_t i=0,end;i<edges.size();i=end){
        auto [a,b,k]=edges[i];
        auto r=root(k);
        for(end=i+1;end<edges.size()&&edges[end].a==a&&edges[end].b==b;++end){
            auto z=root(edges[end].face);
            parent[z]=r;
            open[r]|=open[z];
        }
        if(end-i!=2)open[r]=1;
    }
    for(uint32_t i=0;i<open.size();++i)open[i]=open[root(i)];
    return open;
}

constexpr size_t at(int x,int y,int z){return size_t(x+n*(y+n*z));}

// Cast +x rays from outside. A half-open edge rule is equivalent to a
// common (epsilon,epsilon^2) shift in yz, so shared diagonals and vertices
// are counted consistently. This even/odd rule is independent of winding.
struct Interior {
    std::vector<uint8_t> values=std::vector<uint8_t>(meshVoxels);
    uint64_t scanBudget=64000000;

    static bool exclusive(const Fixed& a,const Fixed& b){
        return a[2]!=b[2]?a[2]<b[2]:a[1]>b[1];
    }
    void crossings(Fixed a,Fixed b,Fixed c){
        int64_t area=orient(a,b,c,0);
        if(!area)return;
        if(area<0){std::swap(b,c);area=-area;}
        int y0=(std::min({a[1],b[1],c[1]})+unit-1)/unit, y1=std::max({a[1],b[1],c[1]})/unit;
        int z0=(std::min({a[2],b[2],c[2]})+unit-1)/unit, z1=std::max({a[2],b[2],c[2]})/unit;
        uint64_t tests=uint64_t(y1-y0+1)*(z1-z0+1);
        check(tests<=scanBudget,"Too many overlapping mesh faces");
        scanBudget-=tests;
        int64_t ha=exclusive(b,c),hb=exclusive(c,a),hc=exclusive(a,b);
        for(int z=z0;z<=z1;++z)for(int y=y0;y<=y1;++y){
            Fixed p={0,y*unit,z*unit};
            int64_t u=orient(b,c,p,0),v=orient(c,a,p,0),w=area-u-v;
            if(u<ha || v<hb || w<hc)continue;
            using Wide=__int128;
            Wide num=Wide(u)*a[0]+Wide(v)*b[0]+Wide(w)*c[0], den=Wide(area)*unit;
            auto x=int((num+den-1)/den);
            values[at(x,y,z)]^=1;
        }
    }
    void fill(){
        for(int z=0;z<n;++z)for(int y=0;y<n;++y){
            uint8_t parity=0;
            for(int x=0;x<n;++x){
                auto& v=values[at(x,y,z)];
                parity^=v;v=parity;
            }
            check(!parity,"Inconsistent mesh crossings");
        }
    }
};

inline V point(const Fixed& a){return V{float(a[0]),float(a[1]),float(a[2])}/float(unit);}

struct Triangle {
    V a,b,c,normal,invLength2;
    Triangle(const Fixed& p,const Fixed& q,const Fixed& r):a(point(p)),b(point(q)),c(point(r)){
        // Computing the cross product before rounding avoids dividing by a
        // zero normal even for a long and very thin noncollinear triangle.
        normal=simd_normalize(V{float(orient(p,q,r,0)),float(orient(p,q,r,1)),float(orient(p,q,r,2))});
        invLength2=1.f/V{simd_length_squared(b-a),simd_length_squared(c-b),simd_length_squared(a-c)};
    }
    static float edge2(V v,V e,float inv){
        return simd_length_squared(v-e*std::clamp(simd_dot(v,e)*inv,0.f,1.f));
    }
    float distance2(V p)const{
        V u=p-a,v=p-b,w=p-c;
        V ab=b-a,bc=c-b,ca=a-c;
        if(simd_dot(simd_cross(ab,u),normal)>=0 && simd_dot(simd_cross(bc,v),normal)>=0 &&
           simd_dot(simd_cross(ca,w),normal)>=0){
            float t=simd_dot(u,normal);
            return t*t;
        }
        return std::min({edge2(u,ab,invLength2.x),edge2(v,bc,invLength2.y),edge2(w,ca,invLength2.z)});
    }
};

struct Tree {
    struct Node {
        simd_float3x3 axes;
        V lo,hi;
        uint32_t a,b;
        bool leaf;
        float lowerBound2(V p)const{
            V t=simd_mul(p,axes);
            return simd_length_squared(simd_max(simd_max(lo-t,t-hi),V{}));
        }
    };
    std::vector<Triangle> triangles;
    std::vector<Node> nodes;
    uint32_t build(uint32_t begin,uint32_t end){
        V root=triangles[begin].normal,normal={};
        for(auto i=begin;i<end;++i){
            const auto& t=triangles[i];
            normal+=simd_dot(t.normal,root)>=0?t.normal:-t.normal;
        }
        // Tangent-aligned bounding boxes keep far-field queries practical
        // on dense curved meshes. Axis choice only affects pruning.
        normal=simd_length_squared(normal)>.25f?simd_normalize(normal):root;
        V tangent=simd_normalize(simd_cross(normal,std::abs(normal.z)<.8f?V{0,0,1}:V{1,0,0}));
        simd_float3x3 axes={tangent,simd_cross(normal,tangent),normal};
        V low=simd_mul(triangles[begin].a,axes),high=low;
        for(auto i=begin;i<end;++i){
            const auto& t=triangles[i];
            V u=simd_mul(t.a,axes),v=simd_mul(t.b,axes),w=simd_mul(t.c,axes);
            low=simd_min(low,simd_min(u,simd_min(v,w)));
            high=simd_max(high,simd_max(u,simd_max(v,w)));
        }
        uint32_t k=uint32_t(nodes.size());
        // Expand the node by a small fraction of a cell for float roundoff.
        nodes.push_back({axes,low-.0002f,high+.0002f,begin,end,true});
        if(end-begin>4){
            V span=high-low;
            int axis=span.y>span.x?1:0;
            if(span.z>span[axis])axis=2;
            uint32_t mid=begin+(end-begin)/2;
            V direction=axes.columns[axis];
            std::nth_element(triangles.begin()+begin,triangles.begin()+mid,triangles.begin()+end,
              [direction](const Triangle& a,const Triangle& b){
                return simd_dot(a.a+a.b+a.c,direction)<simd_dot(b.a+b.b+b.c,direction);
              });
            uint32_t left=build(begin,mid);
            uint32_t right=build(mid,end);
            nodes[k].a=left;nodes[k].b=right;nodes[k].leaf=false;
        }
        return k;
    }
    void prepare(){
        nodes.reserve(triangles.size());
        if(!triangles.empty())build(0,uint32_t(triangles.size()));
    }
    float nearest(V p,uint32_t index,float best,uint64_t& visits)const{
        const auto& node=nodes[index];
        ++visits;
        if(node.leaf){
            for(auto i=node.a;i<node.b;++i)best=std::min(best,triangles[i].distance2(p));
        }else{
            uint32_t i=node.a,j=node.b;
            float l=nodes[i].lowerBound2(p),r=nodes[j].lowerBound2(p);
            if(r<l){std::swap(i,j);std::swap(l,r);}
            if(l<best)best=nearest(p,i,best,visits);
            if(r<best)best=nearest(p,j,best,visits);
        }
        return best;
    }
    float distance(V v,uint64_t& visits)const{
        if(nodes.empty())return std::numeric_limits<float>::infinity();
        return std::sqrt(nearest(v,0,std::numeric_limits<float>::infinity(),visits));
    }
};

struct Raster {
    Interior inside;
    Tree solid,sheet;
    std::atomic<uint64_t> visits{0};
    static constexpr uint64_t visitLimit=750000000;
    std::vector<int16_t> samples=std::vector<int16_t>(meshVoxels);

    void prepare(Surface&& s){
        auto points=normalize(s);
        auto open=openFaces(s.faces);
        size_t sheets=std::count(open.begin(),open.end(),1);
        solid.triangles.reserve(s.faces.size()-sheets);
        sheet.triangles.reserve(sheets);
        for(size_t i=0;i<s.faces.size();++i){
            const auto [a,b,c]=s.faces[i];
            if(open[i]){
                sheet.triangles.emplace_back(points[a],points[b],points[c]);
            }else{
                inside.crossings(points[a],points[b],points[c]);
                solid.triangles.emplace_back(points[a],points[b],points[c]);
            }
        }
        inside.fill();solid.prepare();sheet.prepare();
    }
    void sampleRow(size_t index){
        if(visits.load(std::memory_order_relaxed)>visitLimit)return;
        uint64_t count=0;
        for(int x=0;x<n;++x){
            V p={float(x),float(index%n),float(index/n)};
            auto i=index*n+x;
            float a=solid.distance(p,count),b=sheet.distance(p,count)-thickness;
            float distance=std::min(inside.values[i]?-a:a,b);
            samples[i]=int16_t(std::lround(std::clamp(distance/n,-1.f,1.f)*32767.f));
        }
        visits.fetch_add(count,std::memory_order_relaxed);
    }
    std::shared_ptr<const Field> finish(){
        dispatch_apply_f(n*n,dispatch_get_global_queue(QOS_CLASS_USER_INITIATED,0),this,
            [](void* self,size_t row){static_cast<Raster*>(self)->sampleRow(row);});
        check(visits<=visitLimit,"Mesh too complex. Simplify before importing");
        check(*std::min_element(samples.begin(),samples.end())<0,"No resolved solid volume");
        auto field=std::make_shared<Field>();
        field->samples=std::move(samples);
        field->shell=!sheet.nodes.empty();
        return field;
    }
};

} // namespace solid::mesh

namespace solid {
inline std::shared_ptr<const Field> importMesh(const std::string& path){
    mesh::Raster raster;
    raster.prepare(mesh::load(path));
    return raster.finish();
}
} // namespace solid
