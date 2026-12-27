#include "SolidImport.hpp"
#include <chrono>
#include <cstdio>
#include <sstream>

// Standalone geometry tests. All generated input lives in a unique scratch
// directory. No sample model, reference solver or network connection needed.
namespace {
using Point=std::array<float,3>;
using Triangle=std::array<Point,3>;
using File=std::filesystem::path;
using Clock=std::chrono::steady_clock;
using Field=solid::Field;
constexpr int N=solid::meshSide;
constexpr double mid=(N-1)*.5, extent=43;
void require(bool test,const char* message){
    if(!test)throw std::runtime_error(message);
}

struct Scratch {
    File path;
    int rejected=0;
    Scratch(){
        std::filesystem::create_directories("build/import-test");
        char pattern[]="build/import-test/check.XXXXXX";
        auto p=mkdtemp(pattern);
        require(p,"Cannot create test directory");
        path=p;
    }
    ~Scratch(){
        std::error_code ec;
        std::filesystem::remove_all(path,ec);
    }
    std::string write(const std::string& name,const std::string& data){
        auto f=path/name;
        std::ofstream stream(f,std::ios::binary);
        stream.write(data.data(),std::streamsize(data.size()));
        stream.close();
        require(stream.good(),"Cannot write test mesh");
        return f.string();
    }
    void reject(const std::string& file){
        try{(void)solid::importMesh(file);}
        catch(const std::runtime_error&){++rejected;return;}
        throw std::runtime_error("Unexpectedly accepted "+file);
    }
};

constexpr Point box[]={{0,-1,9},{4,-1,9},{4,1,9},{0,1,9},
                       {0,-1,10},{4,-1,10},{4,1,10},{0,1,10}};
constexpr int panels[][4]={{0,1,2,3},{7,6,5,4},{0,1,5,4},{1,2,6,5},{3,7,6,2},{3,0,4,7}};
std::vector<Triangle> triangles(){
    std::vector<Triangle> t;
    for(auto p:panels){
        t.push_back({box[p[0]],box[p[1]],box[p[2]]});
        t.push_back({box[p[3]],box[p[2]],box[p[0]]}); // reverse winding
    }
    return t;
}
std::string boxObj(double scale=1){
    std::ostringstream os;
    os.precision(17);
    os<<"\xef\xbb\xbf# vertices, weights and ignored materials\r\nmtllib missing.mtl\r\n";
    for(auto& p:box)os<<"v "<<p[0]*scale<<' '<<p[1]*scale<<' '<<p[2]*scale<<" 1\r\n";
    os<<"vn 0 0 1\nvt .5 .5\n";
    for(auto p:panels){
        os<<"f "<<p[0]-8<<"/1/1 "<<p[1]-8<<"//1 \\\r\n\t"<<p[2]+1<<"/1 +"<<p[3]+1<<" # seam\n";
    }
    os<<"f 1 2 2\nv 900 900 900\nv 901 901 901\nv 902 902 902\n"
         "f 9 10 11\nv -500 -500 -500\n"; // distant degenerate and unused vertices
    return os.str();
}
std::string asciiStl(){
    std::ostringstream os;
    os<<"  SOLID shell\n";
    for(auto& t:triangles()){
        os<<" facet normal 0 0 0\n outer loop\n";
        for(auto& p:t)os<<"  vertex "<<p[0]<<' '<<p[1]<<' '<<p[2]<<"\n";
        os<<" endloop\n endfacet\n";
    }
    return os.str()+"ENDSOLID shell\n";
}
std::string binaryStl(const std::vector<Triangle>& faces){
    static_assert(std::endian::native==std::endian::little);
    std::string data(80,' ');
    data.replace(0,5,"solid"); // binary STL can masquerade as ASCII
    uint32_t count=uint32_t(faces.size());
    data.append(reinterpret_cast<const char*>(&count),4);
    for(auto& t:faces){
        data.append(12,'\0');
        for(auto& p:t)data.append(reinterpret_cast<const char*>(p.data()),12);
        data.append(2,'\0');
    }
    return data;
}
std::string prism(){
    // Concave L. Fanning from vertex 1 would add material in the cutout.
    std::ostringstream os;
    for(float z:{-.5f,.5f})for(auto xy:{"4 0","4 1","1.5 1","1.5 4","0 4","0 0"})
        os<<"v "<<xy<<' '<<z<<"\n";
    os<<"f 1 2 3 4 5 6 1\nf 12 11 10 9 8 7\n";
    for(int i=0;i<6;++i){
        int j=(i+1)%6;
        os<<"f "<<i+1<<' '<<j+1<<' '<<j+7<<' '<<i+7<<'\n';
    }
    return os.str();
}
std::string tube(){
    std::ostringstream os;
    for(int z:{-2,2})for(int r:{2,1})
        os<<"v "<<r<<' '<<r<<' '<<z<<"\nv "<<-r<<' '<<r<<' '<<z<<
            "\nv "<<-r<<' '<<-r<<' '<<z<<"\nv "<<r<<' '<<-r<<' '<<z<<"\n";
    for(int i=1;i<=4;++i){
        int j=i%4+1;
        for(int k:{0,8})os<<"f "<<i+k<<' '<<j+k<<' '<<j+k+4<<' '<<i+k+4<<"\n";
        for(int k:{0,4})os<<"f "<<i+k<<' '<<j+k<<' '<<j+k+8<<' '<<i+k+8<<"\n";
    }
    return os.str();
}
std::vector<Triangle> sphere(int latitude){
    constexpr double pi=3.141592653589793;
    int count=latitude*2;
    auto vertex=[&](int j,int i)->Point{
        if(j==0)return {0,-1,0};
        if(j==latitude)return {0,1,0};
        double s=2*pi*(i%count)/count,t=pi*j/latitude;
        return {float(std::cos(s)*std::sin(t)),float(-std::cos(t)),float(std::sin(s)*std::sin(t))};
    };
    std::vector<Triangle> faces;
    for(int j=0;j<latitude;++j)for(int i=0;i<count;++i){
        auto a=vertex(j,i),b=vertex(j,i+1),c=vertex(j+1,i),d=vertex(j+1,i+1);
        if(j)faces.push_back({a,b,c});
        if(j+1<latitude)faces.push_back({b,d,c});
    }
    return faces;
}

double sample(const Field& f,int x,int y,int z){
    return f.samples.at(size_t(x+N*(y+N*z)))/32767.;
}
double intersect(double x,double y){
    return std::hypot(std::max(0.,x),std::max(0.,y))+std::min(0.,std::max(x,y));
}
template<class SDF>
void compare(const Field& f,const char* label,SDF sdf,double threshold=1.55e-5,bool folded=true){
    require(f.samples.size()==N*N*N,"Grid size");
    double error=0,lowestMargin=1;
    size_t inside=0;
    for(int z=0;z<N;++z)for(int y=0;y<N;++y)for(int x=0;x<N;++x){
        double d=sample(f,x,y,z);
        double expected=(folded?sdf(std::abs(x-mid),std::abs(y-mid),std::abs(z-mid)):sdf(x-mid,y-mid,z-mid))/N;
        error=std::max(error,std::abs(d-expected));
        inside+=d<0;
        if(x==0||y==0||z==0||x==N-1||y==N-1||z==N-1)lowestMargin=std::min(lowestMargin,d);
    }
    std::printf("%-10s %zu samples, %zu negative, max abs error %.8g, clear margin %.3f cells\n",
                label,f.samples.size(),inside,error,lowestMargin*N);
    require(inside>0 && inside<f.samples.size(),"Missing interior or exterior");
    require(lowestMargin*N>=2,"Object too close to grid boundary");
    require(error<=threshold,"Distance error");
}
void shapes(Scratch& tmp){
    auto isBox=solid::importMesh(tmp.write("箱.Obj",boxObj()));
    require(!isBox->shell,"Unexpected open box");
    compare(*isBox,"box",[](double x,double y,double z){
        return intersect(intersect(x-extent,y-extent*.5),z-extent*.25);
    });
    for(auto& path:{tmp.write("small.obj",boxObj(1.e-20)),tmp.write("large.obj",boxObj(1.e30)),
                    tmp.write("ascii.stl",asciiStl()),tmp.write("binary.StL",binaryStl(triangles()))}){
        auto other=solid::importMesh(path);
        require(!other->shell && other->samples==isBox->samples,"Different fields for identical shapes");
    }
    // The inverse of this rotation is its transpose. Bounds in world
    // coordinates are ±(2.26,2.08,1), so x determines the common scale.
    auto tilted=triangles();
    for(auto& triangle:tilted)for(auto& p:triangle){
        float a=p[0]-2,b=p[1],c=p[2]-9.5f;
        p={.8f*a-.48f*b+.36f*c,.6f*a+.64f*b-.48f*c,.6f*b+.8f*c};
    }
    auto oblique=solid::importMesh(tmp.write("rotated.stl",binaryStl(tilted)));
    require(!oblique->shell,"Oblique box misclassified");
    compare(*oblique,"oblique",[](double x,double y,double z){
        double s=extent/2.26;
        return intersect(intersect(std::abs(.8*x+.6*y)-2*s,std::abs(-.48*x+.64*y+.6*z)-s),
                         std::abs(.36*x-.48*y+.8*z)-.5*s);
    },1.55e-5,false);
    auto plate=solid::importMesh(tmp.write("plate.OBJ","v 0 0 0\nv 4 0 0\nv 4 2 0\nv 0 2 0\nf 1 2 3 4\n"));
    require(plate->shell,"Flat sheet misclassified");
    compare(*plate,"sheet",[](double x,double y,double z){
        return std::hypot(std::max(0.,x-extent),std::max(0.,y-extent*.5),z)-1.75;
    });
    auto pipe=solid::importMesh(tmp.write("tube.obj",tube()));
    require(!pipe->shell,"Closed tube misclassified");
    compare(*pipe,"tube",[](double x,double y,double z){
        auto outer=intersect(x-extent,y-extent);
        auto hole=intersect(x-.5*extent,y-.5*extent);
        return intersect(std::max(outer,-hole),z-extent);
    });
    auto shape=solid::importMesh(tmp.write("concave.obj",prism()));
    require(!shape->shell && sample(*shape,16,67,48)<0 && sample(*shape,66,16,48)<0 &&
            sample(*shape,48,48,48)>0 && sample(*shape,33,48,48)<0 &&
            sample(*shape,48,33,48)>0,"Concave polygon, axis order or scaling");
    auto mixed=solid::importMesh(tmp.write("mixed.obj",boxObj()+"v 0 .1 11\nv 4 .1 11\nv 2 -1 11\nf -1 -2 -3\n"));
    require(mixed->shell && sample(*mixed,48,48,37)<-.09 && sample(*mixed,48,48,58)>.05 &&
            sample(*mixed,48,47,69)<0,"Open sheet beside closed solid");
}
void invalid(Scratch& tmp){
    auto reject=[&](const char* suffix,std::string bytes){
        tmp.reject(tmp.write(std::string("bad.")+suffix,bytes));
    };
    tmp.reject((tmp.path/"missing.obj").string());
    reject("ply",boxObj());
    reject("obj","");
    reject("obj","v 1 0 0\nv 0 1 0\nv 0 0 1\n");
    reject("obj","v -nan 0 1\n"+boxObj());
    reject("obj","v 1e501 0 0\n"+boxObj());
    reject("obj","v 2 2 2\nf 0 1 1\n");
    reject("obj",boxObj()+"f 2 3 99\n");
    reject("obj",boxObj()+"f 2 -2147483648 3\n");
    reject("obj",boxObj()+"f 2/ 3 4\n");
    reject("obj",boxObj()+"f 2//q 3 4\n");
    reject("obj",boxObj()+"f +0 2 3\n");
    std::string tooMany="f";
    for(int i=0;i<2049;++i)tooMany+=" 2";
    reject("obj",boxObj()+tooMany);
    reject("obj","v 1 1 1\nv 2 2 2\nv 3 3 3\nf 1 2 3\n");
    reject("obj","v 0 0 0\nv 1 1 0\nv 1 0 0\nv 0 1 0\nf 1 2 3 4\n");
    reject("obj","v 0 0 0\nv 3 1 0\nv 0 2 0\nv 1 0 0\nf 1 2 3 4\n");
    auto bytes=binaryStl(triangles());
    reject("stl",bytes.substr(0,bytes.size()-1));
    reject("stl",bytes+"!");
    reject("stl",asciiStl().substr(0,150));
    reject("stl","solid triangle\nendsolid triangle\n");
    auto bad=triangles();
    bad[0][0][1]=std::numeric_limits<float>::infinity();
    reject("stl",binaryStl(bad));
    auto big=tmp.write("huge.obj","v 0 0 0\n");
    std::filesystem::resize_file(big,64u*1024*1024+1);
    tmp.reject(big);
    std::printf("%d rejections\n",tmp.rejected);
}
void benchmark(Scratch& tmp,int m){
    auto data=sphere(m);
    auto path=tmp.write("sphere.stl",binaryStl(data));
    auto start=Clock::now();
    auto f=solid::importMesh(path);
    double ms=std::chrono::duration<double,std::milli>(Clock::now()-start).count();
    std::printf("%zu triangles, read and convert in %.2f ms\n",data.size(),ms);
    require(!f->shell,"Sphere misclassified");
    compare(*f,"sphere",[](double x,double y,double z){return std::hypot(x,y,z)-extent;},
            1.55e-5+1.2/(m*m));
}
} // namespace

int main(){
    try{
        Scratch temp;
        shapes(temp);
        invalid(temp);
        benchmark(temp,64);
        benchmark(temp,160);
    }catch(const std::exception& e){
        std::fprintf(stderr,"Mesh test failed: %s\n",e.what());
        return 1;
    }
}
