// Display-only companion of solvers/water.mm. It advances the same tank with
// the same inputs and stores nothing but the liquid fraction, as bytes, so
// the viewer can play a smooth surface. No measurement is taken here. The
// caller compares the last volume with the saved field before using it.
#define main kasumi_water_main
#include "../solvers/water.mm"
#undef main

namespace {
int film(Arguments args){
    auto mode=args.next();
    if(mode!="still"&&mode!="gate"&&mode!="column"&&mode!="wave"&&mode!="cylinder")
        throw std::invalid_argument("Unknown release");
    Settings s;
    s.side=args.whole(32,192);
    double length=args.real(.1,100),rho=args.real(200,3000),gas=args.real(.01,rho*.95);
    double nu=args.real(0,.01),depth=args.real(0,length/4),rise=args.real(0,length/4-depth);
    double width=args.real(0,length),x0=args.real(0,length),z0=args.real(0,length);
    args.real(0,length);args.real(0,length/4);args.real(0,length);
    unsigned number=args.whole(0,8);
    double bx=args.real(0,length),by=args.real(0,length/4),bz=args.real(0,length);
    double gap=args.real(0,length),a=args.real(.0001,10),b=args.real(.0001,10),sg=args.real(.05,10);
    double duration=args.real(.0001,100);
    unsigned steps=args.whole(2,1600);
    s.cycles=args.whole(2,32);
    unsigned every=args.whole(1,1600),stride=args.whole(1,8);
    if(args.i!=args.count||(s.side/4)%stride)throw std::invalid_argument("Invalid film controls");
    s.layers=number ? uint4{number,1,1,0} : uint4{0,0,0,0};
    float L=float(length);
    s.box={L,.25f*L,L,float(duration/steps)};
    s.air=float(gas/rho);
    s.viscosity=float(nu);
    s.width=mode=="column"?float(width):0.f;
    s.water={float(depth),mode=="column"?float(rise):0.f,float(x0),float(z0)};
    s.material={float(a),float(b),float(sg*1000),0};
    s.law.x=float(std::max({.01,2.01*std::max(a,b),length/16}));
    s.contactsPerStep=4;
    s.initialCycles=std::max(16,s.cycles);
    s.check();
    checkPointBound(s.side);

    auto device=MTLCreateSystemDefaultDevice();
    if(!device)throw std::runtime_error("No Metal device");
    auto queue=[device newCommandQueue];
    auto path=[NSProcessInfo.processInfo.arguments.firstObject.stringByDeletingLastPathComponent
        stringByAppendingPathComponent:@"transport.metallib"];
    NSError* error=nil;
    auto lib=[device newLibraryWithURL:[NSURL fileURLWithPath:path] error:&error];
    if(!lib||!queue)throw std::runtime_error("Missing transport.metallib");
    Tank tank(device,lib,s);
    if(mode=="gate"||mode=="wave"||mode=="cylinder")initialShape(tank,mode,depth,rise,width);
    auto grain=static_cast<Grain*>(tank.bodies().contents);
    for(unsigned i=0;i<number;++i)grain[i].x={float(bx),float(by),float(bz+i*gap),float(a)};

    auto dim=tank.params().dim;
    unsigned nx=dim.x/stride,ny=dim.y/stride,nz=dim.z/stride;
    std::ofstream out("motion.u8",std::ios::binary);
    out.exceptions(std::ios::failbit|std::ios::badbit);
    std::vector<float> sum(nx*ny*nz);
    std::vector<unsigned char> bytes(sum.size());
    auto store=[&]{
        auto v=static_cast<const float4*>(tank.flow().contents);
        std::fill(sum.begin(),sum.end(),0.f);
        for(unsigned z=0;z<dim.z;++z)for(unsigned y=0;y<dim.y;++y)for(unsigned x=0;x<dim.x;++x)
            sum[x/stride+nx*(y/stride+ny*(z/stride))]+=v[x+dim.x*(y+dim.y*z)].w;
        float scale=255.f/(stride*stride*stride);
        for(std::size_t i=0;i<sum.size();++i)
            bytes[i]=static_cast<unsigned char>(std::clamp(sum[i]*scale+.5f,0.f,255.f));
        out.write(reinterpret_cast<const char*>(bytes.data()),std::streamsize(bytes.size()));
    };
    store();
    Advance advance(s.box.w,.80);
    for(unsigned i=1;i<=steps;++i)@autoreleasepool{
        advance(tank,queue);
        if(i%every==0||i==steps)store();
    }
    out.close();
    return 0;
}
}

int main(int argc,char** argv){
    @autoreleasepool{
        try{
            return film(Arguments{argc,argv});
        }catch(const std::exception& e){
            fprintf(stderr,"%s\n",e.what());
            return 2;
        }
    }
}
