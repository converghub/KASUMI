// Display-only companion of solvers/water.mm. It advances the same tank with
// the same inputs and stores the liquid fraction, as bytes, and the velocity
// on a grid twice as coarse, so the viewer can move the surface along the
// flow between two stored times. No measurement is taken here. The caller
// compares the last volume with the saved field before using it. Each stored
// time goes to the standard output: the bytes, then the velocity as floats.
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
    unsigned every=args.whole(1,1600);
    unsigned substeps=args.substeps();
    if(args.i!=args.count)throw std::invalid_argument("Invalid film controls");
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
    unsigned mx=dim.x/2,my=dim.y/2,mz=dim.z/2;
    std::size_t up=dim.x,back=std::size_t(dim.x)*dim.y;
    std::vector<unsigned char> bytes(back*dim.z);
    std::vector<float> mean(4*mx*my*mz),drift(3*mx*my*mz);
    auto send=[](const auto& data){
        std::size_t size=data.size()*sizeof(data[0]);
        if(fwrite(data.data(),1,size,stdout)!=size)throw std::runtime_error("The reader stopped");
    };
    auto store=[&]{
        auto v=static_cast<const float4*>(tank.flow().contents);
        // Mean velocity of 2 x 2 x 2 cells in m/s. The solver keeps u on the
        // positive faces. Cells with liquid count more than those with air,
        // so the surface moves with the water below it.
        std::fill(mean.begin(),mean.end(),0.f);
        for(unsigned z=0;z<dim.z;++z)for(unsigned y=0;y<dim.y;++y)for(unsigned x=0;x<dim.x;++x){
            std::size_t i=x+up*y+back*z;
            bytes[i]=static_cast<unsigned char>(std::clamp(v[i].w*255.f+.5f,0.f,255.f));
            float w=v[i].w+.02f,*m=&mean[4*(x/2+mx*(y/2+my*(z/2)))];
            m[0]+=w*.5f*(v[i].x+(x?v[i-1].x:0.f));
            m[1]+=w*.5f*(v[i].y+(y?v[i-up].y:0.f));
            m[2]+=w*.5f*(v[i].z+(z?v[i-back].z:0.f));
            m[3]+=w;
        }
        for(std::size_t i=0;i<drift.size();++i)drift[i]=mean[4*(i/3)+i%3]/mean[4*(i/3)+3];
        send(bytes);
        send(drift);
    };
    store();
    OutputAdvance advance(s.box.w,substeps);
    for(unsigned i=1;i<=steps;++i)@autoreleasepool{
        advance(tank,queue);
        if(i%every==0||i==steps)store();
    }
    fflush(stdout);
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
