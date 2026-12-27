#include <metal_stdlib>
using namespace metal;

struct Uniform { float4 frame, camera, config, extent, objects; };
using Volume=texture3d<half,access::sample>;
using Surface=texture2d<half,access::sample>;
using Out=texture2d<half,access::write>;
constexpr sampler tri(coord::normalized,address::clamp_to_edge,filter::linear);
constexpr sampler tile(coord::normalized,address::repeat,filter::linear);
constant float3 scale3=float3(2.f/3.f,1,4.f/3.f);
constant float3 origin=float3(.75,0,.375);
constant float3 warm=float3(1,.282,.053);
constant float3 arctic=float3(.36,.77,1.06);

constant float pi=3.14159265359f;

inline float square(float x) {return x*x;}
inline float sat(float x){return saturate(x);}
inline float ramp(float a,float b,float x){return smoothstep(a,b,x);}
inline float fine(float x,float a,float w){return 1-ramp(w*.5f,w*1.5f,abs(x-a));}
inline float gauss(float x){return exp2(-x*x);}
inline float lens(float x,float a,float w){return gauss((x-a)/w);}
inline float max3(float3 x){return max(x.x,max(x.y,x.z));}
inline float hash21(float2 p) {
    float3 q=fract(p.xyx*float3(.1031,.1030,.0973));
    q+=dot(q,q.yzx+33.33f);
    return fract((q.x+q.y)*q.z);
}
inline float hash13(float3 p) {
    p=fract(p*float3(.1031,.1030,.0973));
    p+=dot(p,p.yzx+31.32f);
    return fract((p.y+p.z)*p.x);
}
kernel void makeNoise(texture3d<half,access::write> field [[texture(0)]],uint3 p [[thread_position_in_grid]]){
    float3 k=float3(p);
    field.write(half4(hash13(k),hash13(k+29),hash13(k+175),hash13(k+412)),p);
}


// The local medium stores extinction, an advected dye coordinate, and the two components
// of the thermal slope. All ray types see the very same reconstructed field.
using FieldOut=texture3d<half,access::write>;
constexpr sampler black(coord::normalized,address::clamp_to_zero,filter::linear);
constant float3 ice=float3(.235f,.716f,1.30f);
constant float3 copperLight=float3(1,.249,.045);
constant float3 key=float3(-.58835f,.44827f,-.67239f);
constant float3 rimDir=float3(.78040f,.18558f,-.59701f);
inline float3 gridPos(Volume f,uint3 id){
    return (float3(id)+.5f)/float3(f.get_width(),f.get_height(),f.get_depth());
}
kernel void buildMedium(FieldOut dst [[texture(0)]],Volume f [[texture(1)]],
        Volume noise [[texture(2)]],constant Uniform& u [[buffer(0)]],uint3 id [[thread_position_in_grid]]){
    float4 b=float4(f.read(id));
    if(b.r<.0002f&&b.g<.0003f){dst.write(half4(0),id);return;}
    float3 p=gridPos(f,id);
    float3 x=p/scale3-origin;
    float3 cell=1.f/float3(f.get_width(),f.get_height(),f.get_depth());
    float3 h=max(.013f*scale3,1.45f*cell);
    float4 left=float4(f.sample(tri,p-float3(h.x,0,0)));
    float4 right=float4(f.sample(tri,p+float3(h.x,0,0)));
    float4 under=float4(f.sample(tri,p-float3(0,h.y,0)));
    float4 over=float4(f.sample(tri,p+float3(0,h.y,0)));
    float neighbourhood=(left.x+right.x+under.x+over.x
       +float(f.sample(tri,p-float3(0,0,h.z)).r)+float(f.sample(tri,p+float3(0,0,h.z)).r))/6.f;
    // Advected dye and temperature stratify the sub-grid density. Displacement
    // fades with density. No noise can inject smoke into unoccupied cells.
    float marker=b.z/(.035f+b.x);
    float3 s=x+float3(.015f,-.093f,.018f)*u.frame.x+.079f*float3(marker,-b.g,b.z);
    float4 c=float4(noise.sample(tile,.248f*s))-.5f;
    float4 r=float4(noise.sample(tile,.639f*s+.017f*c.xyz))-.5f;
    float4 v=float4(noise.sample(tile,1.34f*s+.016f*r.yzx))-.5f;
    float3 warp=(c.xyz+.48f*r.zxy+.29f*v.yzx)*sat(.35f+x.y+b.w);
    float4 a=float4(f.sample(tri,p+scale3*warp*(.0058f+1.1f/float(f.get_height()))));
    float d=mix(b.x,a.x,.64f);
    float filaments=.5f+.5f*sin(27.f*(a.z/(.041f+a.x))+a.y*4.3f+c.x+1.24f*r.y);
    float detail=clamp(1.f+(.89f*c.w+.75f*r.w+.38f*v.w)*(.58f+b.w),.41f,1.7f);
    float cutoff=ramp(.00027f,.004f,b.x);
    float highpass=max(d*.32f,d+1.60f*(d-neighbourhood));
    float sigma=26.f*cutoff*detail*max(0.f,highpass-.00065f)*(.28f+.81f*ramp(.006f,.106f,d))*
        (.63f+.87f*filaments*filaments);
    float2 slope=float2(right.y-left.y,over.y-under.y)*ramp(.0003f,.007f,b.g);
    float layers=(marker*1.31f+.42f*b.g+.16f*b.x+.048f*c.z+.023f*r.x+.019f*v.y)*ramp(.0004f,.009f,b.r);
    dst.write(half4(sigma,layers,slope.x,slope.y),id);
}

// Occupancy is measured *after* the density warp. Growing the brick mask by
// one full brick conservatively bounds the trilinear support of the next 3 cells.
kernel void markBricks(FieldOut dst [[texture(0)]],Volume medium [[texture(1)]],
                       uint3 id [[thread_position_in_grid]]){
    uint3 o=id*4;
    half hi=0;
    for(uint z=0;z<4;z++)for(uint y=0;y<4;y++)for(uint x=0;x<4;x++){
        half4 v=medium.read(o+uint3(x,y,z)); hi=max(hi,max(v.x,max(abs(v.z),abs(v.w))));
    }
    dst.write(half4(hi>0?1.h:0.h),id);
}
kernel void growBricks(FieldOut dst [[texture(0)]],Volume mask [[texture(1)]],uint3 id [[thread_position_in_grid]]){
    int3 size=int3(mask.get_width(),mask.get_height(),mask.get_depth());
    half on=0;
    for(int z=-1;z<=1;z++)for(int y=-1;y<=1;y++)for(int x=-1;x<=1;x++){
        int3 q=clamp(int3(id)+int3(x,y,z),int3(0),size-1);
        on=max(on,mask.read(uint3(q)).r);
    }
    dst.write(half4(on),id);
}
inline float through(Volume m,float3 p,float3 v,int n){
    float dist=length(v), optical=0;
    float3 dv=v*scale3;
    for(int i=0;i<n;i++){
        float f=(float(i)+.5f)/float(n);
        float t=f*(.28f+.72f*f);
        optical+=float(m.sample(black,p+t*dv).x)*(.28f+1.44f*f);
    }
    return exp(-1.34f*dist*optical/n);
}
#include "solid-optics.metalh"
inline float hg(float g,float cosTheta){
    float d=1.f+g*g-2.f*g*cosTheta;
    return (1.f-g*g)*rsqrt(d)/d;
}
inline float3 observer(constant Uniform& u){
    float a=u.camera.x,e=u.camera.y;
    return float3(u.camera.w,u.config.x,0)+3.2f*float3(sin(a)*cos(e),sin(e),cos(a)*cos(e));
}
// Precompute scattering into the camera direction. Cool softbox, split amber
// edge light and a finite heated disk use separate shadow integrations.
kernel void illuminate(FieldOut dst [[texture(0)]],Volume m [[texture(1)]],Volume fluid [[texture(2)]],
        Volume objects [[texture(3)]], constant Uniform& u [[buffer(0)]],uint3 id [[thread_position_in_grid]]){
    float4 b=float4(m.read(id));
    float sigma=b.x;
    if(sigma<=0){dst.write(half4(0),id);return;}
    float3 p=gridPos(m,id), x=p/scale3-origin;
    float3 eye=normalize(observer(u)-x);
    float3 toBurner=float3(u.frame.y,.011f,u.frame.z)-x;
    float dist=length(toBurner),prec=u.config.y;
    int n=prec>6.5f?19:prec>5.5f?28:prec>4.5f?19:prec>3.5f?66:(prec>2.5f?46:18);
    float path=min(.69f,min((.375f+x.z)/-key.z,(1-x.y)/key.y));
    float sk=through(m,p,key*path,n);
    float sr=through(m,p,rimDir*.49f,(n*3)/4);
    float sf=through(m,p,toBurner*.92f,(n*2)/3);
    if(prec>2.5f){
        float3 shift=float3(.039f,0,.012f);
        sf=sf*.34f+.33f*(through(m,p,(toBurner+shift)*.95f,n/2)+through(m,p,(toBurner-shift)*.95f,n/2));
        float3 side=float3(.023f,.026f,-.004f);
        sk=.50f*sk+.25f*(through(m,p,(key+side)*path,n)+through(m,p,(key-side)*path,n));
    }
    if(u.objects.x>.5f){
        sk*=.12f+.88f*solidShadow(objects,x,key,path);
        sr*=.18f+.82f*solidShadow(objects,x,rimDir,.49f);
        sf*=.15f+.85f*solidShadow(objects,x,toBurner/max(dist,.0001f),dist);
    }
    float shade=float(m.sample(black,p+.014f*key*scale3).x);
    float bevel=clamp(.66f+.229f*(sigma-shade),.05f,1.90f);
    float beam=x.y+.65f*x.x+.09f*x.z;
    float pattern=.162f+.67f*lens(beam,.52f,.285f)+.23f*lens(beam,.337f,.054f);
    float phase=hg(.38f,-dot(eye,key));
    float edge=hg(.51f,-dot(eye,rimDir));
    float3 keyL=ice*(.76f*phase*pattern*sk*bevel)*(.13f+1.02f*ramp(.055f,.45f,x.y));
    float3 sideL=mix(float3(1.f,.305f,.089f),float3(.29f,.182f,.76f),ramp(.24f,.75f,x.y));
    sideL*=sr*(.069f+.27f*lens(x.y-x.x*.28f,.314f,.145f))*edge;
    float g=hg(.31f,-dot(eye,toBurner/max(.0001f,dist)));
    float disk=u.frame.w*.029f/(.0105f+dist*dist);
    float3 fire=copperLight*disk*(.092f+sf*1.36f)*g;
    fire+=float3(1.21f,.192f,.012f)*square(float(fluid.read(id).g))*sat(1.f-x.y*3.34f);
    float3 radiance=keyL+sideL+fire+float3(.008,.018,.036);
    dst.write(half4(half3(radiance*sigma),half(sigma)),id);
}

// Short-range second scattering order. Integrate incoming in-scattered
// radiance on six signed axes, with transmittance along each path.
kernel void bounce(FieldOut dst [[texture(0)]],Volume src [[texture(1)]],
        constant Uniform& u [[buffer(0)]],uint3 id [[thread_position_in_grid]]){
    float4 base=float4(src.read(id));
    if(base.w<=0){dst.write(half4(0),id);return;}
    float3 p=gridPos(src,id);
    float3 sum=0;
    int n=u.config.y>2.5f?6:3;
    for(int a=0;a<6;a++){
        float3 dir=a<2?float3(.921f,.207f,.329f):(a<4?float3(-.275f,.947f,.157f):float3(-.279f,-.235f,.931f));
        dir*=((a&1)?-1.f:1.f)*scale3;
        float tr=1;
        for(int j=0;j<n;j++){
            float t=(float(j)+.5f)/n;
            float step=.125f*(.33f+1.34f*t)/n;
            float4 b=float4(src.sample(black,p+dir*(.125f*t*(.33f+.67f*t))));
            float tau=step*b.w;
            sum+=tr*step*b.xyz*exp(-.5f*tau);
            tr*=exp(-tau);
        }
    }
    base.xyz+=sum*(.43f/6.f)*base.w;
    dst.write(half4(base),id);
}
struct Hit {float a,b;float3 n,m;};
inline Hit box(float3 ro,float3 rd,float3 center,float3 radius){
    float3 t=(center-ro)/rd,h=abs(radius/rd);
    float3 lo=t-h,hi=t+h;
    float a=max3(lo),b=-max3(-hi);
    float3 n=step(lo.yzx,lo.xyz)*step(lo.zxy,lo.xyz)*-sign(rd);
    float3 m=step(hi.xyz,hi.yzx)*step(hi.xyz,hi.zxy)*sign(rd);
    return {a,b,n,m};
}
inline float3 normaliseRay(float3 v){
    return normalize(select(v,float3(.000001f),abs(v)<.000001f));
}
inline float noise2(float2 p){
    float2 id=floor(p),s=fract(p);s=s*s*(3-2*s);
    return mix(mix(hash21(id),hash21(id+float2(1,0)),s.x),
        mix(hash21(id+float2(0,1)),hash21(id+1),s.x),s.y);
}
inline float roundedRect(float2 p,float2 halfSize,float r){
    float2 d=abs(p)-halfSize+r;
    return min(max(d.x,d.y),0.f)+length(max(d,0.f))-r;
}
inline float stripe(float x,float spacing,float radius,float aa){
    float f=abs(fract(x/spacing+.5f)-.5f)*spacing;
    return 1-ramp(radius-aa,radius+aa,f);
}

// Distant rails and defocused pilot lights occupy two different depths.
// All positions are world-locked even in the moving macro shot.
inline float3 studio(float3 p,float3 rd,float footprint){
    float2 q=(p+rd*((-.79f-p.z)/rd.z)).xy;
    float2 farpos=(p+rd*((-1.71f-p.z)/rd.z)).xy;
    float y=q.y;
    float3 c=float3(.0019f,.0031f,.0072f)+float3(.006,.017,.025)*gauss((y-.61f)*1.8f);
    float x=q.x;
    float blades=pow(.5f+.5f*cos(x*176.f+.41f*sin(x*14.f)),6.f);
    float west=gauss(1.65f*(x+.56f))*lens(y,.89f,.61f);
    float east=gauss(2.1f*(x-.76f))*lens(y,.47f,.60f);
    float blinds=1-ramp(.59f,.98f,abs(x));
    float iris=1-ramp(.32f,.83f,abs(x));
    float3 haze=ice*.047f*west+float3(.026,.058,.093)*.28f*east;
    float strut=stripe(x,.1784f,.0065f,.0095f);
    c+=(haze+ice*.009f*blades)*blinds*(1-.84f*strut)*(.52f+.43f*blades);
    c+=float3(.04,.012,.009)*gauss((y-.077f)*7.f)*iris;
    c+=float3(.036,.079,.141)*lens(x,-.855f,.117f)*lens(y,.7f,.45f);
    c+=float3(.108,.044,.012)*lens(x,.888f,.104f)*lens(y,.33f,.47f);
    float yb=y-.48f;
    float left=lens(x,-.988f,.018f)*.14f+lens(x,-.876f,.011f)*.077f+lens(x,-1.53f,.026f)*.062f;
    float right=lens(x,1.103f,.026f)*.20f+lens(x,.925f,.012f)*.095f+lens(x,1.14f,.02f)*.12f;
    c+=ice*left*lens(y,.71f,.54f)+copperLight*right*lens(y,.37f,.25f);
    c+=ice*.115f*lens(x,1.24f,.021f)*lens(y,.62f,.52f);
    // A soft band of lamps well outside focus, mostly visible beyond the tank.
    float2 r=farpos*float2(6.8f,5.55f);
    float2 k=floor(r);
    float4 random=float4(hash21(k+13),hash21(k-25),hash21(k+65),hash21(k+89));
    float2 sep=(fract(r)-.5f)*float2(.14706f,.18018f)-.051f*(random.xy-.5f);
    float d=length(sep),rad=.012f+.020f*random.w;
    float bulb=.44f*(1-ramp(rad*.74f,rad*1.41f,d))+.19f*lens(d,rad,.006f)+.40f*gauss(d/(rad*1.7f));
    float power=ramp(.60f,.94f,random.z)*lens(farpos.y,.39f,.38f)*ramp(.78f,1.11f,abs(x));
    c+=mix(float3(.20,.57,1.01),float3(1.f,.303,.061),ramp(.25f,.55f,random.y))*
                power*bulb*(.06f+.28f*random.x);
    // Offset flag cuts a diagonal through the light on the ribbed wall.
    c*=.59f+.41f*ramp(.12f,.35f,y+x*.42f);
    c+=ice*.054f*gauss((y+x*.496f-.72f)/.078f)*lens(x,-.82f,.42f);
    return c*(.67f+.33f*gauss(yb*2.f));
}
inline float3 graphite(float3 p,bool side,float aa,float t);
inline float3 floorColor(float3 ro,float3 rd,float2 source,float heat,float aa){
    float3 p=ro+rd*((-.127f-ro.y)/rd.y);
    float2 k=p.xz;
    float edge=roundedRect(k,float2(.797,.414),.056f);
    float g=noise2(k*float2(9,112));
    float grain=noise2(k*float2(61,409));
    float grooves=noise2(k*float2(245,372));
    float spread=max(.001f,k.y-.417f);
    float3 rx=reflect(rd,float3(0,1,0));
    rx=normaliseRay(rx+float3((g-.5f)*.026f,.010f*(grain-.5f),.001f*(grooves-.5f)));
    float3 c=studio(p,rx,aa)*float3(.27,.31,.38);
    Hit mirror=box(p,rx,float3(0,-.061f,0),float3(.81,.061,.436));
    if(mirror.a<mirror.b&&mirror.a>0){
        float3 m=p+rx*mirror.a;
        c=graphite(m,abs(mirror.n.x)>.5f,aa+.0035f,0)*(.24f+.36f*grain);
    }
    c=mix(c,float3(.003,.006,.011),.44f*ramp(.04f,.65f,spread));
    float light=gauss((k.x+.69f)*5.85f)+.66f*gauss((k.x-.72f)*5.4f);
    c+=float3(.004,.009,.014)+float3(.037,.067,.12)*light*(.09f+.91f*g);
    c+=copperLight*(.027f+.092f*heat)*lens(k.x,source.x,.11f+spread*.52f)*gauss(spread*2.4f)*(.22f+.87f*grain);
    c+=ice*.12f*lens(abs(k.x),.793f,.021f+spread*.19f)*gauss(spread*2.8f);
    c+=copperLight*.086f*gauss((spread-.065f)*30.f)*gauss(k.x*1.65f)*(.2f+grain);
    c*=(.61f+.20f*grain+.23f*g+.08f*grooves)*(.09f+.91f*ramp(-.009f,.091f,edge));
    return c*(1-.62f*ramp(.55f,1.7f,k.y))*(.26f+.74f*ramp(-.67f,-.2f,k.y));
}
inline float3 environment(float3 ro,float3 rd,float2 burner,float heat,float aa){
    if(rd.y<-.001f){
        float z=ro.z+rd.z*((-.127f-ro.y)/rd.y);
        if(z>-.41f)return floorColor(ro,rd,burner,heat,aa);
        if(z>-.70f)return mix(studio(ro,rd,aa),floorColor(ro,rd,burner,heat,aa),ramp(-.70f,-.41f,z));
    }
    return studio(ro,rd,aa);
}
// Metallic plinth. A recessed copper line, ceramic grille, screws and pulse light
// are evaluated in object space so they remain attached through camera moves.
inline float line2(float2 p,float2 a,float2 b){
    float2 v=b-a;
    return length(p-a-v*sat(dot(p-a,v)/dot(v,v)));
}
// Small inlaid maker's mark cut into the face of the instrument.
inline float inscription(float2 pos,float aa){
    float2 s=(pos-float2(-.612f,.054f))/.021f;
    if(s.x<-.16f||s.x>6.65f||s.y<-.13f||s.y>1.13f)return 0;
    int glyph=int(floor((s.x+.19f)/1.22f));
    float2 p=float2(s.x-1.22f*glyph,s.y);
    float2 a=float2(0,0),b=float2(.63f,0),c=float2(0,1),d=float2(.63f,1),m=float2(.315f,.5f);
    float e=1.f;
    switch(glyph){
    case 0: e=min(line2(p,a,c),min(line2(p,float2(0,.60f),b),line2(p,float2(.135f,.49f),d)));break;
    case 1: e=min(line2(p,c,float2(.315f,0)),min(line2(p,d,float2(.315f,0)),line2(p,float2(.135f,.65f),float2(.49f,.65f))));break;
    case 2: {
        e=min(line2(p,float2(.235f,0),b),line2(p,float2(.39f,1),c));
        e=min(e,line2(p,float2(.132f,.435f),float2(.497f,.565f)));
        if(p.x<.24f)e=min(e,abs(length(p-float2(.24f,.24f))-.24f));
        if(p.x>.39f)e=min(e,abs(length(p-float2(.39f,.76f))-.24f));
        break;
    }
    case 3: e=p.y>.68f?abs(length(p-float2(.315f,.68f))-.315f):min(abs(p.x),abs(p.x-.63f));break;
    case 4: e=min(min(line2(p,a,c),line2(p,b,d)),min(line2(p,a,m),line2(p,b,m)));break;
    case 5: e=line2(p,a,c);break;
    }
    return 1-ramp(.056f-aa/.021f,.056f+aa/.021f,e);
}
inline float3 graphite(float3 p, bool side, float aa,float t){
    float x=side?p.z:p.x, y=-p.y;
    float grain=noise2(float2(x*8.f,y*1850.f));
    float stria=.88f+.22f*grain+.03f*(hash21(floor(p.xy*3170.f))-.5f);
    float l=.34f+lens(x,-.54f,.15f)+.86f*lens(x,.65f,.08f)+.24f*lens(x,.16f,.17f);
    float3 c=float3(.018,.025,.032)*l*(side?.61f:1.f)*stria*(.52f+.9f*lens(y,.024f,.055f));
    c+=arctic*l*(.25f*fine(y,.014f,.0014f+aa)+.092f*lens(y,.018f,.004f));
    c*=1-.86f*fine(y,.0275f,.0037f+aa);
    c+=float3(.52,.226,.07)*fine(y,.029f,.0012f+aa)*(.18f+.65f*l);
    c+=arctic*l*.058f*fine(y,.037f,.001f+aa);
    c*=1-.85f*ramp(.092f,.105f,y);
    c+=warm*(.08f+.05f*l)*fine(y,.106f,.0015f+aa);
    if(!side){
        float2 pnt=float2(x+.672f,y-.065f);
        c+=float3(.295,.221,.133)*inscription(float2(x,y),aa+.00025f)*(.63f+.23f*sin(x*37.f));
        float d=length(pnt);
        c*=1.f-.83f*(1-ramp(.012f,.014f,d));
        c+=float3(.28,.34,.4)*fine(d,.012f,aa+.0008f)*(.4f-.35f*pnt.y/.014f);
        c+=float3(2.8,1.05,.28)*(.95f+.05f*sin(t*3.f))*(1-ramp(.004f,.007f+aa,d));
        c+=warm*.16f*gauss(d/.020f);
        if(abs(x-.54f)<.137f){
            float d=roundedRect(float2(abs(fract(x/.017f)-.5f)*.017f,y-.065f),float2(.0035,.013),.0031);
            c=mix(c,float3(.0018,.0023,.003),1-ramp(-aa,aa,d));
            c+=.035f*fine(d,.001f,aa)*sat((y-.059f)*81.f);
        }
    }
    return c;
}
inline float3 deck(float2 p,float2 source,float heat,float aa,float t){
    float2 q=p-source;
    float r=length(q);float th=atan2(q.y,q.x);
    float bd=min(.75f-abs(p.x),.375f-abs(p.y));
    float g=noise2(p*float2(32,810));
    float h=sat(heat/1.26f);
    float a=.11f+.9f*(lens(p.x,-.64f,.142f)+lens(p.x,.71f,.084f));
    float3 c=float3(.067,.104,.138)*a*(.38f+.33f*g);
    c+=arctic*.095f*gauss((p.x+.28f)*1.05f)*lens(p.y,-.315f,.116f);
    c+=warm*h*(.066f*gauss(r/.40f)+.35f*gauss(r/.161f))*(.54f+.59f*g);
    if(bd<.008f)c+=arctic*.26f*sat(.5f-p.y)*fine(bd,.002f,aa+.0011f);
    if(bd<0){
        float3 brushed=float3(.054,.075,.103)*(.85f+g)*(.35f+a);
        brushed+=arctic*.32f*fine(bd,-.015f,.0012f+aa);
        brushed+=warm*.23f*fine(bd,-.028f,.0007f+aa);
        brushed+=arctic*.51f*fine(bd,-.055f,.0022f+aa);
        return brushed;
    }
    // Narrow rails of the translation stage.
    float rail=abs(abs(p.y)-.252f);
    c*=1-.72f*fine(rail,0.f,.0049f+aa);
    c+=arctic*.065f*fine(rail,.005f,.0008f+aa);
    float2 corners=abs(p)-float2(.697,.312);
    if(length(corners)<.021f){
        float s=length(corners);
        c=mix(c,float3(.076,.096,.113)*(.68f+.36f*sin(2.f*atan2(corners.y,corners.x))),1-ramp(.013f,.016f,s));
        c*=1-.9f*fine(s,.014f,.0015f+aa);
        c*=1-.88f*fine(dot(corners,float2(.77,.64)),0.f,.0014f+aa)*(1-ramp(.007f,.01f,s));
    }
    // Recessed induction element, turned copper retaining ring and radial vents.
    if(r<.163f){
        float occlusion=lens(r,.126f,.018f);
        c*=1.f-.85f*occlusion;
        float dial=abs(fract(th*(72.f/(2.f*pi))+.5f)-.5f);
        float major=(1-ramp(.04f,.09f,abs(fract(th*(12.f/(2.f*pi))+.5f)-.5f)));
        float brass=(1-ramp(.032f,.085f,dial))*ramp(.137f,.139f,r)*(1-ramp(.143f+.009f*major,.145f+.009f*major,r));
        c=mix(c,float3(.39,.211,.105)*(.75f+.4f*cos(th-.71f)),brass);
    }
    float s=abs(abs(p.y)-.343f);
    c+=ice*(.061f+.15f*lens(p.x,-.65f,.21f))*fine(s,0.f,.0011f+aa);
    c+=ice*.038f*fine(abs(abs(p.x)-.728f),0.f,.0021f+aa);
    // Caustics along the glass-to-metal interface.
    c*=1.f-.7f*gauss(bd/.021f);
    c+=ice*(.24f+.12f*cos(p.x*17.f))*lens(bd,.010f,.003f)*sat(.59f-p.y);
    c+=copperLight*.08f*h*gauss(r/.20f);
    return c;
}
// Intersect the solid platter analytically. Both the raised annulus and the
// sunken ceramic are real surfaces, so the lip occludes the winding at grazing angles.
inline float3 hotplate(float3 flat,float3 rd,float2 source,float heat,float aa,float t,float3 c){
    float2 v=flat.xz-source;
    if(length(v)>.236f || rd.y>-.008f) return c;
    float height=.0135f;
    float2 slope=rd.xz/rd.y;
    float2 top=v+height*slope;
    float2 ceramic=v+.006f*slope;
    float rt=length(top),r=length(v);
    float h=sat(heat/1.32f);
    c*=1.f-.79f*gauss((r-.119f)/.027f);
    float outer=.133f,inner=.092f;
    float3 copper=float3(.84f,.35f,.101f);
    if(rt>outer){
        float qa=dot(slope,slope);
        float qb=dot(v,slope);
        float disc=qb*qb-qa*(dot(v,v)-outer*outer);
        if(qa<.000001f||disc<0.f)return c;
        float y=(-qb+sqrt(disc))/qa;
        if(y<0 || y>height)return c;
        float2 n=(v+y*slope)/outer;
        float sheen=lens(n.x,-.69f,.13f)+.61f*lens(n.x,.59f,.08f);
        float3 wall=copper*(.08f+.28f*sheen)*(.59f+.38f*cos(y*2310.f));
        wall+=float3(1,.75,.41)*(.09f+sheen)*fine(y,.0116f,aa+.00071f);
        wall+=ice*(.056f+.28f*sheen)*fine(y,.003f,aa+.0005f);
        return wall*(.27f+.73f*ramp(0,.009f,y));
    }
    float theta=atan2(top.y,top.x);
    float3 glint=mix(float3(1,.65,.31),float3(.42,.78,1),sat(.5f-.59f*top.x/outer));
    float flash=gauss(cos(theta-.77f)*9.f)+.6f*gauss(cos(theta+.63f)*6.f);
    float threads=.50f+.45f*cos(rt*4633.f)*sat(.00051f/aa);
    float3 cap=copper*(.30f+.27f*threads)*(.18f+flash+.42f*abs(sin(theta*2.f+.13f)));
    cap+=glint*flash*.28f;
    cap+=glint*(.19f+.94f*flash)*fine(rt,.1313f,aa+.0012f);
    cap+=glint*(.46f+.92f*flash)*fine(rt,.1215f,aa+.00065f);
    cap*=1.f-.87f*fine(rt,.126f,aa+.001f);
    float slit=abs(fract(theta*(64.f/(2.f*pi)))-.5f);
    float d=roundedRect(float2(slit*.0107f,rt-.1088f),float2(.00224f,.0073f),.00176f);
    cap*=.039f+.96f*ramp(-aa,aa,d);
    cap+=glint*(.13f+.19f*flash)*fine(d,.00034f,.00039f+aa)*sat((rt-.101f)*90.f);
    cap+=copperLight*(.036f+1.65f*h)*fine(rt,.096f,aa+.0013f);
    cap+=glint*.15f*fine(rt,.099f,aa+.00034f);
    float2 rivet=float2((fract(theta*(6.f/(2.f*pi))+.5f)-.5f)*.131f,rt-.1259f);
    if(length(rivet)<.0035f){
        float rhex=max(abs(rivet.x),dot(abs(rivet),float2(.5f,.866f)));
        cap=glint*(.11f+.77f*fine(length(rivet),.0026f,.00042f+aa))*ramp(.001f,.0016f,rhex);
    }
    if(rt>inner)return cap;
    if(length(ceramic)>=inner){
        float qa=dot(slope,slope),qb=dot(v,slope);
        float y=(-qb-sqrt(max(.0f,qb*qb-qa*(dot(v,v)-inner*inner))))/max(qa,.0001f);
        return copper*(.10f+.13f*threads)+copperLight*h*(.3f+2.f*gauss((y-.006f)*343.f));
    }
    float rs=length(ceramic);
    float phi=atan2(ceramic.y,ceramic.x);
    float track=rs-.00048f*sin(phi*4.f+rs*64.f);
    float spacing=.0143f;
    float wire=abs(fract(track/spacing+.5f)-.5f)*spacing;
    float glare=pow(sat(1.f-square(wire/.0047f)),.86f);
    float body=pow(h,1.9f)*(.96f+.060f*sin(3.4f*t));
    float filament=body*(.78f+.13f*sin(phi*5.f+rs*209.f+t*2.f)+.08f*cos(71.f*phi));
    float3 coil=float3(.054,.014,.009)*(.31f+.75f*threads);
    coil+=copperLight*body*(.28f+.50f*gauss(wire/.007f));
    coil+=float3(1,.141f+.20f*filament,.015f+.11f*filament)*filament*11.4f*glare;
    coil+=float3(1.54,.72,.16)*body*gauss(rs/.041f);
    return coil*(.38f+.62f*ramp(0.f,.010f,inner-rs));
}
// Edge reflections are computed in the plane of each polished sheet.
inline float3 glass(float3 c,float3 p,float3 normal,float3 rd,float aa,bool inside){
    bool vertical=abs(normal.y)<.5f;
    bool side=abs(normal.x)>.5f;
    float2 st=vertical?float2(side?p.z:p.x,p.y-.5f):p.xz;
    float2 span=vertical?float2(side?.383f:.758f,.508f):float2(.758f,.383f);
    float2 rim=span-abs(st);
    float f=min(rim.x,rim.y);
    float3 rv=reflect(rd,normal);
    float mu=sat(abs(dot(normal,rd)));
    float cosT=sqrt(1.f-(1.f-mu*mu)/(1.51f*1.51f));
    float fres=.5f*(square((mu-1.51f*cosT)/(mu+1.51f*cosT))+
                       square((1.51f*mu-cosT)/(1.51f*mu+cosT)));
    float3 sky=float3(.003,.009,.016);
    float w=st.x+rv.x*.78f+.15f*st.y;
    sky+=arctic*(.47f*lens(w,-.94f,.12f)+.13f*lens(w,.71f,.055f)+.22f*lens(w,.95f,.16f));
    sky+=float3(.94,1,1)*.39f*lens(w,-.795f,.018f);
    sky+=warm*.14f*lens(w,.84f,.032f)*gauss((p.y-.42f)*2.f);
    sky+=arctic*.21f*lens(st.y+rv.y*.82f,.345f,.042f);
    if(!vertical)sky+=arctic*(.042f+.15f*lens(st.x,-.34f,.40f));
    // Long strip lights are reflected at different angles by each facet.
    float strip=st.x+rv.x*.98f-rv.y*.26f;
    sky+=ice*.094f*lens(strip,-.55f,.044f)*ramp(.36f,.91f,p.y);
    sky+=ice*.18f*lens(strip,-.87f,.019f)*lens(p.y,.58f,.41f);
    sky+=copperLight*.21f*lens(strip,.63f,.027f)*lens(p.y,.29f,.3f);
    float bevel=(1-ramp(.004f,.011f,f));
    float line=fine(f,.0013f,.00087f+aa)+.55f*fine(f,.0075f,.00065f+aa)+.11f*fine(f,.0125f,.001f+aa);
    float lum=.20f+.53f*lens(st.x,-.54f,.32f)+.41f*lens(st.x,.69f,.157f)+.38f*lens(st.y,.38f,.091f);
    float3 tint=mix(float3(.38,.82,.99),float3(.98,.56,.24),sat(.69f-p.y*2.f));
    float3 ref=tint*(lum*line+.052f*bevel)+arctic*.15f*fine(rim.y,.006f,.0012f+aa);
    float strength=inside?.40f:1.f;
    float density=1.f/max(.15f,cosT);
    c*=exp(-float3(.029,.008,.012)*density*strength);
    ref*=.45f+.36f*abs(sin(2.91f*st.y+1.42f*st.x+.97f*rv.x));
    ref+=tint*line*(.97f*lens(st.x,.652f,.045f)+1.2f*lens(st.x,-.661f,.053f)+
                   .74f*lens(st.y,.4f,.061f)+.44f*lens(st.y,-.23f,.082f));
    c=mix(c,c*float3(.72,.897,.937)*.53f,bevel*strength);
    c=mix(c,sky,fres*strength);
    c+=ref*strength;
    if(!inside && !side && vertical && normal.z>.5f){
        // Tiny condensed beads at cold edges. The dry central sight line
        // stays clear. Both a dark meniscus and two lamp images are resolved.
        float cold=ramp(.46f,.74f,abs(st.x))+.73f*ramp(.27f,.5f,st.y);
        if(cold>.022f){
            for(int k=0;k<2;k++){
                float spacing=k==0?.029f:.0125f;
                float2 grid=st/spacing+float(k)*47.36f;
                float2 id=floor(grid);
                float rnd=hash21(id);
                float r=.048f+.196f*square(hash21(id+23.f));
                float2 pt=(fract(grid)-.5f-.46f*(float2(hash21(id+19.f),hash21(id-39.f))-.5f))/r;
                pt.y*=.91f;
                float s=length(pt);
                float opacity=ramp(.79f,.99f,rnd+.202f*min(1.f,cold))*sat(cold)*(1.f-ramp(.8f,1.05f,s));
                if(opacity>.01f){
                    float3 spots=ice*(.045f+1.17f*gauss(length(pt-float2(-.29f,.42f))/.25f));
                    spots+=copperLight*.48f*gauss(length(pt-float2(.34f,-.49f))/.22f);
                    c=mix(c,.21f*c+spots*(1-ramp(.64f,.96f,s)),opacity*.57f);
                }
            }
        }
        float u=st.x+.695f;
        float y=p.y-.10f;
        if(y>=-.001f&&y<.801f&&u>-.009f&&u<.049f){
            float scale=step(abs(fract(y*10.f+.5f)-.5f),.032f);
            float halfstep=step(abs(fract(y*20.f+.5f)-.5f),.05f);
            float length=.009f+.007f*halfstep+.010f*scale;
            float ticks=stripe(y,.02f,.00052f,.0005f+aa)*ramp(-aa,aa,u)*(1-ramp(length-aa,length+aa,u));
            c+=float3(.35,.44,.48)*ticks*(.32f+.29f*scale);
        }
    }
    return c;
}


struct Cloud {float3 glow;float tr;float2 bend;};
constexpr sampler nearestBrick(coord::normalized,address::clamp_to_edge,filter::nearest);
// The outer loop advances identically with and without empty-space skipping.
// The samples of a nonempty segment are never dropped or shifted.
inline Cloud march(Volume field,Volume medium,Volume flags,float3 o,float3 rd,float t0,float t1,
        float jitter,float ds,bool thermal) {
    Cloud v={float3(0),1.f,float2(0)};
    if(t0>=t1)return v;
    float h=float(field.get_height());
    int n=max(1,int(ceil((t1-t0)*h/ds)));
    float dl=(t1-t0)/float(n);
    int chunk=max(1,int(3.f/ds));
    float3 dp=rd*dl*scale3;
    float3 start=(o+origin+rd*t0)*scale3;
    for(int i=0;i<n&&v.tr>.002f;i+=chunk){
        float3 p=start+(float(i)+jitter)*dp;
        if(flags.sample(nearestBrick,p).r==0.h)continue;
        int end=min(n-i,chunk);
        for(int k=0;k<end;k++){
            float3 loc=p+float(k)*dp;
            float4 q=float4(field.sample(tri,loc));
            if(thermal){
                float4 lay=float4(medium.sample(tri,loc));
                v.bend+=lay.zw*dl*.66f;
                // Resolve thinner wisps at the ray sample, between lattice points.
                float marker=lay.y;
                float ann=.5f+.5f*cos(36.0f*marker+2.6f*sin(marker*7.6f));
                float crest=ann*ann*ann;
                q*=(.48f+1.72f*crest);
                q.xyz*=(.81f+.48f*ann);
            }
            float tau=q.w*dl;
            float tr=exp(-tau);
            float stepWeight=tau<.06f ? (1.f+tau*(-.5f+tau/6.f)) : (1.f-tr)/tau;
            v.glow+=v.tr*dl*stepWeight*q.xyz;
            v.tr*=tr;
        }
    }
    return v;
}

inline float firstSolid(Volume objects,float3 o,float3 rd,float t0,float t1) {
    float h=1.f/float(objects.get_height());
    float t=t0;
    for(int i=0;i<360 && t<t1;++i){
        float d=solidRange(objects,o+rd*t);
        if(d<.055f*h)return t;
        t+=max(.18f*h,.84f*d);
    }
    return t1;
}
inline Cloud marchChamber(Volume field,Volume medium,Volume flags,Volume objects,float3 o,float3 rd,
        float t0,float t1,float jitter,float ds,constant Uniform& u) {
    float t=(u.objects.x>.5f && t0<t1)?firstSolid(objects,o,rd,t0,t1):t1;
    Cloud v=march(field,medium,flags,o,rd,t0,t,jitter,ds,true);
    if(t<t1){
        v.glow+=v.tr*solidLighting(objects,medium,o+rd*t,rd,1.f/float(objects.get_height()),u);
        v.tr=0.f;
    }
    return v;
}

inline float3 shiftInGlass(float3 rd,float3 n){
    float3 insideRD=refract(rd,n,1.f/1.50f);
    return .0078f*(insideRD/max(.25f,abs(dot(insideRD,n)))-rd/max(.12f,abs(dot(rd,n))));
}

inline float3 shadeSurface(float3 ro,float3 rd,float aa,Cloud v,float3 refl,constant Uniform& u){
    float t=u.frame.x;
    float2 burner=u.frame.yz;
    float3 color=0;
    Hit base=box(ro,rd,float3(0,-.061f,0),float3(.81,.061,.436));
    float stop=1.e3f;
    bool atDeck=false;
    if(base.a<base.b&&base.b>0){
        atDeck=base.n.y>.5f;stop=base.a;
    }
    Hit shell=box(ro,rd,float3(0,.50f,0),float3(.758,.508,.383));
    if(!(shell.a<shell.b && shell.a<stop && shell.b>0)){
        if(stop==1.e3f)return environment(ro,rd,burner,u.frame.w,aa);
        float3 p=ro+rd*stop;
        return atDeck?deck(p.xz,burner,u.frame.w,aa,t):graphite(p,abs(base.n.x)>.5f,aa,t);
    } else {
        if(stop<=shell.b&&!atDeck)color=graphite(ro+rd*stop,abs(base.n.x)>.5f,aa,t);
        float3 entry=ro+rd*shell.a;
        float3 offset=shiftInGlass(rd,shell.n);
        float3 o=ro+offset;
        float3 endPoint=ro+rd*shell.b;
        if(stop>shell.b){
            float3 bend=normaliseRay(rd+float3(v.bend,0.f));
            float3 endRay=endPoint+offset;
            color=environment(endRay,bend,burner,u.frame.w,aa);
            color=glass(color,endPoint,shell.m,rd,aa,true)+refl;
        }else if(atDeck) {
            float3 b=o-rd*(o.y/rd.y);
            b.xz+=v.bend*.19f;
            color=deck(b.xz,burner,u.frame.w,aa,t);
            float brushed=noise2(b.xz*float2(41,644));
            color+=refl*(.8f+.39f*brushed);
            color=hotplate(b,rd,burner,u.frame.w,aa,t,color);
        }
        // Slight haze light around the emitter.
        float3 dd=float3(burner.x,.022f,burner.y)-ro;
        float3 lp=rd*dot(dd,rd)-dd;
        float halo=exp(-dot(lp,lp)*81.f);
        color=v.glow+color*v.tr+warm*(.12f*u.frame.w*halo);
        color=glass(color,entry,shell.n,rd,aa,false);
    }
    return color;
}


// An internal reflection ray contributes a ghost of the flame in the back
// glass and a grazing reflection of the smoke in the steel work surface.
inline float3 secondary(Volume field,Volume medium,Volume flags,float3 o,float3 rd,
        float jitter,constant Uniform& u){
    Hit pane=box(o,rd,float3(0,.5f,0),float3(.75f,.50f,.375f));
    if(pane.a>=pane.b || pane.a<=0)return float3(0);
    bool steel=pane.m.y<-.5f;
    float cosine=abs(dot(rd,pane.m));
    float f=.047f+.87f*pow(sat(1.f-cosine),5.f);
    float3 point=o+rd*pane.b;
    float3 reflected=normaliseRay(reflect(rd,pane.m));
    float3 start=point+.0003f*reflected;
    Hit exit=box(start,reflected,float3(0,.5f,0),float3(.75f,.50f,.375f));
    Cloud w=march(field,medium,flags,start,reflected,0,exit.b,jitter,u.config.y>2.5f?.89f:1.46f,false);
    float3 r=w.glow;
    if(steel){
        float3 wall=start+reflected*exit.b;
        r+=w.tr*ice*(.11f*lens(abs(wall.x),.72f,.057f)+.136f*lens(wall.x,-.57f,.071f));
        return (.096f+.21f*f)*r;
    }
    if(reflected.y<-.002f){
        float2 back=(start-reflected*(start.y/reflected.y)).xz;
        float radius=distance(back,u.frame.yz);
        float e=.35f*gauss(radius/.114f)+.47f*lens(radius,.081f,.014f);
        r+=w.tr*e*copperLight*u.frame.w;
    }
    return r*(f*.48f);
}

struct CameraSample {
    float3 cx,cy,cw,ro,aim,rd;
    float height,close,seed;
};
inline CameraSample cameraRay(float2 pixel,float2 wh,float2 hashPixel,constant Uniform& u){
    float2 xy=(pixel-wh*.5f)/wh.y;xy.y=-xy.y;
    float az=u.camera.x,el=u.camera.y;
    float3 cw=float3(sin(az)*cos(el),sin(el),cos(az)*cos(el));
    float3 cx=float3(cos(az),0.f,-sin(az)),cy=cross(cw,cx);
    float3 ro=observer(u);
    float height=1.576f/u.camera.z*max(1.f,1.57f*wh.y/wh.x);
    float3 aim=-3.2f*cw+height*(cx*xy.x+cy*xy.y);
    float3 rd=normaliseRay(aim);
    float close=ramp(1.f,2.75f,u.camera.z);
    return {cx,cy,cw,ro,aim,rd,height,close,hash21(hashPixel+7.136f)};
}

// Run a single optical ray for picking, including the glass displacement.
kernel void pickBody(Volume objects [[texture(0)]],constant Uniform& u [[buffer(0)]],
        constant float4& cursor [[buffer(1)]],device int& picked [[buffer(2)]]){
    constexpr sampler nearestId(coord::normalized,address::clamp_to_edge,filter::nearest);
    CameraSample eye=cameraRay(cursor.xy,cursor.zw,cursor.xy,u);
    float3 ro=eye.ro,rd=eye.rd;
    Hit shell=box(ro,rd,float3(0,.50f,0),float3(.758,.508,.383));
    picked=-1;
    if(shell.a>=shell.b || shell.a<=0.f)return;
    float3 o=ro+shiftInGlass(rd,shell.n);
    Hit cell=box(o,rd,float3(0,.5f,0),float3(.75,.5,.375));
    float stop=min(cell.b,shell.b);
    float t=firstSolid(objects,o,rd,max(cell.a,shell.a),stop);
    if(t<stop)picked=int(objects.sample(nearestId,(o+rd*t+origin)*scale3).y)/8-1;
}
inline float3 optics(CameraSample eye,float2 wh,Cloud v,float3 refl,constant Uniform& u,int samples){
    float3 cx=eye.cx,cy=eye.cy,cw=eye.cw,ro=eye.ro,aim=eye.aim;
    float close=eye.close,seed=eye.seed,height=eye.height,quality=u.config.y;
    // Thin lens. Rays from a spiral disk on the entrance pupil meet at the
    // moving focal plane. The volume is kept sharp and shared across these rays.
    float focus=3.2f-close*(cw.x*(u.frame.y-u.camera.w)+cw.z*u.frame.z-.049f*cw.y);
    float aperture=quality>2.5f?mix(.0075f,.022f,close):.003f;
    if(quality>4.5f)aperture*=.45f;
    float3 target=aim*(focus/3.2f);
    float3 color=0;
    float2 lensPoint=float2(cos(6.2831853f*seed),sin(6.2831853f*seed));
    float2 offset=float2(.375f,.125f);
    float aa=.38f*height/wh.y;
    for(int k=0;k<samples;++k){
        float2 iris=lensPoint*sqrt((float(k)+.5f)/float(samples))*aperture;
        float3 originOffset=cx*iris.x+cy*iris.y;
        float3 ray=normaliseRay(target-originOffset+(height/wh.y)*(cx*offset.x+cy*offset.y));
        color+=shadeSurface(ro+originOffset,ray,aa,v,refl,u);
        lensPoint=float2(-.737368879f*lensPoint.x-.675490294f*lensPoint.y,
                          .675490294f*lensPoint.x-.737368879f*lensPoint.y);
        offset=float2(-offset.y,offset.x);
    }
    return clamp(color/float(samples),0.f,60.f);
}

kernel void photograph(Out image [[texture(0)]],Volume field [[texture(1)]],
        Volume medium [[texture(2)]],Volume flags [[texture(3)]],Volume noise [[texture(4)]],
        Volume objects [[texture(5)]], constant Uniform& u [[buffer(0)]],uint2 gid [[thread_position_in_grid]]){
    float2 wh=float2(image.get_width(),image.get_height());
    CameraSample eye=cameraRay(float2(gid)+.5f,wh,float2(gid),u);
    float3 ro=eye.ro,rd=eye.rd;
    float quality=u.config.y;
    float jitter=.25f+.5f*eye.seed;
    float3 refl=0;
    Cloud v={float3(0),1.f,float2(0)};
    Hit shell=box(ro,rd,float3(0,.50f,0),float3(.758,.508,.383));
    if(shell.a<shell.b && shell.a>0){
        float3 o=ro+shiftInGlass(rd,shell.n);
        Hit cell=box(o,rd,float3(0,.5f,0),float3(.75,.5,.375));
        float ds=quality>3.5f?.158f:(quality>2.5f?.252f:(quality>1.5f?.48f:.68f));
        v=marchChamber(field,medium,flags,objects,o,rd,max(cell.a,shell.a),min(cell.b,shell.b),jitter,ds,u);
        if(quality>1.5f)refl=secondary(field,medium,flags,o,rd,jitter,u);
    }
    int samples=quality>3.5f?40:(quality>2.5f?16:(quality>1.5f?4:2));
    image.write(half4(half3(optics(eye,wh,v,refl,u,samples)),1),gid);
}

// Integrate once per adaptive ray footprint. The three outputs stay in scene-linear space.
// Neither surface silhouettes nor the heater texture go through this filter.
kernel void liveVolume(Out radiance [[texture(0)]],Out specular [[texture(1)]],Out slope [[texture(2)]],
        Volume field [[texture(3)]],Volume medium [[texture(4)]],Volume flags [[texture(5)]],
        Volume objects [[texture(6)]], constant Uniform& u [[buffer(0)]],uint2 gid [[thread_position_in_grid]]){
    float2 wh=u.extent.zw;
    CameraSample eye=cameraRay((float2(gid)+.5f)*(wh/u.extent.xy),wh,float2(gid),u);
    float3 ro=eye.ro,rd=eye.rd;
    // Low-discrepancy pixel phases stratify depth samples over a neighbourhood.
    float jitter=.08f+.84f*fract(52.982f*fract(dot(float2(gid),float2(.06711056f,.00583715f))));
    float3 refl=0;
    Cloud v={float3(0),1.f,float2(0)};
    Hit shell=box(ro,rd,float3(0,.50f,0),float3(.758,.508,.383));
    if(shell.a<shell.b && shell.a>0){
        float3 o=ro+shiftInGlass(rd,shell.n);
        Hit cell=box(o,rd,float3(0,.5f,0),float3(.75,.5,.375));
        float ds=(u.config.y>5.5f&&u.config.y<6.5f)?.190f:.229f;
        v=marchChamber(field,medium,flags,objects,o,rd,max(cell.a,shell.a),min(cell.b,shell.b),jitter,ds,u);
        refl=secondary(field,medium,flags,o,rd,jitter,u);
    }
    radiance.write(half4(half3(v.glow),half(v.tr)),gid);
    specular.write(half4(half3(refl),0),gid);
    slope.write(half4(half2(v.bend),0,0),gid);
}

// A bounded high-pass correction on the
// interpolant avoids extrapolating dark radiance or negative optical depth.
inline float4 reconstruct(Surface src,float2 uv,float2 high,float gain){
    float2 d=1.f/float2(src.get_width(),src.get_height());
    float4 a=float4(src.sample(tri,uv));
    float4 sides=float4(src.sample(tri,min(uv+float2(d.x,0),high)))+float4(src.sample(tri,uv-float2(d.x,0)))
                +float4(src.sample(tri,min(uv+float2(0,d.y),high)))+float4(src.sample(tri,uv-float2(0,d.y)));
    float4 r=a+gain*(4*a-sides);
    r=clamp(r,.85f*a,1.15f*a);
    r.w=min(1.f,r.w);
    return r;
}

kernel void liveGlass(Out image [[texture(0)]],Surface radiance [[texture(1)]],
        Surface specular [[texture(2)]],Surface slope [[texture(3)]],
        constant Uniform& u [[buffer(0)]],uint2 gid [[thread_position_in_grid]]){
    float2 wh=float2(image.get_width(),image.get_height());
    float2 size=float2(radiance.get_width(),radiance.get_height());
    float2 high=(u.extent.xy-.5f)/size;
    float2 uv=min((float2(gid)+.5f)/wh*(u.extent.xy/size),high);
    CameraSample eye=cameraRay(float2(gid)+.5f,wh,float2(gid),u);
    // Leading inverse of the separable linear-interpolation transfer
    // sinc^2(k/2) = 1-k^2/12+O(k^4), bounded to protect dark areas.
    float4 light=reconstruct(radiance,uv,high,u.config.y>6.5f?1.f/12.f:.019f);
    Cloud v={light.xyz,light.w,float2(slope.sample(tri,uv).xy)};
    float3 refl=float3(specular.sample(tri,uv).xyz);
    // Project the thin-lens disk onto the work surface or the exit window.
    // Store its radius in screen pixels; smoke stays on the focal plane.
    Hit deckHit=box(eye.ro,eye.rd,float3(0,-.061f,0),float3(.81,.061,.436));
    Hit pane=box(eye.ro,eye.rd,float3(0,.50f,0),float3(.758,.508,.383));
    float depth=deckHit.a<deckHit.b?deckHit.a:(pane.a<pane.b?pane.b:4.f);
    depth*=max(.01f,-dot(eye.rd,eye.cw));
    float focus=3.2f-eye.close*(eye.cw.x*(u.frame.y-u.camera.w)+eye.cw.z*u.frame.z-.049f*eye.cw.y);
    float aperture=mix(.0075f,.022f,eye.close);
    float coc=3.2f*wh.y*aperture/eye.height*abs(1.f/max(1.f,depth)-1.f/focus);
    float cover=1.f-v.tr+min(.8f,dot(v.glow,float3(.23f,.55f,.22f)));
    // At the bevel the front sheet, rather than the exit, sets focus.
    if(pane.a<pane.b){
        float3 edge=float3(.758,.508,.383)-abs(eye.ro+eye.rd*pane.a-float3(0,.50,0));
        float rim=edge.x+edge.y+edge.z-max3(edge);
        float front=3.2f*wh.y*aperture/eye.height*abs(1.f/max(1.f,-pane.a*dot(eye.rd,eye.cw))-1.f/focus);
        coc=mix(max(front,coc),coc,ramp(.013f,.022f,rim));
    }
    coc=mix(min(22.f,coc),min(1.14f,coc),ramp(.06f,.64f,cover));
    image.write(half4(half3(optics(eye,wh,v,refl,u,2)),half(coc)),gid);
}

kernel void reduceBloom(Out out [[texture(0)]],Surface input [[texture(1)]],
                        uint2 gid [[thread_position_in_grid]]){
    float2 uv=(float2(gid)+.5f)/float2(out.get_width(),out.get_height());
    float2 v=1.05f/float2(input.get_width(),input.get_height());
    half4 a=.32h*input.sample(tri,uv);
    a+=.17h*(input.sample(tri,uv+v)+input.sample(tri,uv-v)+
              input.sample(tri,uv+float2(-v.x,v.y))+input.sample(tri,uv+float2(v.x,-v.y)));
    out.write(a,gid);
}
inline float3 curve(float3 v){
    v=max(v,0.f);
    float3 a=(v*(2.51f*v+.03f))/(v*(2.43f*v+.59f)+.14f);
    return saturate(a);
}
kernel void develop(texture2d<float,access::write> out [[texture(0)]],Surface input [[texture(1)]],
            Surface b0 [[texture(2)]],Surface b1 [[texture(3)]],Surface b2 [[texture(4)]],
            Surface b3 [[texture(5)]],Surface b4 [[texture(6)]],
            constant Uniform& u [[buffer(0)]],uint2 gid [[thread_position_in_grid]]){
    float2 wh=float2(out.get_width(),out.get_height());
    float2 uv=(float2(gid)+.5f)/wh;
    float4 pixel=float4(input.read(gid));
    float3 c=pixel.xyz;
    float3 close=float3(b0.sample(tri,uv).xyz);
    // Reuse the scene-linear light pyramid to integrate the footprint not
    // covered by the two lens samples. Do this before the contrast curve.
    if(u.config.y>4.5f){
        float r=pixel.w;
        float3 soft=mix(close,float3(b1.sample(tri,uv).xyz),ramp(2.9f,6.5f,r));
        soft=mix(soft,float3(b2.sample(tri,uv).xyz),ramp(6.6f,13.7f,r));
        if(r>.4f){
            float2 d=float2(1.f,.36f)*min(1.45f,r*.39f)/wh;
            float2 e=float2(-d.y,d.x*wh.x/wh.y)*float2(wh.y/wh.x,1);
            float3 near=(float3(input.sample(tri,uv+d).xyz)+float3(input.sample(tri,uv-d).xyz)+
                         float3(input.sample(tri,uv+e).xyz)+float3(input.sample(tri,uv-e).xyz))*.25f;
            c=mix(c,near,.81f*ramp(.4f,1.68f,r));
            c=mix(c,soft,ramp(1.18f,3.72f,r));
        }
        close=mix(close,c,ramp(1.8f,4.f,r));
    }
    float3 glow=.055f*close+.058f*float3(b1.sample(tri,uv).xyz)+.063f*float3(b2.sample(tri,uv).xyz)
        +.077f*float3(b3.sample(tri,uv).xyz)+.115f*float3(b4.sample(tri,uv).xyz);
    // A far weaker horizontal spread represents the iris streak on hot highlights.
    float3 streak=0;
    for(int i=0;i<9;i++){
        float d=(float(i)+.5f)/9.f;
        float2 x=float2(.096f*d*d,0);
        float3 v=float3(b3.sample(tri,uv+x).xyz)+float3(b3.sample(tri,uv-x).xyz);
        streak+=max(float3(0),v-.98f)*(1.f-.66f*d);
    }
    float3 color=c*.913f+glow*.81f+.0036f*streak*float3(1,.77,.51);
    // Local contrast is limited in scene-linear space, away from black.
    float3 band=float3(b2.sample(tri,uv).xyz);
    float3 wide=float3(b3.sample(tri,uv).xyz);
    if(u.config.y>4.5f)band=mix(band,c,ramp(7.f,14.f,pixel.w));
    color+=clamp(c-close,-.055f,.092f)*.13f;
    color+=clamp((close-band)*.29f+(band-wide)*.30f,-.15f*color,.22f*color);
    float2 corner=(uv-.5f)*float2(1.12f,.92f);
    float vignette=1.f-.98f*dot(corner,corner);
    float3 film=curve(u.config.z*vignette*color);
    float luma=dot(film,float3(.2126,.7152,.0722));
    film=saturate(mix(float3(luma),film,1.046f)-.0012f);
    film=select(1.055f*pow(film,float3(1.f/2.4f))-.055f,film*12.92f,film<.0031308f);
    float grain=hash21(float2(gid)+floor(u.frame.x*24.f)*.104f)-.5f;
    film+=grain*(.0032f+.0025f*film.g);
    out.write(float4(saturate(film),1),gid);
}
