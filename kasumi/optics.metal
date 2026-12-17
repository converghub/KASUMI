#include <metal_stdlib>
using namespace metal;

struct Uniform { float4 frame, camera, config; };
using Volume=texture3d<half,access::sample>;
using Surface=texture2d<half,access::sample>;
using Out=texture2d<half,access::write>;
constexpr sampler tri(coord::normalized,address::clamp_to_edge,filter::linear);
constexpr sampler tile(coord::normalized,address::repeat,filter::linear);
constant float3 scale3=float3(2.f/3.f,1,4.f/3.f);
constant float3 origin=float3(.75,0,.375);
constant float3 warm=float3(1,.282,.053);
constant float3 arctic=float3(.36,.77,1.06);
constant float3 keyDir=float3(-.511,.712,-.482);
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

// Integrate two separate light paths through the true advected density field.
// The cache is shared by all primary viewing rays at a given instant.
inline float2 thermalSlope(Volume f,float3 p){
    float2 dp=float2(.013f,0);
    float gx=float(f.sample(tri,p+dp.xyy).g)-float(f.sample(tri,p-dp.xyy).g);
    float gy=float(f.sample(tri,p+dp.yxy).g)-float(f.sample(tri,p-dp.yxy).g);
    return float2(gx,gy);
}
kernel void scatterLight(texture3d<half,access::write> illumination [[texture(0)]],
                         Volume fluid [[texture(1)]],constant Uniform& u [[buffer(0)]],
                         texture3d<half,access::write> gradT [[texture(2)]],
                         uint3 gid [[thread_position_in_grid]]) {
    float3 p=(float3(gid)+.5f)/float3(fluid.get_width(),fluid.get_height(),fluid.get_depth());
    if(u.config.y<=2.5f)gradT.write(half4(half2(thermalSlope(fluid,p)),0,0),gid);
    float density=float(fluid.read(gid).r);
    if(density<.00015f){illumination.write(half4(0,0,1,1),gid);return;}
    float3 world=p/scale3-origin;
    float3 flame=float3(u.frame.y,.0f,u.frame.z)-world;
    int n=u.config.y>1.5?22:12;
    float coolPath=min(min((world.x+.75f)/(-keyDir.x),(1.f-world.y)/keyDir.y),
                     min(.65f,(world.z+.375f)/(-keyDir.z)));
    float sum=0,fuel=0;
    float3 v=keyDir*scale3*coolPath;
    for(int i=0;i<n;i++){
        float t=(float(i)+.5f)/n;
        float f=t*(.4f+.6f*t),w=.4f+1.2f*t;
        sum+=float(fluid.sample(tri,p+v*f).x)*w;
        fuel+=float(fluid.sample(tri,p+flame*scale3*(.95f*f)).x)*w;
    }
    float transmit=exp(-43.f*sum*coolPath/n);
    float ember=exp(-16.f*fuel*length(flame)/n);
    float shade=float(fluid.sample(tri,p+keyDir*scale3*.022f).x);
    float bevel=clamp(.50f+(density-shade)*4.18f,.045f,1.f);
    float3 dr=.022f*scale3;
    float neighbourhood=float(fluid.sample(tri,p+float3(dr.x,0,0)).r+fluid.sample(tri,p-float3(dr.x,0,0)).r+
        fluid.sample(tri,p+float3(0,dr.y,0)).r+fluid.sample(tri,p-float3(0,dr.y,0)).r+
        fluid.sample(tri,p+float3(0,0,dr.z)).r+fluid.sample(tri,p-float3(0,0,dr.z)).r)/6.f;
    illumination.write(half4(bevel,neighbourhood,transmit,ember),gid);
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

// Soft-focus black cyclorama with a backlit fluted optical screen.
inline float3 studio(float3 p,float3 rd,float footprint){
    float2 q=(p+rd*((-.69f-p.z)/rd.z)).xy;
    float broad=lens(q.y,.57f,.61f);
    float fade=gauss(q.x*.995f);
    float wash=gauss(q.x*1.58f+.63f)*gauss((q.y-.83f)*1.48f);
    float3 c=float3(.0023f,.005f,.0105f)+float3(.011,.028,.042)*broad*fade
        +float3(.010,.025,.032)*wash;
    float r=q.x+.003f*sin(6*q.y);
    float ribs=cos(r*267.2f);
    float profile=pow(sat(ribs*.5f+.5f),6.f);
    float soft=1-ramp(.65f,1.32f,abs(r));
    c+=float3(.017,.037,.044)*broad*(.15f+.55f*wash+.14f*fade)*soft*profile;
    c+=float3(.031,.075,.096)*broad*soft*stripe(r,.1176f,.00055f,.0035f)*.43f;
    c*=1-.52f*ramp(.04f,.34f,.40f-q.y);
    c+=arctic*.09f*lens(r,-.965f,.028f)*lens(q.y,.61f,.65f);
    c+=float3(.11,.039,.016)*lens(r,1.025f,.035f)*lens(q.y,.48f,.48f);
    c+=float3(.053,.061,.067)*lens(r,.883f,.010f)*lens(q.y,.38f,.36f);
    c+=float3(.25,.082,.028)*gauss((q.y-.095f)*8.f)*gauss(r*1.6f)*.18f;
    return c*(1.f-.23f*ramp(.65f,1.4f,length(q-float2(0,.38))));
}
inline float3 floorColor(float3 ro,float3 rd,float2 source,float heat,float aa){
    float3 p=ro+rd*((-.127f-ro.y)/rd.y);
    float2 k=p.xz;
    float edge=roundedRect(k,float2(.797,.414),.056f);
    float g=noise2(k*float2(9,140));
    float grain=noise2(k*float2(39,342));
    float spread=max(.001f,k.y-.417f);
    float light=gauss((k.x+.66f)*3.85f)+.72f*gauss((k.x-.72f)*5.4f);
    float3 c=float3(.007,.014,.021)+float3(.056,.088,.12)*light*(.21f+.79f*g);
    c+=warm*(.047f+.16f*heat)*lens(k.x,source.x,.15f+spread*.52f)*gauss(spread*2.4f)*(.26f+.74f*grain);
    c+=arctic*.084f*lens(abs(k.x),.783f,.028f+spread*.15f)*gauss(spread*2.8f);
    c+=warm*.112f*gauss((spread-.066f)*32.f)*gauss(k.x*1.65f)*(.2f+grain);
    c*=(.66f+.18f*grain+.15f*g)*(.10f+.9f*ramp(-.007f,.14f,edge));
    return c*(1-.66f*ramp(.55f,1.7f,k.y))*(.36f+.64f*ramp(-.67f,-.2f,k.y));
}
inline float3 environment(float3 ro,float3 rd,float2 burner,float heat,float aa){
    if(rd.y<-.001f){
        float z=ro.z+rd.z*((-.127f-ro.y)/rd.y);
        if(z>-.54f)return floorColor(ro,rd,burner,heat,aa);
        if(z>-.67f)return mix(studio(ro,rd,aa),floorColor(ro,rd,burner,heat,aa),ramp(-.67f,-.54f,z));
    }
    return studio(ro,rd,aa);
}

// Metallic plinth. A recessed copper line, ceramic grille, screws and pulse light
// are evaluated in object space so they remain attached through camera moves.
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
    float3 c=float3(.067,.104,.138)*a*(.58f+.49f*g);
    c+=arctic*.095f*gauss((p.x+.28f)*1.05f)*lens(p.y,-.315f,.116f);
    c+=warm*h*(.066f*gauss(r/.40f)+.35f*gauss(r/.161f))*(.55f+.88f*g);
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
        float chamfer=.34f+.6f*abs(cos(th*2.f+.9f));
        float3 copper=float3(.57,.23,.08)*chamfer;
        float3 cap=copper*(.24f+.14f*cos(1740.f*r));
        cap+=arctic*.17f*fine(r,.129f,.001f+aa)*sat(-sin(th));
        cap+=float3(.92,.81,.64)*(gauss(cos(th-.84f)*12.f)+.26f*gauss(cos(th+.52f)*6.f))*ramp(.111f,.119f,r);
        cap+=copper*.9f*fine(r,.124f,.0019f+aa)+arctic*.32f*fine(r,.118f,.0013f+aa);
        float groove=abs(fract(th*(48.f/(2.f*pi)))-.5f);
        cap*=1-.93f*(1-ramp(.08f,.23f,groove))*ramp(.099f,.104f,r)*(1-ramp(.111f,.114f,r));
        cap+=warm*(.1f+1.8f*h)*fine(r,.097f,.0018f+aa);
        if(r<.091f){
            cap=float3(.021,.007,.002)+float3(.18,.035,.004)*h;
            float wire=stripe(r,.014f,.0033f,aa+.001f);
            float luminous=6.6f*pow(h,1.55f)*(.89f+.10f*sin(3.4f*t));
            cap+=luminous*float3(1,.167f+.126f*h,.011f+.042f*h)*(.04f+.96f*wire);
            cap+=float3(1.35,.69,.21)*gauss(r/.039f)*h;
            cap*=.52f+.48f*(1-ramp(.08f,.091f,r));
        }
        c=mix(c,cap,1-ramp(.127f,.132f,r));
    }
    c+=float3(1,.23,.043)*.19f*h*gauss(r/.146f);
    return c;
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
    float fres=.037f+.89f*pow(sat(1-abs(dot(normal,rd))),5.f);
    float3 sky=arctic*.016f;
    float w=st.x+rv.x*.78f+.15f*st.y;
    sky+=arctic*(.47f*lens(w,-.94f,.12f)+.13f*lens(w,.71f,.055f)+.22f*lens(w,.95f,.16f));
    sky+=float3(.94,1,1)*.39f*lens(w,-.795f,.018f);
    sky+=warm*.14f*lens(w,.84f,.032f)*gauss((p.y-.42f)*2.f);
    sky+=arctic*.21f*lens(st.y+rv.y*.82f,.345f,.042f);
    if(!vertical)sky+=arctic*(.042f+.15f*lens(st.x,-.34f,.40f));
    float bevel=(1-ramp(.004f,.011f,f));
    float line=fine(f,.0013f,.00087f+aa)+.55f*fine(f,.0075f,.00065f+aa)+.11f*fine(f,.0125f,.001f+aa);
    float lum=.20f+.53f*lens(st.x,-.54f,.32f)+.41f*lens(st.x,.69f,.157f)+.38f*lens(st.y,.38f,.091f);
    float3 tint=mix(float3(.38,.82,.99),float3(.98,.56,.24),sat(.69f-p.y*2.f));
    float3 ref=tint*(lum*line+.052f*bevel)+arctic*.15f*fine(rim.y,.006f,.0012f+aa);
    float strength=inside?.36f:1.f;
    c=mix(c,c*float3(.72,.897,.937)*.53f,bevel*strength);
    c=mix(c,sky,fres*strength);
    c+=ref*strength;
    if(!inside && !side && vertical && normal.z>.5f){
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

// Front-to-back integration with transparent colored extinction, advected
// microstructure and accumulated thermal bending of the background.
struct Cloud { float3 glow;float tr;float2 bend; };
inline Cloud plume(Volume f,Volume ill,Volume noise,Volume gradT,float3 o,float3 rd,float t0,float t1,
                   float jitter,constant Uniform& u) {
    Cloud cloud={float3(0),1.f,float2(0)};
    float resolution=f.get_height();
    float quality=u.config.y;
    float stride=(quality>2.5f?.155f:(quality>1.5f?.35f:(quality>.5f?.68f:1.15f)))/resolution;
    if(t1<=t0)return cloud;
    int count=int(ceil((t1-t0)/stride));
    if(count<1)return cloud;
    float len=(t1-t0)/count;
    float3 raystep=rd*scale3*len;
    float3 p=(o+origin+rd*(t0+jitter*len))*scale3;
    float3 burner=float3(u.frame.y,.003f,u.frame.z);
    float3 sun=mix(float3(.50f,1.13f,1.60f),float3(.37f,1.17f,2.03f),sat(-rd.x+.25f));
    float3 tangerine=float3(1,.277f,.058f);
    float3 broadLight=normalize(float3(-.48f,.78f,-.45f));
    float3 eye=-rd;
    float3 drift=float3(.009f*u.frame.x,-.059f*u.frame.x,.012f*u.frame.x);
    int i=0;
    while(i<count&&cloud.tr>.006f){
        float4 raw=float4(f.sample(tri,p));
        float d=raw.r;
        if(d<.00038f&&raw.g<.00065f){
            // Even an empty sample can sit next to a thin, folded sheet.
            ++i;p+=raystep;continue;
        }
        float3 world=p/scale3-origin;
        float3 v=world-burner;
        float r2=dot(v,v);
        // The third scalar is transported dye, not an independent smoke shape.
        float3 g=world+drift+.138f*float3(raw.z,-raw.z,raw.g);
        float4 tex=float4(noise.sample(tile,g*.271f))-.5f;
        float4 fTex=float4(noise.sample(tile,g*.717f+.024f*tex.xyz))-.5f;
        float3 turbulence=tex.xyz+.46f*fTex.zxy;
        float warp=.024f*sat(.32f+raw.a+world.y*.98f);
        float3 samplePos=p+scale3*turbulence*warp;
        float4 fog=float4(f.sample(tri,samplePos));
        float4 lighting=float4(ill.sample(tri,samplePos));
        d=mix(d,fog.x,.9f);
        float filament=sat(abs(d-fog.z*1.32f)*1.35f);
        // Isolate wisps using the advected dye fraction and local contrast.
        float dye=fog.z/(.026f+fog.x);
        float curl=sin(dye*20.f+fog.y*6.f+1.45f*fTex.y+tex.x);
        float ridge=ramp(-.21f,.95f,curl)*ramp(.007f,.08f,d);
        d=max(.29f*d,d+(d-lighting.y)*1.39f);
        float contrast=clamp(1.f+(.92f*tex.w+.68f*fTex.w)*(.62f+filament+raw.a),.54f,1.66f)*(.64f+.98f*ridge);
        float extinction=24.f*max(0.f,d-.0012f)*contrast*(.4f+.74f*ramp(.008f,.128f,d));
        // Feather the edge of the active region. A raw threshold at this point
        // would let displaced density pop in and out along an otherwise empty ray.
        float alpha=(1-exp(-extinction*len))*ramp(.00038f,.006f,raw.x);
        float blue=.065f+.935f*lighting.b;
        float rim=lighting.x*(.89f+.35f*ridge);
        float hot=u.frame.w*(.039f/(.013f+r2))*(.10f+1.14f*lighting.a);
        float shaft=world.y+world.x*.42f+world.z*.07f;
        float3 cool=sun*blue*(.102f+1.3f*rim)*(.11f+.87f*ramp(.045f,.65f,world.y)+.52f*lens(shaft,.43f,.142f));
        float3 soft=float3(.035,.057,.105)*(.33f+world.y);
        float phase=1.f+.72f*sat(dot(eye,broadLight))+.9f*sat(dot(eye,normalize(v)));
        float3 lit=soft+cool+hot*phase*tangerine*(.7f+.5f*rim);
        lit+=float3(1.91f,.43f,.059f)*fog.y*fog.y*sat(1.f-world.y*3.25f);
        lit+=float3(.34,.39,.44)*fog.y*lighting.b*ramp(.25f,.53f,world.y);
        lit+=float3(.48,.14,.047)*lens(shaft,.24f,.085f)*sat(1.34f-2.f*rim)*blue;
        cloud.glow+=lit*(cloud.tr*alpha);
        if((i&1)==0 && raw.g>.001f){
            // In live mode the lighting pass has already differentiated T.
            float2 slope=quality>2.5f?thermalSlope(f,p):float2(gradT.sample(tri,p).xy);
            cloud.bend+=len*slope*1.17f*ramp(.001f,.006f,raw.g);
        }
        cloud.tr*=1-alpha;
        ++i;p+=raystep;
    }
    return cloud;
}

inline float3 shiftInGlass(float3 rd,float3 n){
    float3 insideRD=refract(rd,n,1.f/1.50f);
    return .0078f*(insideRD/max(.25f,abs(dot(insideRD,n)))-rd/max(.12f,abs(dot(rd,n))));
}

inline float3 shadeSurface(float3 ro,float3 rd,float aa,Cloud v,constant Uniform& u){
    float t=u.frame.x;
    float2 burner=u.frame.yz;
    float3 color=environment(ro,rd,burner,u.frame.w,aa);
    Hit base=box(ro,rd,float3(0,-.061f,0),float3(.81,.061,.436));
    float stop=1.e3f;
    bool atDeck=false;
    if(base.a<base.b&&base.b>0){
        float3 p=ro+rd*base.a;
        atDeck=base.n.y>.5f;stop=base.a;
        color=atDeck?deck(p.xz,burner,u.frame.w,aa,t):graphite(p,abs(base.n.x)>.5f,aa,t);
    }
    Hit shell=box(ro,rd,float3(0,.50f,0),float3(.758,.508,.383));
    if(shell.a<shell.b && shell.a<stop && shell.b>0){
        float3 entry=ro+rd*shell.a;
        float3 offset=shiftInGlass(rd,shell.n);
        float3 o=ro+offset;
        float3 endPoint=ro+rd*shell.b;
        if(stop>shell.b){
            float3 bend=normaliseRay(rd+float3(v.bend,0.f));
            float3 endRay=endPoint+offset;
            color=environment(endRay,bend,burner,u.frame.w,aa);
            color=glass(color,endPoint,shell.m,rd,aa,true);
        }else if(atDeck) {
            float3 b=o-rd*(o.y/rd.y);
            color=deck(b.xz+v.bend*.22f,burner,u.frame.w,aa,t);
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

// Four rotated subpixel samples for polished edges. They share the same much
// more expensive radiance integration through the volume at the pixel centre.
kernel void photograph(Out image [[texture(0)]],Volume fluid [[texture(1)]],
        Volume illumination [[texture(2)]],Volume noise [[texture(3)]],
        Volume gradT [[texture(4)]],
        constant Uniform& u [[buffer(0)]],uint2 gid [[thread_position_in_grid]]){
    float2 wh=float2(image.get_width(),image.get_height());
    float2 xy=(float2(gid)+.5f-wh*.5f)/wh.y;
    xy.y=-xy.y;
    float az=u.camera.x,el=u.camera.y;
    float3 cw=float3(sin(az)*cos(el),sin(el),cos(az)*cos(el));
    float3 cx=float3(cos(az),0.f,-sin(az)),cy=cross(cw,cx);
    float3 ro=float3(u.camera.w,u.config.x,0)+3.20f*cw;
    float height=1.576f/u.camera.z*max(1.f,1.57f*wh.y/wh.x);
    float3 aim=-3.2f*cw+height*(cx*xy.x+cy*xy.y);
    float3 rd=normaliseRay(aim);
    Cloud v={float3(0),1.f,float2(0)};
    Hit shell=box(ro,rd,float3(0,.50f,0),float3(.758,.508,.383));
    if(shell.a<shell.b && shell.b>0){
        float3 o=ro+shiftInGlass(rd,shell.n);
        Hit cell=box(o,rd,float3(0,.5f,0),float3(.75,.5,.375));
        float jitter=.2f+.6f*hash21(float2(gid)+7.136f);
        v=plume(fluid,illumination,noise,gradT,o,rd,max(cell.a,shell.a),min(cell.b,shell.b),jitter,u);
    }
    float3 color=0;
    if(u.config.y>1.5f){
        float2 s=float2(.375f,.125f);
        for(int k=0;k<4;++k){
            float3 ray=normaliseRay(aim+(height/wh.y)*(cx*s.x+cy*s.y));
            color+=.25f*shadeSurface(ro,ray,.40f*height/wh.y,v,u);
            s=float2(-s.y,s.x);
        }
    }else color=shadeSurface(ro,rd,.64f*height/wh.y,v,u);
    image.write(half4(half3(clamp(color,0.f,60.f)),1),gid);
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
kernel void develop(Out out [[texture(0)]],Surface input [[texture(1)]],
            Surface b0 [[texture(2)]],Surface b1 [[texture(3)]],Surface b2 [[texture(4)]],
            Surface b3 [[texture(5)]],Surface b4 [[texture(6)]],
            constant Uniform& u [[buffer(0)]],uint2 gid [[thread_position_in_grid]]){
    float2 wh=float2(out.get_width(),out.get_height());
    float2 uv=(float2(gid)+.5f)/wh;
    float3 c=float3(input.read(gid).xyz);
    float3 close=float3(b0.sample(tri,uv).xyz);
    float3 glow=.055f*close+.058f*float3(b1.sample(tri,uv).xyz)+.063f*float3(b2.sample(tri,uv).xyz)
        +.077f*float3(b3.sample(tri,uv).xyz)+.115f*float3(b4.sample(tri,uv).xyz);
    float3 color=c*.927f+glow;
    color+=clamp(c-close,-.075f,.075f)*.13f;
    float2 corner=(uv-.5f)*float2(1.12f,.92f);
    float vignette=1.f-.98f*dot(corner,corner);
    float3 film=curve(u.config.z*vignette*color);
    film=select(1.055f*pow(film,float3(1.f/2.4f))-.055f,film*12.92f,film<.0031308f);
    float grain=hash21(float2(gid)+floor(u.frame.x*24.f)*.104f)-.5f;
    film+=grain*(.0067f+.004f*film.g);
    out.write(half4(half3(saturate(film)),1),gid);
}
