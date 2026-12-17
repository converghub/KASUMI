#include <metal_stdlib>
#include <metal_raytracing>
using namespace metal;
using namespace raytracing;
struct Params{float4 film,view,optics;uint4 sizes;float4 motion;};
constant float pi=3.14159265359f;
float sq(float x){return x*x;}
float pulse(float x){return exp(-x*x);}
float3 unit(float3 x){return x*rsqrt(max(dot(x,x),1e-18f));}
// Stage the meridional zero contour as a lathe. Fine, non-axisymmetric
// variations are strictly visual: they never feed back into pressure.
float3 lathe(float2 xy,float a,constant Params& f) {
    float t=f.film.x,h=f.film.z;
    float r=xy.x, y=xy.y;
    float blend=f.optics.z*smoothstep(.06f,.56f,t);
    float q=saturate(y/max(h,.035f)),phase=a*19-.439823f;
    float ar=a+.066f*sin(3*a+.2f)+.013f*sin(7*a+1.2f);
    float wave=.5f+.5f*cos(phase+.12f*sin(4*a+t));
    float w=wave*wave;
    float att=smoothstep(.60f,2.42f,t)*(.78f+.21f*cos(7*a+.37f)+.24f*sin(4*a+.9f));
    float lip=blend*smoothstep(.33f,.73f,r);
    float edge=pulse((1.f-q)*5.3f);
    float lift=h*att*lip;
    y+=lift*(q*q*(.056f*sin(4*a+.2f)+.034f*cos(7*a-.9f)) + powr(q,3.f)*(.132f*w-.087f)+edge*(.182f*w*w-.046f));
    r+=lift*(q*q*(.067f*cos(6*a+.9f)+.026f*sin(9*a+t*.4f))+.137f*(w-.29f)*q*q*q);
    r+=lip*h*q*(.008f*sin(24*a+6*q+2.4f*sin(3*a+t))+.0024f*cos(57*a-8*q+1.8f*sin(7*a))+.00085f*sin(83*a-13*q+4*sin(5*a-t)));
    float plane=smoothstep(.32f,.65f,xy.x)*(1-smoothstep(.013f,.1f,abs(y)));
    float rad=xy.x;
    y+=plane*blend*(.006f*sin(25*rad-5*t+1.9f*sin(a*4))+.002f*sin(39*rad-9*t+2.7f*cos(a*6)))
           *smoothstep(f.film.y-.02f,f.film.y+.28f,rad)*pulse((rad-f.film.y-.12f)/.8f);
    r+=lip*smoothstep(.43f,1.f,q)*(.005f*sin(43*a+t*.83f+3*q)+.003f*sin(33*a+5.6f*q-t*.5f));
    float an=mix(a,ar,blend*smoothstep(.4f,.8f,xy.x));
    return float3(r*cos(an),y,r*sin(an));
}
kernel void mesh(const device float4* rings[[buffer(0)]],device packed_float3* points[[buffer(1)]],
                 device packed_uint3* tris[[buffer(2)]],constant Params& f[[buffer(3)]],uint id[[thread_position_in_grid]]){
    uint cols=f.sizes.y, base=f.sizes.x*cols;
    if(id>=base){
        uint index=id-base,l=index/(24*13),j=(index/24)%13,i=index%24;
        if(l>=f.sizes.z)return;
        float4 sp=rings[f.sizes.x+l];
        float a=i*2*pi/24.f,b=j*pi/12.f;
        float3 norm=float3(sin(b)*cos(a),cos(b),sin(b)*sin(a));
        points[id]=sp.xyz+norm*sp.w*float3(.96,1.06,.96);
        uint e=id+(i==23?-23:1),s=j==12?0:24;
        tris[id*2]=uint3(id,e,id+s);tris[id*2+1]=uint3(id+s,e,e+s);
        return;
    }
    uint iy=id/cols,ix=id%cols;
    float4 d=rings[iy];
    float3 p=lathe(d.xy,ix*2*pi/cols,f);
    if(d.x>3.984f){p.xz*=15.f;p.y=f.film.w;}
    points[id]=p;
    uint B=iy*cols+(ix+1)%cols,C=uint(d.w)*cols+ix;
    tris[id*2]=uint3(id,B,C);
    tris[id*2+1]=uint3(C,B,uint(d.w)*cols+(ix+1)%cols);
}
kernel void normals(const device float4* rings[[buffer(0)]],const device packed_float3* points[[buffer(1)]],
                    device packed_float3* normals[[buffer(2)]],constant Params& f[[buffer(3)]],uint id[[thread_position_in_grid]]){
    uint cols=f.sizes.y,base=f.sizes.x*cols;
    if(id>=base){
        uint l=(id-base)/(24*13);
        if(l<f.sizes.z)normals[id]=unit((float3(points[id])-rings[f.sizes.x+l].xyz)*float3(1.085f,.89f,1.085f));
        return;
    }
    uint j=id/cols,i=id%cols;
    float4 d=rings[j];
    float3 across=float3(points[j*cols+(i+1)%cols])-float3(points[j*cols+(i+cols-1)%cols]);
    float3 along=float3(points[uint(d.w)*cols+i])-float3(points[uint(d.z)*cols+i]);
    float3 n=unit(cross(across,along));
    if(length_squared(n)<.5f)n=float3(0.f,sign(along.x),0.f);
    normals[id]=n;
}
float3 lights(float3 d,float3 p){
    float3 c=float3(.009f,.020f,.035f);
    float a=d.x+.04f*p.x,b=d.y+.024f*p.y;
    c+=float3(.035,.13,.21)*pulse((b-.04f)*3.5f);
    c+=float3(.47f,.59f,.7f)*smoothstep(.15f,.95f,d.y);
    float m=smoothstep(.0f,.14f,abs(d.z));
    c+=float3(4.5f,13.f,22.f)*(pulse((a+.765f)*18.f)+.28f*pulse((a+.64f)*44.f))*pulse((b-.12f)*1.4f);
    c+=float3(19.f,8.3f,3.2f)*(pulse((a-.69f)*17.f)+.44f*pulse((a-.845f)*48.f))*pulse((b-.12f)*1.65f);
    c+=float3(10,11,12)*pulse(23*(b-.54f+.08f*a))*pulse(1.9f*a)*m;
    c+=float3(.62,1.6,2.3)*pulse(44*(b+.044f))*m;
    c+=float3(12,9,6)*pulse(18*(a-.135f))*pulse((b-.42f)*4.f)*smoothstep(0.f,.6f,d.z);
    c+=float3(3.6,2.5,1.8)*pulse(43*(b+.32f-.12f*a));
    c+=float3(3.9,7.6,9.7)*pulse((a+.3f)*24)*pulse((b-.12f)*4.4f);
    c+=float3(7.6,5.7,3.1)*pulse((a-.3f)*36)*pulse((b-.025f)*4.4f);
    return c;
}
float3 backdrop(float3 d,float3 p){
    float k=(-6.5f-p.z)/min(d.z,-.02f);
    float2 a=(p.xy+d.xy*k)*float2(.167f,.25f);
    float3 c=mix(float3(.007,.019,.047),float3(.024,.104,.165),pulse((a.x+.6f)*1.8f));
    c+=float3(.09f,.38f,.54f)*pulse((a.x+.5f)*3.4f)*pulse((a.y-.1f)*1.3f);
    c+=float3(.45f,.15f,.038f)*pulse((a.x-.63f)*4.9f)*pulse((a.y+.1f)*1.85f);
    c+=float3(.8f,.72f,.56f)*pulse((a.x-.12f)*3.1f)*pulse((a.y+.42f)*3.8f);
    return c;
}
float3 floorLight(float3 x,float3 dir,constant Params& f){
    float3 p=x+dir*clamp((-.16f-x.y)/min(dir.y,-.01f),0.f,14.f);
    float2 a=p.xz;
    float r=length(a);
    float centre=.22f+.69f*pulse((a.x+.65f)*.8f);
    float3 b=float3(.007,.044,.069)*centre+float3(.003,.006,.009);
    b+=float3(.21,.31,.38)*pulse(.95f*(a.x-.36f))*pulse(.87f*(a.y+2.1f));
    b+=float3(.07,.26,.41)*pulse(.52f*(a.x+2.65f))*pulse((a.y+1.15f)*.88f);
    b+=float3(.35,.097,.023)*pulse(.86f*(a.x-2.08f))*pulse((a.y+.78f)*.72f);
    float dr=r-f.film.y, theta=atan2(a.y,a.x);
    float mask=pulse(dr*4.f)*smoothstep(.2f,.64f,f.film.x);
    b*=1-.64f*mask;
    b+=float3(.15,.31,.44)*pulse(19*(dr+.19f+.018f*sin(13*theta)))*(.6f+.34f*sin(19*theta+.6f))*smoothstep(.3f,.68f,f.film.x);
    b*=1-.62f*pulse(r*1.71f)*(1.f-smoothstep(.0f,.62f,f.film.x));
    return b;
}
float3 reflectedRoom(float3 d, float3 p,constant Params& f){
    float2 a=(p.xy+d.xy*(-6.f-p.z)/min(-.01f,d.z))*float2(.149,.157);
    float3 col=float3(.0014,.005,.013);
    col+=float3(.015,.082,.145)*pulse(1.55f*(a.x+.44f))*pulse(1.65f*(a.y-.42f));
    col+=float3(.076,.29,.47)*pulse(4.1f*(a.x+.71f))*pulse(2.f*(a.y-.21f));
    col+=float3(.39,.105,.026)*pulse(4.7f*(a.x-.64f))*pulse(1.87f*(a.y-.22f));
    col+=float3(.37,.26,.16)*pulse(3.1f*(a.x-.11f))*pulse(4.f*(a.y-.085f));
    col+=float3(.26,.73,.84)*pulse(5.f*(a.x+1.1f))*pulse(4.f*(a.y-.37f));
    col+=float3(.008,.025,.051)*pulse(1.8f*(a.y-.86f));
    return col;
}

float3 aces(float3 c){return saturate((c*(2.51f*c+.03f))/(c*(2.43f*c+.59f)+.14f));}
float3 trace(float3 o,float3 dir,constant Params& f,primitive_acceleration_structure accel,
             const device packed_float3 *normals,const device packed_uint3* tris){
    ray a(o,dir,.00015f,90.f);
    intersector<triangle_data> walker;
    walker.assume_geometry_type(geometry_type::triangle);
    bool wet=false;
    float3 color=0,trans=1;
    for(uint i=0;i<f.sizes.w;i++){
        auto hit=walker.intersect(a,accel);
        if(hit.type==intersection_type::none){
            float3 back=wet?floorLight(a.origin,a.direction,f):
                (a.direction.z<-.50f?backdrop(a.direction,a.origin):lights(a.direction,a.origin)*.16);
            color+=trans*back;
            return color;
        }
        float3 p=a.origin+hit.distance*a.direction;
        uint3 id=tris[hit.primitive_id];
        float2 uv=hit.triangle_barycentric_coord;
        float3 norm=unit(float3(normals[id.x])*(1-uv.x-uv.y)+float3(normals[id.y])*uv.x+float3(normals[id.z])*uv.y);
        float3 v=a.direction;
        if(dot(norm,v)>0)norm=-norm;
        if(wet)trans*=exp(-hit.distance*float3(1.32,.47,.24));
        float eta=wet?1.333f:1.f/1.333f;
        float c=clamp(-dot(norm,v),0.f,1.f);
        float sn=1-eta*eta*(1-c*c);
        float3 mirrored=reflect(v,norm);
        float x=saturate(1-(wet?sqrt(max(0.f,sn)):c));
        float fres=.02037f+.97963f*x*x*x*x*x;
        if(sn<=0){
            a=ray(p,mirrored,.00019f,90.f);
            continue;
        }
        float3 reflected=lights(mirrored,p);
        if(wet)reflected*=.57f;
        if(i==0&&p.y<.067f&&norm.y>.83f){
            float3 direct=floorLight(p,refract(v,norm,eta),f);
            float3 behind=mix(reflectedRoom(mirrored,p,f),reflected,.019f);
            float3 base=(1-fres)*direct;
            if(mirrored.y>.015f&&p.z>-.1f){
                // Trace the pool's reflected ray back through the real crown.
                color+=trans*base;
                trans*=fres;
                wet=false;a=ray(p,mirrored,.00025f,50.f);
                if(walker.intersect(a,accel).type!=intersection_type::none) continue;
                return color+trans*behind;
            }
            return color+trans*(base+fres*behind);
        }
        color+=trans*fres*reflected;
        trans*=1-fres;
        float3 next=eta*v+(eta*c-sqrt(sn))*norm;
        if(wet==false&&p.y<.03f&&norm.y>.89f&&next.y<-.36f){
            return color+trans*floorLight(p,next,f);
        }
        a=ray(p,next,.00018f,90.f);wet=!wet;
    }
    return color+trans*.26f*lights(a.direction,a.origin);
}
kernel void photograph(texture2d<float,access::write> out[[texture(0)]],primitive_acceleration_structure accel[[buffer(0)]],
                       const device packed_float3* normals[[buffer(1)]],const device packed_uint3* tris[[buffer(2)]],
                       constant Params& f[[buffer(3)]],uint2 id[[thread_position_in_grid]]){
    float2 size=float2(out.get_width(),out.get_height());
    if(any(id>=uint2(size)))return;
    float2 uv=((float2(id)+.5f)/size-.5f)*2;
    float2 xy=uv*float2(f.view.w,-1);
    float phi=f.view.x,tilt=f.view.y;
    float3 back=float3(sin(phi)*cos(tilt),sin(tilt),cos(phi)*cos(tilt));
    float3 right=float3(cos(phi),0,-sin(phi)),up=cross(back,right);
    float3 o=float3(0,f.optics.y,0)+back*10.f;
    float3 d=unit(-back+f.optics.x*(right*xy.x+up*xy.y));
    float3 c=trace(o,d,f,accel,normals,tris);
    c*=1-.265f*dot(uv,uv);
    out.write(float4(aces(1.24f*c),1.f),id);
}

// Small single-frame reconstruction kernel. No frame reuse.
kernel void finish(texture2d<half,access::sample> input[[texture(0)]],
                   texture2d<float,access::write> out[[texture(1)]],uint2 id[[thread_position_in_grid]]){
    uint2 dims=uint2(out.get_width(),out.get_height());
    if(any(id>=dims))return;
    constexpr sampler smp(coord::pixel,address::clamp_to_edge,filter::linear);
    float2 q=float2(id)+.5f;
    half3 col=input.read(id).xyz;
    half3 a=input.sample(smp,q+float2(-.89f,-.89f)).xyz;
    half3 b=input.sample(smp,q+float2(.89f,-.89f)).xyz;
    half3 c=input.sample(smp,q+float2(-.89f,.89f)).xyz;
    half3 d=input.sample(smp,q+float2(.89f,.89f)).xyz;
    half3 low=(a+b+c+d)*.25h;
    half3 mid=(input.sample(smp,q+float2(-.37f,.45f)).xyz+
               input.sample(smp,q+float2(.45f,.37f)).xyz+
               input.sample(smp,q+float2(-.45f,-.37f)).xyz+
               input.sample(smp,q+float2(.37f,-.45f)).xyz)*.25h;
    half k=smoothstep(.028h,.44h,abs(low.g-col.g));
    half3 C=mix(col,mid,.48h)+(.33h*k+.077h)*(low-col);
    half3 glow=(input.sample(smp,q+float2(3.5f,.5f)).xyz+input.sample(smp,q+float2(.5f,-3.5f)).xyz+
         input.sample(smp,q+float2(-3.5f,-.5f)).xyz+input.sample(smp,q+float2(-.5f,3.5f)).xyz)*.25h;
    C=mix(C,glow,.045h)+.048h*max(half3(0),glow-.32h);
    float3 film=powr(saturate(float3(C)),float3(1.f/2.2f));
    float grain=fract(52.982f*fract(dot(q,float2(.06711056f,.00583715f))))-.5f;
    out.write(float4(film+grain/255.f,1),id);
}
