#pragma once
// Read the completed KASUMI MAC step. +y points up. All reductions below
// use binary64 on the host; no field is advanced by this code.
#include "Reading.hpp"
#include <array>
#include <fstream>
#include <limits>
#include <numbers>

namespace water {
struct Axis {
    unsigned lo,hi;
    double t;
    Axis(double x,double h,unsigned n) {
        double a=std::clamp(x/h-.5,0.,double(n-1));
        lo=unsigned(a);hi=std::min(lo+1,n-1);t=a-lo;
    }
};
struct Probe {
    double level=0,hydro=0,extra=0,dynamic=0;
    double lower=0,upper=0;
};
struct Wall {
    double force=0,hydro=0,moment=0,reorder=0;
    double mixedMoment=0,lowerMoment=0,upperMoment=0;
    std::vector<double> profile;
};
struct Projection {
    double residual,minimum,forceError,coarseError,pressureError,momentError;
};

// On one ray segment between grid-centre lines the interpolant is
// quadratic. Return the rightmost t in [0,1] with P(t)>=level, or -1.
// In particular a local maximum can hide between two dry endpoints.
inline double lastWet(double left,double middle,double right,double level){
    if(right>=level)return 1.;
    double a=2*(left+right-2*middle),b=right-left-a,c=left-level;
    if(c<0&&(a>=0||b<=0||b>=-2*a))return -1.;
    // Compensate b² rounding near tangency. A sign search alone can
    // return a spurious interval of width sqrt(epsilon) at a double root.
    double d=std::fma(-4*a,c,b*b)+std::fma(b,b,-(b*b));
    if(c<0&&d<0)return -1.;
    double root=std::sqrt(std::max(0.,d));
    // The outer crossing has nonpositive derivative. Rationalize the
    // numerator for b<0, which also covers a falling linear profile.
    double t=b<0 ? 2*c/(root-b) : -.5*(b+root)/a;
    return std::clamp(t,0.,1.);
}

// Uniform point-to-lid pressure bound for this exact grid shape. Bound the
// squared dual norm on the unit-weight Neumann graph by summing its cosine
// modes with an integer upper sum. See docs/water.md for the derivation.
inline void checkPointBound(unsigned n) {
    if(n<32||n>192||n%4)throw std::invalid_argument("Unsupported certificate grid");
    constexpr uint64_t unit=uint64_t(1)<<32;
    uint64_t sum=0;
    for(unsigned z=0;z<n;++z)for(unsigned y=0;y<n/4;++y)for(unsigned x=0;x<n;++x){
        unsigned d=x*x+16*y*y+z*z;
        if(!d)continue;
        unsigned a=x||z ? 1u<<((x!=0)+(y!=0)+(z!=0)) : 8u;
        sum+=(unit*a+d-1)/d;
    }
    if(sum>4*n*unit)throw std::runtime_error("Point pressure inequality failed");
}
struct Fields {
    const WaterParams& c;
    const float4 *v;
    const simd_float2 *p;
    const unsigned n,m;
    const double h,g,rho,air,scale;
    std::vector<double> base,column;
    double volume=0,mode=0,top=0,spread=0,frontCap=0;
    unsigned rays50=0;
    static constexpr unsigned rays=32;
    std::array<double,4> front{};
    unsigned idx(unsigned x,unsigned y,unsigned z)const{return x+n*(y+m*z);}
    double density(double a)const{return air+(rho-air)*a;}
    double pressure(unsigned i,unsigned y)const{return scale*p[i].x+base[y];}
    // Gauge: the mean extrapolated pressure at the lid vanishes. Restore
    // the layer-minimum head removed by waterForce, including the gas.
    Fields(const Tank& tank,double rhoLiquid):
        c(tank.params()),v(static_cast<const float4*>(tank.flow().contents)),
        p(static_cast<const simd_float2*>(tank.potentials().contents)),
        n(c.dim.x),m(c.dim.y),h(c.fluid.x),g(c.fluid.y),rho(rhoLiquid),
        air(rho*c.fluid.z),scale(rho*h/c.extent.w),base(m),column(n*n){
        auto rows=static_cast<const simd_float2*>(tank.reference().contents);
        double q=0,topFraction=0;
        std::vector<double> sum(n),bed(n);
        for(unsigned z=0;z<n;++z){
            for(unsigned y=0;y<m;++y){
                for(unsigned x=0;x<n;++x)column[x+n*z]+=v[idx(x,y,z)].w;
            }
            for(unsigned x=0;x<n;++x){
                unsigned i=idx(x,m-1,z);
                q+=p[i].x;
                topFraction+=v[i].w;
                top=std::max(top,double(v[i].w));
                bed[x]+=double(v[idx(x,0,z)].w)/n;
                sum[x]+=column[x+n*z];
                column[x+n*z]*=h;
            }
        }
        for(unsigned x=0;x<n;++x){
            volume+=sum[x];
            mode+=sum[x]*std::cos(std::numbers::pi*(x+.5)/n);
        }
        mode*=2*h/(n*n);
        volume*=h*h*h;
        // Lower-cell fraction crossing at the leading end. Report three
        // levels so film sensitivity is observable, even when it is large.
        for(unsigned j=0;j<4;++j){
            double a=j==3 ? .001*n/h : .1+.4*j;
            const auto& profile=j==3?sum:bed;
            for(unsigned x=n;x-->0;){
                if(profile[x]<a)continue;
                front[j]=x+1==n ? n*h : h*(x+.5+(profile[x]-a)/(profile[x]-profile[x+1]));
                break;
            }
        }
        double head=-scale*q/(n*n)+.5*g*h*(rho-air)*(topFraction/(n*n)-rows[m-1].x);
        for(unsigned y=m;y-->0;){
            double dp=g*h*density(rows[y].x);
            base[y]=head+.5*dp;head+=dp;
        }
    }
    // Quarter-cylinder release. Locate the outermost crossing in each
    // azimuth, including a separate spread diagnostic for grid anisotropy.
    void radialFront(){
        front={};rays50=0;
        // Nonnegative bilinear weights imply a wet sample is in the
        // support of a wet bottom cell. Bound all angles, not just rays.
        unsigned cap2=0;
        for(unsigned z=0;z<n;++z)for(unsigned x=0;x<n;++x)if(v[idx(x,0,z)].w>=.5f){
            unsigned a=std::min(2*n,2*x+3),b=std::min(2*n,2*z+3);
            cap2=std::max(cap2,a*a+b*b);
        }
        auto up=[](double x){return std::nextafter(x,std::numeric_limits<double>::infinity());};
        frontCap=cap2 ? up(.5*h*up(std::sqrt(double(cap2)))) : 0.;
        double lo=2*n*h,hi=0;
        std::vector<double> knots;
        knots.reserve(2*n+1);
        for(unsigned j=0;j<rays;++j){
            double t=(j+.5)*std::numbers::pi/(2*rays),cx=std::cos(t),cz=std::sin(t);
            double end=n*h/std::max(cx,cz);
            knots.clear();
            knots.push_back(0.);
            for(double d:{cx,cz})for(unsigned i=0;i<n;++i){
                double r=(i+.5)*h/d;
                if(r>=end)break;
                knots.push_back(r);
            }
            std::sort(knots.begin(),knots.end());
            auto profile=[&](double r){
                Axis x(r*cx,h,n),z(r*cz,h,n);
                auto line=[&](unsigned k,bool level){
                    auto cell=[&](unsigned i){return level?column[i+n*k]:v[idx(i,0,k)].w;};
                    return (1-x.t)*cell(x.lo)+x.t*cell(x.hi);
                };
                auto value=[&](bool level){
                    return (1-z.t)*line(z.lo,level)+z.t*line(z.hi,level);
                };
                double bed=value(false);
                return std::array<double,4>{bed,bed,bed,value(true)};
            };
            double last=end,hit[4]={-1,-1,-1,-1};
            constexpr double threshold[]={.1,.5,.9,.001};
            auto right=profile(end);
            for(unsigned k=0;k<4;++k)if(right[k]>=threshold[k])hit[k]=end;
            for(auto i=knots.rbegin();i!=knots.rend();++i){
                if(hit[0]>=0&&hit[1]>=0&&hit[2]>=0&&hit[3]>=0)break;
                double r=*i;
                auto left=profile(r),middle=profile(.5*(last+r));
                for(unsigned k=0;k<4;++k){
                    if(hit[k]>=0)continue;
                    double a=lastWet(left[k],middle[k],right[k],threshold[k]);
                    if(a>=0)hit[k]=r+(last-r)*a;
                }
                last=r;right=left;
            }
            if(hit[1]>=0)++rays50;
            for(unsigned k=0;k<4;++k)front[k]+=std::max(0.,hit[k])/rays;
            lo=std::min(lo,std::max(0.,hit[1]));hi=std::max(hi,hit[1]);
        }
        spread=hi-lo;
    }
    std::array<double,3> velocity(unsigned i,unsigned x,unsigned y,unsigned z)const{
        return {.5*(double(v[i].x)+(x?v[i-1].x:0.)),
                .5*(double(v[i].y)+(y?v[i-n].y:0.)),
                .5*(double(v[i].z)+(z?v[i-n*m].z:0.))};
    }
    Probe sample(double px,double py,double pz)const{
        Axis x(px,h,n),y(py,h,m),z(pz,h,n);
        Probe r;
        double f=0;
        std::array<double,3> u{};
        // Interpolate only the nonhydrostatic part vertically. Integrate
        // the piecewise constant density all the way to the actual probe.
        for(unsigned k=0;k<4;++k){
            unsigned a=(k&1)?x.hi:x.lo,b=(k&2)?z.hi:z.lo;
            double w=((k&1)?x.t:1-x.t)*((k&2)?z.t:1-z.t),head=0;
            for(unsigned j=m;j-->0;){
                unsigned i=idx(a,j,b);
                double alpha=v[i].w,dp=h*g*density(alpha);
                r.level+=w*h*alpha;
                double above=std::clamp(j+1.-py/h,0.,1.);
                r.hydro+=w*dp*above;
                // Keep alpha and the nonhydrostatic term fixed. The two
                // extreme vertical arrangements fill from below and above.
                double gasPart=air*above;
                r.lower+=w*h*g*(gasPart+(rho-air)*std::max(0.,alpha+above-1));
                r.upper+=w*h*g*(gasPart+(rho-air)*std::min(alpha,above));
                double wt=w*((j==y.lo?1-y.t:0)+(j==y.hi?y.t:0));
                if(wt){
                    r.extra+=wt*(pressure(i,j)-head-.5*dp);
                    auto uc=velocity(i,a,j,b);
                    for(unsigned t=0;t<3;++t)u[t]+=wt*uc[t];
                    f+=wt*alpha;
                }
                head+=dp;
            }
        }
        for(double a:u)r.dynamic+=.5*density(f)*a*a;
        return r;
    }
    Wall wall()const{
        Wall r;
        r.profile.assign(m,0);
        for(unsigned z=0;z<n;++z){
            double head=0;
            for(unsigned y=m;y-->0;){
                unsigned i=idx(n-1,y,z);
                double dp=g*h*density(v[i].w),q=pressure(i,y);
                r.profile[y]+=q/n;
                r.force+=h*h*q;
                r.hydro+=h*h*(head+.5*dp);
                double midpoint=h*h*h*(y+.5)*q;
                r.moment+=midpoint;
                double alpha=v[i].w;
                double swing=.5*g*h*h*h*(rho-air)*alpha*(1-alpha);
                r.reorder+=swing;
                // The hydrostatic pressure is linear for uniform density.
                // Integrating y*p(y) exactly removes a midpoint bias even
                // in a pure liquid cell. Keep nonhydrostatic pressure fixed.
                double mixed=midpoint-h*h*h*dp/12;
                r.mixedMoment+=mixed;
                r.lowerMoment+=mixed-h*swing*(y+(1+alpha)/3);
                r.upperMoment+=mixed+h*swing*(y+(2-alpha)/3);
                head+=dp;
            }
        }
        return r;
    }
    // Bound the error in the x+ wall force from the *last* inexact
    // pressure projection only. Use the actual stored provisional velocity
    // and face weights, not the rounded projected velocities. See docs/water.md.
    Projection projection(const Tank& tank)const{
        auto star=static_cast<const float4*>(tank.star().contents);
        auto weights=static_cast<const float4*>(tank.masks().contents);
        struct Cell {
            double value,terms;
            double upper2()const {
                double upper=std::abs(value)+64*std::numeric_limits<double>::epsilon()*terms;
                return upper*upper;
            }
        };
        // Stream one x-row at a time. Residual components left after the
        // first two sweeps are replicated along x and then both x and z.
        std::vector<Cell> line(n),rows(n*m),planes(m);
        std::vector<double> invX(n),invZ(n*m),invY(m);
        double energy=0,s2=0,current2=0,moment2=0,wmin=std::numeric_limits<double>::infinity();
        auto sweep=[&](const Cell* values,const double* inv,unsigned count,double mean){
            double flux=0,left2=0;
            for(unsigned j=0;j<count;++j){
                double before=flux;
                Cell d=values[j];
                flux=j+1==count ? 0 : before+d.value-mean;
                energy+=flux*flux*inv[j];
                // Enclose the remaining defect for *stored* face currents.
                // Neither a rounded mean nor its prefix sum has to be exact.
                d.value+=before-flux-mean;
                d.terms+=std::abs(before)+std::abs(flux)+std::abs(mean);
                left2+=d.upper2();
            }
            return left2;
        };
        unsigned stride[3]={1,n,n*m},size[3]={n,m,n};
        double x2=0,z2=0;
        for(unsigned z=0;z<n;++z)for(unsigned y=0;y<m;++y){
            unsigned j=y*n+z;
            double sum=0;
            for(unsigned x=0;x<n;++x){
                unsigned i=idx(x,y,z),pos[3]={x,y,z};
                double r=0,terms=0,qi=p[i].x;
                auto edge=[&](unsigned face,unsigned other,unsigned k,double sign){
                    double w=weights[face][k],u=star[face][k],qj=p[other].x;
                    r+=sign*u+w*(qi-qj);
                    terms+=std::abs(u)+w*(std::abs(qi)+std::abs(qj));
                };
                for(unsigned k=0;k<3;++k){
                    if(pos[k]+1<size[k]){
                        double w=weights[i][k];
                        if(!(w>0&&std::isfinite(w)))throw std::runtime_error("Invalid MAC weight");
                        wmin=std::min(wmin,w);
                        edge(i,i+stride[k],k,1);
                    }else if(star[i][k]!=0||v[i][k]!=0)throw std::runtime_error("Boundary leak");
                    if(pos[k])edge(i-stride[k],i-stride[k],k,-1);
                }
                line[x]={r,terms};
                sum+=r;
                s2+=line[x].upper2();
                // Explicit currents for wall force and bottom-edge moment,
                // each with its own lid coefficient in the divergence.
                if(x+1<n){
                    invX[x]=1./weights[i].x;
                    double j2=(x+1)*(x+1)*invX[x];
                    current2+=j2;
                    moment2+=(y+.5)*(y+.5)*j2;
                }
                if(y+1<m){
                    double inv=1./weights[i].y;
                    double j2=(y+1)*(y+1)*inv;
                    current2+=j2;
                    moment2+=.25*(y+1)*(y+1)*j2;
                    invY[y]+=inv;
                }
                if(z+1<n)invZ[j]+=1./weights[i].z;
            }
            rows[j]={sum/n,std::abs(sum/n)};
            x2+=sweep(line.data(),invX.data(),n,rows[j].value);
        }
        for(unsigned y=0;y<m;++y){
            double sum=0;
            for(unsigned z=0;z<n;++z)sum+=rows[y*n+z].value;
            planes[y]={sum/n,std::abs(sum/n)};
            z2+=sweep(rows.data()+y*n,invZ.data()+y*n,n,planes[y].value);
        }
        double y2=sweep(planes.data(),invY.data(),m,0.);
        if(!std::isfinite(s2+current2+moment2+energy+x2+y2+z2))throw std::runtime_error("Invalid projection residual");
        // Sequential binary64 reductions contain at most 3*192^3/4 terms.
        auto norm=[](double sum){return std::sqrt(sum)*(1.+1.e-8);};
        double factor=scale*h*h*norm(current2)/n*(1.+1.e-12);
        double cP=n/std::sqrt(8*wmin),coarse=cP*norm(s2);
        double fine=norm(energy)+cP*(norm(x2)+norm(n*z2)+n*norm(y2));
        double error=std::min(coarse,fine);
        double momentFactor=scale*h*h*h*norm(moment2)/n*(1.+1.e-12);
        return {norm(s2),wmin,factor*error,factor*coarse,2*scale*error/std::sqrt(wmin)*(1.+1.e-12),
                momentFactor*error};
    }
    // Write field-major (9,z,y,x) to a private staging file for NumPy.
    // Coarse movie cells are volume averages of the individual quantities.
    void snapshot(const std::string& path,unsigned stride)const{
        unsigned nx=n/stride,ny=m/stride,total=nx*ny*nx;
        std::vector<double> sums(9*total);
        for(unsigned z=0;z<n;++z)for(unsigned x=0;x<n;++x){
            double head=0;
            for(unsigned y=m;y-->0;){
                unsigned i=idx(x,y,z),j=x/stride+nx*(y/stride+ny*(z/stride));
                double a=v[i].w,d=density(a),dp=g*h*d,ph=head+.5*dp,q=pressure(i,y);
                auto u=velocity(i,x,y,z);
                double speed2=u[0]*u[0]+u[1]*u[1]+u[2]*u[2];
                double field[]={a,q,ph,q-ph,.5*d*speed2,std::sqrt(speed2),u[0],u[1],u[2]};
                for(unsigned k=0;k<9;++k)sums[j+total*k]+=field[k];
                head+=dp;
            }
        }
        std::vector<float> data(total);
        std::ofstream f(path,std::ios::binary);
        f.exceptions(std::ios::failbit|std::ios::badbit);
        for(unsigned k=0;k<9;++k){
            for(unsigned j=0;j<total;++j)data[j]=float(sums[j+total*k]/(stride*stride*stride));
            f.write(reinterpret_cast<const char*>(data.data()),sizeof(float)*data.size());
        }
        f.close();
    }
};
}
