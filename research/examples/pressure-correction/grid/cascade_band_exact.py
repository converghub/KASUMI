"""Independent rational replay of a small Cartesian pressure certificate.

All finite binary64 inputs are read as exact Fractions. This file neither uses
a Fourier operator nor builds a Schur system. Replay mode needs no compiler.
"""
import argparse
import csv
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path
import numpy as np
from cascade_band import EPS,Solver,problem,check,require,compile_lib
from cascade_band_integer import Certificate,compile_integer,report,sqrt_up
from cascade_band_work import compile_work,exact_work,trial_work,interval


def edges(shape):
    n,y,z=shape
    ids=np.arange(n*y*z).reshape(shape)
    for i,j,k in product(range(n),range(y),range(z)):
        loc=[i,j,k]
        a=int(ids[i,j,k])
        for axis in range(3):
            if axis==0 and i+1==n:
                continue
            neighbor=loc.copy()
            neighbor[axis]=(neighbor[axis]+1)%shape[axis]
            b=int(ids[tuple(neighbor)])
            yield axis*n*y*z+a,a,b


def fractions(x):
    return [Q(float(q)) for q in x.ravel()]


def solve_reference(shape,data):
    """Sparse symmetric rational elimination. Fix the last cell if Neumann."""
    rho,s,u=map(fractions,data)
    n=len(s)
    size=n-int(not any(s))
    row=[{i:s[i]} for i in range(size)]
    load=[Q(0)]*n
    for k,i,j in edges(shape):
        w=2/(rho[i]+rho[j])
        load[i]-=u[k]
        load[j]+=u[k]
        if i<size:
            row[i][i]+=w
        if j<size:
            row[j][j]+=w
        a,b=sorted((i,j))
        if b<size:
            row[a][b]=row[a].get(b,Q(0))-w
    for k,r in enumerate(row):
        diag=r[k]
        require(diag>0)
        ks=sorted(i for i in r if i>k and r[i])
        for m,i in enumerate(ks):
            q=r[i]/diag
            load[i]-=q*load[k]
            for j in ks[m:]:
                row[i][j]=row[i].get(j,Q(0))-q*r[j]
    p=[Q(0)]*n
    for k in reversed(range(size)):
        p[k]=(load[k]-sum(v*p[i] for i,v in row[k].items() if i!=k))/row[k][k]
    f=list(u)
    defect=[-a*b for a,b in zip(s,p)]
    for k,i,j in edges(shape):
        f[k]-=2*(p[j]-p[i])/(rho[i]+rho[j])
        defect[i]-=f[k]
        defect[j]+=f[k]
    require(not any(defect),'exact reference failed')
    return p,f


def unpack(h):
    for lo,hi in h.reshape(-1,2):
        q=int(lo)+(int(hi)<<64)
        yield q-(1<<128 if q>=1<<127 else 0)


def exact(data,p,f,h,bounds,reference,work=None):
    shape=p.shape
    pa,fa=reference
    rho,s,u=map(fractions,data)
    p,f=fractions(p),fractions(f)
    scale=int(bounds['scale'])
    unit=1<<scale
    n=int(bounds['denominator'])*unit
    h=[Q(j,n) for j in unpack(h)]
    require(len(h)==len(f)==len(u)==len(fa)==3*len(p))
    wall=slice(len(p)-shape[1]*shape[2],len(p))
    require(not any(f[wall]+fa[wall]+u[wall]+h[wall]))
    r=[-a*b for a,b in zip(s,p)]
    bh=[Q(0)]*len(p)
    d2=h2=balance2=face=flux2=primal2=dual2=Q(0)
    u2=f2=star2=grad_half=load=Q(0)
    for k,i,j in edges(shape):
        w=2/(rho[i]+rho[j])
        r[i]-=f[k]
        r[j]+=f[k]
        bh[i]-=h[k]
        bh[j]+=h[k]
        u2+=u[k]**2/w
        f2+=f[k]**2/w
        star2+=fa[k]**2/w
        grad_half+=w*(p[j]-p[i])**2/2
        load+=u[k]*(p[j]-p[i])
        d=f[k]-u[k]+w*(p[j]-p[i])
        d2+=d*d/w
        h2+=h[k]*h[k]/w
        face=max(face,abs(d))
        balance2+=(d-h[k])**2/w
        flux2+=(f[k]-fa[k])**2/w
        primal2+=w*((p[j]-pa[j])-(p[i]-pa[i]))**2
        dual2+=(f[k]-h[k]-fa[k])**2/w
    quant=[int(a*b*unit) for a,b in zip(s,p)]
    num=sum(bool(v) for v in s)
    mean=Q(sum(quant),max(1,num))
    clipped=sum(a*b*unit!=q for a,b,q in zip(s,p,quant))
    require(num==bounds['positive'] and clipped==bounds['clipped'])
    t2=Q(0)
    for i,a in enumerate(s):
        q=r[i]-bh[i]
        if not a:
            require(q==0,'zero storage row',i)
            continue
        t=q/a
        if bounds['reaction']:
            require(bh[i]==0 and a*t==r[i],'reaction row',i)
        else:
            require(a*(p[i]+t)*unit==quant[i]-mean,'row',i)
        t2+=a*t*t
        primal2+=a*(p[i]-pa[i])**2
        dual2+=a*(p[i]+t-pa[i])**2
    require(primal2+dual2==balance2+t2,'hypercircle')
    for key,w in [('balance2',balance2),('d2',d2),('h2',h2),('t2',t2),
                  ('energy2',primal2),('defect',max(map(abs,r))),('constitutive',face)]:
        require(0<=w<=bounds[key],'excess',key)
    ret=report(bounds)
    require(Q(ret['pressure_energy_upper'])**2>=primal2)
    require(Q(ret['stored_flux_upper'])**2>=flux2)
    if work is not None:
        storage=sum(a*b*b for a,b in zip(s,p))/2
        star=(u2-star2-sum(a*b*b for a,b in zip(s,pa)))/2
        require((u2,f2,grad_half,load,storage)==tuple(work[k] for k in
                ('u2','f2','gradient_half','load','storage_half')),'signed reductions')
        require(star-work['primal']==primal2/2,'variational equality')
        require(work['stored']-star==work['rounding']-primal2/2,'composition')
        detail=interval(work,bounds)
        require(Q(detail['pressure_gap_lower'])<=primal2/2<=Q(detail['pressure_gap_upper']))
        require(Q(detail['signed_error_lower'])<=work['stored']-star<=Q(detail['signed_error_upper']))
        require(Q(detail['exact_stage_lower'])<=star<=Q(detail['exact_stage_upper']))
        require(abs(f2-star2)/2<=Q(detail['kinetic_error_upper']))
        ret.update(detail)
    return dict(exact_pressure_rounded_up=sqrt_up(primal2),
                exact_flux_rounded_up=sqrt_up(flux2),**ret)


def save(file,data,p,f,h,bounds):
    text=json.dumps({k:str(v) for k,v in bounds.items()},sort_keys=True)
    np.savez_compressed(file,rho=data[0],storage=data[1],u=data[2],p=p,f=f,h=h,bounds=text)


def replay(file):
    with np.load(file,allow_pickle=False) as z:
        data=z['rho'],z['storage'],z['u']
        bounds={k:Q(v) for k,v in json.loads(str(z['bounds'])).items()}
        require(all(bounds[k].denominator==1 for k in ('positive','clipped','denominator','scale')))
        ref=solve_reference(z['p'].shape,data)
        return exact(data,z['p'],z['f'],z['h'],bounds,ref)


def must_fail(name,fn):
    try:
        fn()
    except (ValueError,ArithmeticError) as e:
        return name,str(e)
    raise AssertionError(('accepted improper input',name))


def attacks(integers,shape,c,obj,data):
    out=[]
    cert=Certificate(integers,shape,c)
    p,f=obj.p,obj.f
    cert.generate(data,p,f)
    cert.verify(data,p,f)
    def fail(name):
        out.append(must_fail(name,lambda:cert.verify(data,p,f)))
    cert.h[0,0,0,0,0]^=np.uint64(1)
    fail('single-bit witness')
    cert.h[0,0,0,0,0]^=np.uint64(1)
    for a,idx,x,name in [(f,(0,-1,0,0),1.,'right wall'),
                         (data[0],(1,1,1),20.,'unlisted density'),
                         (data[1],(1,1,1),-.5,'negative mass'),
                         (f,(1,0,0,0),np.nan,'NaN face'),
                         (f,(1,0,0,0),2.**-110,'inexact lift'),
                         (p,(0,0,0),2.**94,'scale overflow'),
                         (f,(2,1,0,0),2.**30,'checked product overflow')]:
        old=a[idx]
        a[idx]=x
        fail(name)
        a[idx]=old
    cert.verify(data,p,f)
    # A finite change to u need not change B f. The constitutive
    # bound must nevertheless detect it.
    a=data[2]
    old=a[0,1,0,0]
    a[0,1,0,0]+=1.
    _,wide=cert.verify(data,p,f)
    require(wide['constitutive']>Q(9,10) and wide['energy2']>Q(1,2))
    a[0,1,0,0]=old
    out.append(('changed face load','constitutive norm widened'))
    return out


def extreme_products(lib):
    """Cancellation, signed zero, subnormals and products outside FP64."""
    shape=(4,4,4)
    rho=np.resize(np.array([1.,1000.,2700.]),shape)
    s=np.zeros(shape)
    points=np.array([np.nextafter(0.,1.),-0.,1.,-1.,2.**910,-2.**910,
                     np.finfo(float).max,-np.finfo(float).tiny])
    p=np.resize(points,shape)
    u=np.resize(np.roll(points,3),(3,*shape))
    f=np.resize(np.roll(points,5),(3,*shape))
    u[0,-1]=0.
    f[0,-1]=0.
    work=exact_work(lib,(rho,s,u),p,f,2700,1000)
    r,a,b,v=map(fractions,(rho,u,f,p))
    exact=[Q(0)]*4
    for k,i,j in edges(shape):
        w=2/(r[i]+r[j])
        exact[0]+=a[k]**2/w
        exact[1]+=b[k]**2/w
        exact[2]+=w*(v[j]-v[i])**2/2
        exact[3]+=a[k]*(v[j]-v[i])
    require(exact==[work[k] for k in ('u2','f2','gradient_half','load')],'wide exact sums')


def run(dest,lib,integers):
    sums=compile_work(dest)
    extreme_products(sums)
    print('exact wide sums through max binary64 and subnormal OK',flush=True)
    rows=[]
    guards=[]
    for name,shape,w,c,s in [('gauge',(6,4,4),4,1000,0.),
                             ('positive',(6,4,4),4,1000,.125),
                             ('tiny',(6,4,4),4,1000,1.e-16),
                             ('localized',(6,4,4),4,1000,0.),
                             ('layers',(8,4,4),4,1000,.125),
                             ('three',(8,4,4),6,2700,1.e-6)]:
        data=problem(shape,w,c,s,step=1,mode='three' if name=='three' else 'wave')
        middle=1000 if name=='three' else 1
        layers=None
        if name=='localized':
            data[1][2,0,0]=.25
            data[1][3,1,1]=1.e-4
        if name=='layers':
            layers=(np.array([1000.,1,1,1,1000,1000,1,1000]),
                    np.array([.0,.25,.125,.125,.125,.125,.0625,.375]))
            for a,q in zip(data,layers):
                a[:2]=q[:2,None,None]
                a[-2:]=q[-2:,None,None]
        solver=Solver(lib,shape,w,c,s,'strip_dc',layers=layers)
        info=solver.solve(data)
        require(info['code']==0,name,info)
        p,f=solver.p,solver.f
        check(data,p,f)
        ref=solve_reference(shape,data)
        work=exact_work(sums,data,p,f,c,middle)
        work['trial']=trial_work(sums,data,p,f,c,middle)
        lifts=('tree','spread','support')+(('reaction',) if np.all(data[1]>0) else ())
        for lift in lifts:
            obj=Certificate(integers,shape,c,mode='spread' if lift=='support' else lift,middle=middle)
            seed=solver.seed() if lift=='support' else None
            obj.generate(data,p,f,seed)
            _,bounds=obj.verify(data,p,f)
            detail=exact(data,p,f,obj.h,bounds,ref,work)
            require(bounds['defect']<=Q(EPS))
            rows.append(dict(case=name,method='strip_dc',lift=lift,n=p.size,**detail))
            if lift=='support':
                save(dest/(name+'.npz'),data,p,f,obj.h,bounds)
        if name=='positive':
            guards+=attacks(integers,shape,c,solver,data)
            old=p[2,1,1]
            p[2,1,1]+=1.
            obj.generate(data,p,f)
            _,wide=obj.verify(data,p,f)
            exact(data,p,f,obj.h,wide,ref,exact_work(sums,data,p,f,c,middle))
            require(wide['energy2']>Q(1,10))
            p[2,1,1]=old
            guards.append(('changed pressure','exact energy enclosure widened'))
    with (dest/'exact.csv').open('w',newline='') as f:
        writer=csv.DictWriter(f,fieldnames=rows[0])
        writer.writeheader()
        writer.writerows(rows)
    with (dest/'integer_controls.csv').open('w',newline='') as f:
        csv.writer(f).writerows([('input','expected_response'),*guards])
    print('rational exact solves and hypercircle',len(rows),'controls',len(guards),flush=True)


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('dest',type=Path)
    ap.add_argument('--replay',action='store_true')
    args=ap.parse_args()
    if args.replay:
        for case in ('gauge','positive','tiny','localized','layers','three'):
            file=args.dest/(case+'.npz')
            print(file,replay(file)['pressure_energy_upper'])
    else:
        run(args.dest,compile_lib(args.dest),compile_integer(args.dest))
