"""Independent rational solutions, wide products and rejection controls."""
import argparse
import csv
from fractions import Fraction as Q
from pathlib import Path
import numpy as np
from cascade_band import EPS,CAP,compile_lib,problem,require,Solver,check
from cascade_band_integer import Certificate
from cascade_band_exact import (solve_reference,exact,save,replay,fractions,edges,must_fail,unpack)
from cascade_adaptive import (FastCertificate,PressureStep,accept,compile_adaptive,signed_report,blend_report,
                              inspect,choose,coarsens)


def table(file,rows):
    with file.open('w',newline='') as f:
        writer=csv.DictWriter(f,fieldnames=tuple(rows[0]))
        writer.writeheader()
        writer.writerows(rows)


def exact_work(data,p,f,work,ref=None):
    """Direct rational functionals, independent of the signed proxy and bins."""
    shape=p.shape
    rho,s,u=map(fractions,data)
    p,f=map(fractions,(p,f))
    linear=d2=rounding=Q(0)
    for k,i,j in edges(shape):
        w=2/(rho[i]+rho[j])
        g=p[j]-p[i]
        d=f[k]-u[k]+w*g
        linear-=f[k]*d/w
        d2+=d*d/w
        rounding+=((u[k]-w*g)**2-f[k]**2)/(2*w)
    require(linear==work['linear'] and linear+d2/2==rounding and
            linear<=rounding<=work['rounding_upper'],'signed linear term')
    if ref is None:
        return
    star,faces=ref
    gap=sum(a*(x-y)**2 for x,y,a in zip(p,star,s))/2
    signed=sum(a*(y*y-x*x) for x,y,a in zip(p,star,s))/2
    for k,i,j in edges(shape):
        w=2/(rho[i]+rho[j])
        gap+=w*((p[j]-p[i])-(star[j]-star[i]))**2/2
        signed+=(faces[k]**2-f[k]**2)/(2*w)
    require(signed==rounding-gap,'stored versus exact work')
    require(0<=work['gap_lower']<=gap<=work['gap_upper'],'pressure gap bound')
    require(work['lo']<=signed<=work['hi'],'signed work interval')
    r=signed_report(work)
    require(Q(r['signed_error_lower'])<=signed<=Q(r['signed_error_upper']))
    require(r['sign']=='undetermined' or (r['sign']=='positive' and signed>0)
            or (r['sign']=='negative' and signed<0))


def exact_blend(data,p,f,proof,bounds,ref):
    """Recompute both dual fields for the selected rational beta."""
    shape=p.shape
    s0,f0=ref
    rho,s,u=map(fractions,data)
    p,f=map(fractions,(p,f))
    denom=bounds['denominator']<<bounds['scale']
    blend=proof.blend
    beta=blend['beta']
    require(0<=beta<=1 and blend['energy2']<=bounds['energy2'])
    if beta:
        require(all(s) and not bounds['reaction'])
    original=[Q(x,denom) for x in unpack(proof.h)]
    h=[value*(1-beta) for value in original]
    r=[-v*q for v,q in zip(s,p)]
    raw=r.copy()
    bh=[Q(0)]*len(p)
    h2=d2=Q(0)
    primal=dual=bal=flux=Q(0)
    for k,i,j in edges(shape):
        w=2/(rho[i]+rho[j])
        r[i]-=f[k]-h[k]
        r[j]+=f[k]-h[k]
        raw[i]-=f[k]
        raw[j]+=f[k]
        bh[i]-=original[k]
        bh[j]+=original[k]
        h2+=original[k]**2/w
        d2+=(f[k]-u[k]+w*(p[j]-p[i]))**2/w
        primal+=w*(p[j]-p[i]-s0[j]+s0[i])**2
        dual+=(f[k]-h[k]-f0[k])**2/w
        bal+=(f[k]-h[k]-u[k]+w*(p[j]-p[i]))**2/w
        flux+=(f[k]-f0[k])**2/w
    for i,v in enumerate(s):
        if not v:
            require(not r[i])
            continue
        primal+=v*(p[i]-s0[i])**2
        dual+=v*(p[i]+r[i]/v-s0[i])**2
        bal+=r[i]**2/v
    require(primal+dual==bal<=blend['energy2'],'blended hypercircle')
    if blend['endpoint2'] is not None:
        require(all(s))
        endpoint=d2+sum(v*v/a for v,a in zip(raw,s))
        separation=h2+sum(v*v/a for v,a in zip(bh,s))
        require(blend['separation2']<=separation and endpoint<=blend['endpoint2'])
        require(blend['energy2']<=min(bounds['energy2'],blend['endpoint2']))
    require(Q(blend_report(blend)['blended_flux_upper'])**2>=flux)


def rational(dest,lib,ints):
    records=[]
    for name,mode,shape,width,C,sigma in (
            ('zero','wave',(6,4,4),4,1000,0.),
            ('small','wave',(6,4,4),4,1000,1.e-16),
            ('label3','three',(8,4,4),6,2700,1.e-6),
            ('point','wave',(6,4,4),4,1000,0.),
            ('bands','wave',(6,4,4),4,40,.125),
            ('continuous','diffuse',(6,4,4),4,80,.25)):
        data=problem(shape,width,C,sigma,step=1,mode=mode)
        rho,s,_=data
        if name=='point':
            s[2,2,1]=.125
            s[3,1,0]=2.**-33
        layers=None
        if name=='bands':
            layers=np.array([.625,1.,1.,40.,40.,37.125]),np.array([.25,.125,.125,.125,.125,.0625])
            for field,exterior in zip(data,layers):
                field[0]=exterior[0]
                field[-1]=exterior[-1]
            rho[2,1:3,1:3]=10.125
            s[2,1:3,1:3]=.09375
        obj=Solver(lib,shape,width,C,sigma,'strip_dc',layers=layers)
        info=obj.solve(data)
        require(info['code']==0,name,info)
        check(data,obj.p,obj.f)
        ref=solve_reference(shape,data)
        middle=inspect(ints,shape,1,width,C,sigma,rho,s).middle
        modes=('tree','spread','support')+(('reaction',) if np.all(s>0) else ())
        for lift in modes:
            m='spread' if lift=='support' else lift
            seed=obj.seed() if lift=='support' else None
            proof=FastCertificate(ints,shape,C,middle=middle,mode=m,workers=3)
            proof.generate(data,obj.p,obj.f,seed)
            # New workspace, no seed or solver state at replay.
            copy=FastCertificate(ints,shape,C,middle=middle,mode=m,workers=2)
            copy.h[:]=proof.h
            _,bounds=copy.verify(data,obj.p,obj.f)
            accept(bounds)
            _,same=proof.verify(data,obj.p,obj.f)
            require(same==bounds and proof.work==copy.work and proof.blend==copy.blend)
            if middle:
                scalar=Certificate(ints,shape,C,middle=middle,mode=m)
                scalar.generate(data,obj.p,obj.f,seed)
                _,old=scalar.verify(data,obj.p,obj.f)
                require(bounds==old and np.array_equal(proof.h,scalar.h) and
                        np.array_equal(proof.log,scalar.log),'legacy scalar mismatch')
            detail=exact(data,obj.p,obj.f,proof.h,bounds,ref)
            exact_work(data,obj.p,obj.f,copy.work,ref)
            exact_blend(data,obj.p,obj.f,copy,bounds,ref)
            records.append(dict(case=name,mode=lift,integer_labels=int(bool(middle)),**detail,
                                **signed_report(copy.work),**blend_report(copy.blend)))
            if lift=='support':
                file=dest/(name+'.npz')
                save(file,data,obj.p,obj.f,proof.h,bounds)
                require(replay(file)==detail,'standalone replay')
            copy.close()
            proof.close()
        obj.close()
        print(name,'exact rational solution, signed error and replay checked',flush=True)
    table(dest/'rational.csv',records)
    return len(records)


def wide(ints):
    # Deliberately inaccurate stored fields. Their exact arithmetic must
    # enclose the error even when there is no chance of passing the solver.
    rng=np.random.default_rng(645702)
    count=0
    for shape in ((3,3,4),(4,5,6),(5,4,4)):
        n=np.prod(shape)
        for exponent in (-18,0,16,27):
            for scale in (.625,1.e6,1.e11):
                rho=rng.uniform(scale,1.25*scale,shape)
                s=rng.uniform(1.e-10,1.e-9,shape)
                u=rng.uniform(-1.,1.,(3,*shape))*2.**exponent
                f=rng.uniform(-1.,1.,(3,*shape))*2.**exponent
                p=rng.uniform(-1.,1.,shape)*2.**exponent
                u[0,-1]=0.
                f[0,-1]=0.
                cert=FastCertificate(ints,shape,1,mode='reaction',middle=0,workers=3)
                data=(rho,s,u)
                cert.generate(data,p,f)
                _,bounds=cert.verify(data,p,f)
                exact_work(data,p,f,cert.work)
                require(bounds['positive']==n and bounds['h2']==0)
                must_fail('inaccurate reaction',lambda:accept(bounds))
                cert.close()
                count+=1
    print('exact signed products, including non-bipartite grids and large values',count,flush=True)
    return count


def controls(dest,lib,ints):
    shape=(8,4,8)
    data=problem(shape,4,1000,.125)
    rho,s,u=data
    obj=Solver(lib,shape,4,1000,.125,'strip_dc')
    require(obj.solve(data)['code']==0)
    p,f=obj.p,obj.f
    out=[]
    def reject(name,fn):
        key,response=must_fail(name,fn)
        out.append(dict(name=key,response=response))
    for middle in (1,0):
        prefix='labels' if middle else 'continuous'
        v=FastCertificate(ints,shape,1000,middle=middle,workers=4)
        v.generate(data,p,f,obj.seed())
        def verify():
            _,bounds=v.verify(data,p,f)
            accept(bounds)
            return bounds
        initial=verify()
        for axis in range(3):
            for limb in (0,1):
                index=(axis,1,2,3,limb)
                v.h[index]^=np.uint64(1)
                reject(f'{prefix} witness {axis}:{limb}',verify)
                v.h[index]^=np.uint64(1)
        for arr,index,value,name in (
                (v.h,(0,-1,0,1,0),1,'wall witness'),
                (f,(0,-1,2,1),.25,'wall flux'),
                (u,(0,-1,2,2),.125,'wall prediction'),
                (rho,(3,1,1),1.5,'changed density'),
                (rho,(3,1,1),2.**-20,'density below scale'),
                (rho,(2,1,0),np.nan,'nonfinite coefficient'),
                (s,(2,1,0),-1.,'negative storage'),
                (s,(2,1,0),np.inf,'storage infinity'),
                (u,(1,0,1,0),np.nan,'nonfinite prediction'),
                (p,(3,1,1),np.inf,'nonfinite pressure'),
                (p,(1,1,1),2.**36,'scale overflow'),
                (f,(1,0,1,0),2.**-110,'inexact lift'),
                (u,(1,1,1,1),u[1,1,1,1]+1.,'changed physical load'),
                (f,(2,0,0,0),2.**30,'large flux'),
                (f,(2,0,0,1),np.nan,'nonfinite flux')):
            old=arr[index]
            arr[index]=value
            reject(prefix+' '+name,verify)
            arr[index]=old
        require(initial==verify(),'poisoned verifier state')
        # A circulation leaves all balance rows invariant. It is a valid
        # alternative proof, and must not inherit the old numerical bound.
        original=v.h.copy()
        v.h[1,1,:,2,1]+=np.uint64(1<<20)
        alternate=verify()
        require(alternate['energy2']>initial['energy2'],'cycle must widen this bound')
        v.h[:]=original
        v.close()
        reject(prefix+' closed verifier',verify)
    scalar=FastCertificate(ints,shape,1000,mode='reaction')
    scalar.generate(data,p,f)
    scalar.h[1,2,2,2,1]=7
    reject('nonzero reaction witness',lambda:scalar.verify(data,p,f))
    spread=FastCertificate(ints,shape,1000)
    for label,slot in [('wall',p.size-1),('outside',3*p.size)]:
        seed=(np.array([slot],np.uint32),np.array([0.]))
        reject(label+' predictor',lambda:spread.generate(data,p,f,seed))
    bad=PressureStep(lib,ints,shape,4,1000,.125)
    reject('increased iteration budget',lambda:bad.solve(data,cap=CAP+1))
    reject('weaker tolerance',lambda:bad.solve(data,eps=10*EPS))
    reject('first-iteration nonconvergence',lambda:bad.solve(data,cap=1))
    require(bad.last['its']==1 and bad.last['code']==1 and len(bad.plans)==1,'retry hidden')
    rho[0,0,0]=4.
    reject('changed exterior',lambda:bad.solve(data))
    rho[0,0,0]=1.
    require(bad.solve(data)[3]['code']==0,'recovery after invalid input')
    zero=tuple(np.copy(v) for v in data)
    zero[2].fill(0.)
    _,proof,_,log=bad.solve(zero)
    require(log['sign']=='undetermined' and proof.work['lo']==proof.work['hi']==0)
    bad.close()
    # An odd, irreducible MG extent must not require a failed attempt.
    require(not coarsens(25,8,8) and coarsens(24,8,8))
    dim=(31,8,8)
    a,b,_=problem(dim,23,1000,.125,mode='rough')
    features=inspect(ints,dim,4,23,1000,.125,a,b)
    require(choose(dim,23,features) in ('strip_dc','strip_lift'))
    table(dest/'controls.csv',out)
    return len(out)


def run(dest):
    dest.mkdir(exist_ok=True,parents=True)
    lib=compile_lib(dest)
    ints=compile_adaptive(dest)
    r=rational(dest,lib,ints)
    w=wide(ints)
    count=controls(dest,lib,ints)
    print('PASS',r,'rational enclosures,',w,'stress fields,',count,'negative controls',flush=True)


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('dest',type=Path)
    run(ap.parse_args().dest)
