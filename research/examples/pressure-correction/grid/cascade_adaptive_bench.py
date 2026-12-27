"""Interleaved pressure, proof and physical-check timings.

Run from the project root with ./python.sh -B. Controls never supply a
solution, statistics or a method to the adaptive path.
"""
import argparse
import csv
from dataclasses import dataclass,asdict
import hashlib
import json
from pathlib import Path
from time import perf_counter_ns
from collections import Counter
import numpy as np
from cascade_band import ROOT,EPS,CAP,compile_lib,require
from cascade_band_bench import CASES,SMOKE,digest,host,source_hashes
from cascade_band_work import exact_work,compile_work
from cascade_adaptive import PressureStep,compile_adaptive,elapsed


@dataclass(frozen=True)
class NewGrid:
    name:str
    shape:tuple
    w:int
    first:int
    contrast:int
    storage:float
    steps:int=3

    def profiles(self):
        return None

    def data(self,step):
        n,y,z=self.shape
        first,after=self.first,self.first+self.w
        C=self.contrast
        # A second family of loads, independent of cascade_band.problem.
        i,j,k=np.indices(self.shape)
        X=(i+.5-first)/self.w
        Y=2*np.pi*(j+.5)/y
        Z=2*np.pi*(k+.5)/z
        t=step*.513
        h=.5+.19*np.sin(Y+t)*np.cos(Z-2*t)+.11*np.cos(Y-Z+t)
        rho=np.where(X<h,1.,float(C))
        s=np.full(self.shape,self.storage,dtype=np.float64)
        interior=(i>first)&(i+1<after)
        mode=self.name
        if mode=='transitions':
            mode=('flat','bubble','flat','moving','bubble')[step]
        if mode=='bubble':
            d=((X-.28)**2+(.11*(Y-np.pi-.47*np.sin(t)))**2+(.1*(Z-np.pi))**2)
            rho[d<.125**2]=C
            rho[((X-.68)**2+(.08*(Y-2))**2+(.12*(Z-3.4))**2)<.134**2]=1.
        elif mode=='oblique':
            rho[np.abs(X-h)<.12]=131.
        elif mode=='checker':
            rho=np.where((i+j+k+step)%2,1.,float(C))
        elif mode=='mist':
            rho=1.+(C-1)/(1.+np.exp(15.*(h-X)))
            s[interior]*=(.2+np.sin(3*Y-Z)[interior]**2)
            s[interior&(k%4==0)]=0.
        elif mode=='point':
            s[first+1,(3*step)%y,(2*step+1)%z]=2.**-42
        elif mode=='flat':
            rho=np.where(i<first+self.w//2,1.,float(C))
        elif mode=='wide':
            rho[(np.sin(6*np.pi*X+Y-2*Z+t)>0)&interior]=55.
        rho[i<=first]=1.
        rho[i>=after-1]=C
        rng=np.random.default_rng(20261227+step)
        u=np.stack((np.cos(Y+Z+t)*np.sin(np.pi*i/n)+.02*X,
                    np.sin(2*Y-3*Z-t)+.18*np.cos(7*X),
                    .39*np.cos(Y+Z+.3*t)+.3*np.sin(3*X+Y)))
        u+=.01*rng.standard_normal(u.shape)
        u[0,-1]=0.
        return rho,s,u


# Not used in choosing the branch or fitting its thresholds.
HOLDOUT=(
    NewGrid('bubble',(23,16,32),9,2,2700,0.),
    NewGrid('oblique',(21,32,16),7,11,1370,3.e-6),
    NewGrid('checker',(24,16,32),12,5,8192,.04),
    NewGrid('mist',(26,16,16),9,8,128,5.e-4),
    NewGrid('point',(20,16,32),8,3,250,0.),
    NewGrid('transitions',(28,16,32),8,12,700,0.,5),
    NewGrid('tiny_rect',(27,16,8),11,1,1107,1.e-18),
    NewGrid('wide',(32,16,32),24,4,900,.01)
)
POLICIES={'adaptive':(None,8,False),'one_worker':(None,1,False),'scalar':(None,1,True),
          'mg':('mg',8,False),'strip_mg':('strip_mg',8,False),'strip_dc':('strip_dc',8,False)}


def sources():
    d=source_hashes()
    for name in ('cascade_adaptive.cpp','cascade_adaptive.py','cascade_adaptive_bench.py',
                 'cascade_band_work.py','cascade_band_work.cpp'):
        d[name]=hashlib.sha256((ROOT/name).read_bytes()).hexdigest()
    return d


def prior_rows():
    file=ROOT/'build/band/pressure.csv'
    with file.open() as f:
        return {(r['case'],int(r['frame']),r['method']):r for r in csv.DictReader(f)}


def prior_hash():
    return hashlib.sha256((ROOT/'build/band/pressure.csv').read_bytes()).hexdigest()


def make_step(lib,ints,c,key):
    fixed,workers,scalar=POLICIES[key]
    return PressureStep(lib,ints,c.shape,c.w,c.contrast,c.storage,first=getattr(c,'first',None),
                        layers=c.profiles(),workers=workers,fixed=fixed,scalar_proof=scalar)


def simulate(c,suite,lib,ints,work,prior,stream,rng):
    held=suite=='holdout'
    keys=['adaptive','one_worker']
    if not held:
        if c.mode not in ('layers','diffuse'):
            keys.append('scalar')
        keys+=['mg','strip_mg','strip_dc']
    else:
        keys.append('strip_mg')
    plans={k:make_step(lib,ints,c,k) for k in keys}
    try:
        for step in range(c.steps):
            data=c.data(step)
            inputs=digest(*data)
            stamp=dict(suite=suite,case=c.name,frame=step,nx=c.shape[0],ny=c.shape[1],nz=c.shape[2],
                       first=plans['adaptive'].first,width=c.w,contrast=c.contrast,sigma=c.storage,
                       input_sha256=inputs)
            results={}
            for order,key in enumerate(rng.permutation(keys).tolist()):
                plan=plans[key]
                row=dict(**stamp,policy=key,workers=plan.workers,order=order)
                t=perf_counter_ns()
                try:
                    obj,cert,bounds,times=plan.solve(data)
                    row.update(times,status='ok',error='')
                    row.update(state_sha256=digest(obj.p,obj.f),witness_sha256=digest(cert.h),
                               bins_sha256=digest(cert.log))
                    if not plan.scalar:
                        row['extended_sha256']=digest(cert.var)
                    results[key]=(row,bounds,cert)
                except (ValueError,ArithmeticError) as e:
                    row.update(plan.last)
                    row.update(status='failed',error=repr(e),failed_ms=elapsed(t))
                    results[key]=(row,None,None)
                stream.write(json.dumps(row,allow_nan=False)+'\n')
                stream.flush()
            require(digest(*data)==inputs,'input mutated')
            for key,(row,bounds,cert) in results.items():
                if row['status']!='ok':
                    continue
                reference=prior.get((c.name,step,row['method']))
                if reference is not None:
                    require(reference['input_sha256']==inputs,'changed pressure input')
                    require(reference['status']=='ok' and float(reference['its'])==row['its']
                            and float(reference['defect'])==row['defect'],'legacy numerical drift',row)
                if key in ('one_worker','scalar'):
                    a,b,v=results['adaptive']
                    if a['status']=='ok':
                        require(b==bounds and all(a[k]==row[k] for k in
                                ('method','state_sha256','witness_sha256','bins_sha256')),
                                'differential proof',key,row)
                        if key=='one_worker':
                            require(a['extended_sha256']==row['extended_sha256'] and
                                    v.work==cert.work and v.blend==cert.blend,
                                    'parallel work drift')
            a,b,cert=results['adaptive']
            if a['status']=='ok' and a['middle'] and not held:
                # Outside the timing: independently reassemble the original
                # signed functional from its separate exponent bins.
                obj=plans['adaptive'].plans[a['method']]
                exact=exact_work(work,data,obj.p,obj.f,c.contrast,a['middle'])
                require(cert.work['linear']<=exact['rounding']<=cert.work['rounding_upper'],
                        'signed work contradiction')
            print(c.name,step,' '.join(f"{k}:{r.get('method')}/{r.get('its')}/{r.get('total_ms',0.):.2f}"
                  if r['status']=='ok' else f"{k}:{r['error']}" for k,(r,_,_) in results.items()),flush=True)
    finally:
        for plan in plans.values():
            plan.close()


def tables(dest):
    rows=[json.loads(line) for line in (dest/'pressure.jsonl').read_text().splitlines()]
    fields=tuple(dict.fromkeys(k for row in rows for k in row))
    with (dest/'pressure.csv').open('w',newline='') as f:
        w=csv.DictWriter(f,fields)
        w.writeheader()
        w.writerows(rows)
    for suite in sorted(set(r['suite'] for r in rows)):
        a=[r for r in rows if r['suite']==suite and r['policy']=='adaptive']
        ok=[r for r in a if r['status']=='ok']
        print(suite,len(ok),'of',len(a),'signs',dict(Counter(r['sign'] for r in ok)),
              'iterations',sum(r['its'] for r in ok),'peak',max((r['its'] for r in ok),default=0),
              'plans',sum(r['fresh'] for r in ok),flush=True)
    return rows


def run(dest,smoke):
    dest.mkdir(exist_ok=True,parents=True)
    lib=compile_lib(dest)
    ints=compile_adaptive(dest)
    work=compile_work(dest)
    meta=host(lib,SMOKE if smoke else CASES)
    meta.update(sha256=sources(),pressure_archive=prior_hash(),holdout=[] if smoke else list(map(asdict,HOLDOUT)),
                policies=POLICIES,random_order_seed=59138,physical_checks='C++/integer/NumPy')
    (dest/'configuration.json').write_text(json.dumps(meta,indent=2)+'\n')
    rng=np.random.default_rng(59138)
    prior=prior_rows()
    with (dest/'pressure.jsonl').open('w') as log:
        for c in SMOKE if smoke else CASES:
            simulate(c,'smoke' if smoke else 'original',lib,ints,work,prior,log,rng)
        if not smoke:
            for c in HOLDOUT:
                simulate(c,'holdout',lib,ints,work,prior,log,rng)
    require(meta['sha256']==sources() and meta['pressure_archive']==prior_hash(),'source changed')
    rows=tables(dest)
    failures=[(r['case'],r['frame'],r['policy'],r['error']) for r in rows if r['status']!='ok']
    require(not failures,'timed failures',failures)
    a=[r for r in rows if r['policy']=='adaptive']
    require(sum(r['its'] for r in a)<=CAP,'aggregate iterations')


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('dest',type=Path)
    parser.add_argument('--smoke',action='store_true')
    a=parser.parse_args()
    run(a.dest,a.smoke)
