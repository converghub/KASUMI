"""Single-process, single-thread moving-coefficient pressure benchmark.

Solve timings include the C++ full-grid physical check and field recovery.
Additional NumPy and integer checks are reported separately. Failed attempts
are retained. Each successful run is independently checked before use.
"""
import argparse
from dataclasses import dataclass,asdict
import csv
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
from time import perf_counter_ns,process_time_ns
import numpy as np
import scipy
from cascade_band import (ROOT,EPS,CAP,METHODS,STATS,Solver,problem,check,weights,
                          compile_lib,require)
from cascade_band_integer import Certificate,compile_integer,report
from cascade_band_exact import save

BASE=('full','strip','full_lift','strip_lift','full_dc','strip_dc','mg','strip_mg')
FAST=('full_lift','strip_lift','full_dc','strip_dc','mg','strip_mg')


@dataclass(frozen=True)
class Case:
    name:str
    n:int
    m:int
    w:int
    contrast:int
    storage:float
    mode:str='wave'
    steps:int=5
    methods:tuple=BASE
    proof:bool=False

    @property
    def shape(self):
        return self.n,self.m,self.m

    def profiles(self):
        if self.mode!='layers':
            return None
        x=np.arange(self.n)
        density=np.where(x<self.n/2,1.,float(self.contrast))*(1.+.24*np.sin(.37*x))
        mass=self.storage*(1.+.75*np.cos(.7*x))
        return density,mass

    def data(self,step):
        data=problem(self.shape,self.w,self.contrast,self.storage,step,self.mode)
        if self.mode=='layers':
            a=(self.n-self.w)//2
            for field,profile in zip(data,self.profiles()):
                field[:a]=profile[:a,None,None]
                field[a+self.w:]=profile[a+self.w:,None,None]
            data[1][a+1:a+self.w-1:2]*=.125
        return data


CASES=(
    Case('wave0',96,128,6,1000,0.,steps=7,proof=True),
    Case('wave6',96,128,6,1000,1.e-6,steps=7,proof=True),
    Case('three0',64,128,8,2700,0.,'three',proof=True),
    Case('three6',64,128,8,2700,1.e-6,'three',methods=FAST,proof=True),
    Case('moderate',64,64,8,1000,.01,proof=True),
    Case('broad0',32,64,26,1000,0.),
    Case('broad2',32,64,26,1000,.01),
    Case('uniform',40,32,6,1,0.),
    Case('flat',40,32,6,1000,.01,'flat'),
    Case('ratio10',40,32,6,10,1.e-4),
    Case('ratio10000',40,32,6,10000,0.),
    Case('stiff',40,32,6,10000,1.),
    Case('diffuse',40,32,6,1000,1.e-5,'diffuse'),
    Case('rough',40,32,6,1000,0.,'rough'),
    Case('layered',40,32,6,1000,1.e-4,'layers'),
    Case('tiny',40,32,6,1000,1.e-16,steps=3,methods=METHODS,proof=True),
    Case('balance',40,32,6,1000,.01,steps=3,methods=METHODS,proof=True),
)
SMOKE=(
    Case('smoke',16,8,4,1000,1.e-6,steps=3,methods=METHODS,proof=True),
    Case('small3',16,8,6,2700,0.,'three',steps=3,proof=True),
    Case('smallL',16,8,4,1000,.001,'layers',steps=3),
)


def digest(*arrays):
    h=hashlib.sha256()
    for a in arrays:
        h.update(memoryview(a).cast('B'))
    return h.hexdigest()


def source_hashes():
    names=['cascade_band.cpp','cascade_band.py','cascade_band_integer.cpp',
           'cascade_band_integer.py','cascade_band_bench.py']
    names+=sorted(f.name for f in ROOT.glob('cascade_band_*.hpp'))
    return {n:hashlib.sha256((ROOT/n).read_bytes()).hexdigest() for n in names}


def elapsed(t):
    return (perf_counter_ns()-t)*1.e-6


def host(lib,cases):
    cxx=os.environ.get('CXX','clang++')
    chip=platform.processor()
    if sys.platform=='darwin':
        chip=subprocess.check_output(['sysctl','-n','machdep.cpu.brand_string'],text=True).strip()
    threads={k:os.environ.get(k) for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS',
                                           'VECLIB_MAXIMUM_THREADS')}
    require(all(x=='1' for x in threads.values()),'run via python.sh')
    return dict(platform=platform.platform(),chip=chip,
                compiler=subprocess.check_output([cxx,'--version'],text=True).strip(),
                python=sys.version,numpy=np.__version__,scipy=scipy.__version__,
                fft='vDSP' if lib.band_accelerate() else 'radix2',threads=threads,
                eps=EPS,cap=CAP,sha256=source_hashes(),cases=[asdict(c) for c in cases])


class Table:
    def __init__(self,path):
        self.file=path.open('w',newline='')
        self.csv=None

    def put(self,row):
        if self.csv is None:
            self.csv=csv.DictWriter(self.file,fieldnames=tuple(row))
            self.csv.writeheader()
        self.csv.writerow(row)
        self.file.flush()

    def close(self):
        self.file.close()


def solve(obj,data,base,order):
    cpu=process_time_ns()
    t=perf_counter_ns()
    reason=''
    try:
        r=obj.solve(data,eps=EPS,cap=CAP)
    except ArithmeticError as e:
        reason=str(e)
        r={k:'' for k in STATS}
        r.update(code=-1,wall_ms=elapsed(t))
    call=elapsed(t)
    cpu=(process_time_ns()-cpu)*1.e-6
    status={-1:'exception',0:'ok',1:'cap',2:'physical'}[int(r['code'])]
    a=b=c=''
    t=perf_counter_ns()
    if status=='ok':
        a,b,c=check(data,obj.p,obj.f)
    elif status!='exception' and np.isfinite(obj.p).all() and np.isfinite(obj.f).all():
        try:
            a,b,c=check(data,obj.p,obj.f,eps=np.inf)
        except ArithmeticError as e:
            reason=str(e)
    independent=elapsed(t)
    return dict(**base,method=obj.method,order=order,status=status,error=reason,
                setup_ms=obj.setup_ms if base['frame']==0 else 0.,
                **r,python_call_ms=call,cpu_ms=cpu,numpy_ms=independent,
                independent_face=a,independent_residual=b,independent_equation=c)


def certify(case,base,integers,obj,data,row,certs,dest,save_one=False):
    forms=['tree','spread']
    if obj.method.endswith('_dc'):
        forms.append('support')
    if np.all(data[1]>0):
        forms.append('reaction')
    # Rotate the order so that no method always runs on a warm cache.
    pos=base['frame']%len(forms)
    state=digest(obj.p,obj.f)
    for lift in forms[pos:]+forms[:pos]:
        t=perf_counter_ns()
        a=Certificate(integers,case.shape,case.contrast,
                      mode='spread' if lift=='support' else lift,
                      middle=1000 if case.mode=='three' else 1)
        setup=elapsed(t)
        t=perf_counter_ns()
        seed=obj.seed() if lift=='support' else None
        pred=elapsed(t)
        build=a.generate(data,obj.p,obj.f,seed)
        t=perf_counter_ns()
        verify,bounds=a.verify(data,obj.p,obj.f)
        vals=report(bounds)
        total=elapsed(t)
        require(bounds['defect']<=EPS and bounds['constitutive']<=EPS,'exact residual',base,lift)
        certs.put(dict(**base,method=obj.method,lift=lift,pressure_ms=row['wall_ms'],
                     proof_setup_ms=setup,predict_ms=pred,generate_ms=build,
                     verify_ms=verify,verify_and_round_ms=total,**vals,
                     state_sha256=state,witness_sha256=digest(a.h),bins_sha256=digest(a.log)))
        if save_one and lift=='support' and base['frame']==0:
            save(dest/(case.name+'_large.npz'),data,obj.p,obj.f,a.h,bounds)
        del a


def run_case(case,lib,integers,log,certs,dest,save_one):
    rng=np.random.default_rng(21341)
    solvers={m:Solver(lib,case.shape,case.w,case.contrast,case.storage,m,layers=case.profiles())
             for m in rng.permutation(case.methods)}
    old=None
    for step in range(case.steps):
        data=case.data(step)
        W=weights(data[0])
        moved=np.count_nonzero(W!=old) if old is not None else ''
        old=W
        stamp=digest(*data)
        base=dict(case=case.name,frame=step,nx=case.n,ny=case.m,nz=case.m,width=case.w,
                  contrast=case.contrast,sigma=case.storage,changed_faces=moved,input_sha256=stamp)
        rows={}
        for order,m in enumerate(rng.permutation(case.methods)):
            row=solve(solvers[m],data,base,order)
            rows[m]=row
            log.put(row)
        require(stamp==digest(*data),'input changed',case,step)
        print(case.name,step,'faces',moved,' '.join(f"{m}={q['wall_ms']:.2f}/{q['its']}/{q['status']}"
            for m,q in rows.items()),flush=True)
        if case.proof:
            methods=('strip_dc','mg','strip_mg') if not step else ('strip_dc',)
            for m in methods:
                if rows[m]['status']=='ok':
                    certify(case,base,integers,solvers[m],data,rows[m],certs,dest,save_one)
    for obj in solvers.values():
        obj.close()


def benchmark(dest,smoke=False,keep=False):
    cases=SMOKE if smoke else CASES
    if smoke:
        dest=dest/'smoke'
    dest.mkdir(parents=True,exist_ok=True)
    lib=compile_lib(dest)
    ints=compile_integer(dest)
    meta=host(lib,cases)
    (dest/'benchmark.json').write_text(json.dumps(meta,indent=2)+'\n')
    log=Table(dest/'pressure.csv')
    certs=Table(dest/'certificates.csv')
    try:
        for case in cases:
            run_case(case,lib,ints,log,certs,dest,keep)
        require(meta['sha256']==source_hashes(),'numerical sources changed during benchmark')
    finally:
        log.close()
        certs.close()


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('dest',type=Path)
    parser.add_argument('--smoke',action='store_true')
    parser.add_argument('--keep-large',action='store_true',
                        help='also save one full floating solution and witness per certified case')
    args=parser.parse_args()
    benchmark(args.dest,args.smoke,args.keep_large)
