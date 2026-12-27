"""One frozen pressure solve, or standalone integer replay of a witness.

Input npz fields: rho, storage, u as binary64 arrays. The left and right
anchors determine the reference storage and contrast. The verifier
reconstructs no nominal pressure matrix and needs no FFT or Krylov state.
"""
import argparse
from fractions import Fraction as Q
import json
from pathlib import Path
from time import perf_counter_ns
import numpy as np
from cascade_band import CAP,EPS,METHODS,CheckedStep,compile_lib,require
from cascade_band_integer import Certificate,compile_integer,report
from cascade_band_work import compile_work,exact_work,trial_work,interval


def fields(path):
    with np.load(path,allow_pickle=False) as z:
        return tuple(np.ascontiguousarray(z[k]) for k in ('rho','storage','u'))


def labels(data):
    rho,s,u=data
    require(rho.ndim==3 and s.shape==rho.shape and u.shape==(3,*rho.shape))
    require(all(a.dtype==np.float64 and a.flags.c_contiguous for a in data))
    vals=np.unique(rho).tolist()
    require(1<=len(vals)<=3 and vals[0]==1 and vals[-1]<=10**8 and
            all(int(q)==q for q in vals),'certificate requires up to three integer labels starting at 1')
    return int(vals[-1]),int(vals[1]) if len(vals)>2 else 1


def audit(worklib,data,p,f,cert):
    check_ms,b=cert.verify(data,p,f)
    require(b['defect']+6*b['constitutive']<=Q(EPS),'integer acceptance failed')
    t=perf_counter_ns()
    w=exact_work(worklib,data,p,f,cert.density,cert.middle)
    w['trial']=trial_work(worklib,data,p,f,cert.density,cert.middle)
    detail=dict(**report(b),**interval(w,b))
    require(Q(detail['pressure_gap_lower'])<=Q(detail['pressure_gap_upper']))
    return detail,dict(verify_ms=check_ms,work_and_trial_ms=(perf_counter_ns()-t)*1.e-6)


def solve(libs,data,width,first=None,method=None,lift='auto',save=None):
    lib,ints,worklib=libs
    rho,s,_=data
    high,mid=labels(data)
    a=(rho.shape[0]-width)//2 if first is None else first
    require(1<=a and width>=2 and a+width<rho.shape[0])
    c=float(rho[a+width-1,0,0])
    mass=float(s[a,0,0])
    profiles=tuple(z[:,0,0].copy() for z in (rho,s))
    step=CheckedStep(lib,rho.shape,width,c,mass,first=a,layers=profiles,primary=method)
    obj=step.solve(data,eps=EPS,cap=CAP)
    has_seed=obj.method.endswith(('_jump','_scale','_dc'))
    if lift=='auto':
        if np.all(s>0) and c*mass>1:
            lift='reaction'
        else:
            lift='support' if has_seed else 'spread'
    require(lift!='support' or has_seed,'method has no jump predictor')
    t=perf_counter_ns()
    cert=Certificate(ints,rho.shape,high,'spread' if lift=='support' else lift,middle=mid)
    cert.generate(data,obj.p,obj.f,obj.seed() if lift=='support' else None)
    gen=(perf_counter_ns()-t)*1.e-6
    detail,times=audit(worklib,data,obj.p,obj.f,cert)
    if save:
        with Path(save).open('xb') as output:
            np.savez_compressed(output,rho=rho,storage=s,u=data[2],p=obj.p,f=obj.f,
                witness=cert.h,mode=('tree','spread','reaction')[cert.mode],
                scale=cert.F,claim=json.dumps(detail,sort_keys=True))
    return dict(method=obj.method,lift=lift,attempts=step.history,
                proof_and_prediction_ms=gen,**times,claim=detail)


def replay(ints,worklib,path,original=None):
    data=fields(path)
    if original is not None:
        for x,y in zip(data,fields(original)):
            require(x.dtype==y.dtype and np.array_equal(x,y),'original input mismatch')
    high,mid=labels(data)
    with np.load(path,allow_pickle=False) as z:
        cert=Certificate(ints,data[0].shape,high,str(z['mode']),int(z['scale']),mid)
        cert.h=z['witness']
        result,times=audit(worklib,data,z['p'],z['f'],cert)
        require(result==json.loads(str(z['claim'])),'changed claim')
    return dict(replay=True,original_input_checked=original is not None,**times,claim=result)


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('build',type=Path)
    g=p.add_mutually_exclusive_group(required=True)
    g.add_argument('--case')
    g.add_argument('--input',type=Path)
    g.add_argument('--verify',type=Path)
    p.add_argument('--original',type=Path)
    p.add_argument('--frame',type=int,default=0)
    p.add_argument('--width',type=int)
    p.add_argument('--first',type=int)
    p.add_argument('--method',choices=METHODS)
    p.add_argument('--lift',choices=('auto','tree','spread','support','reaction'),default='auto')
    p.add_argument('--save',type=Path)
    args=p.parse_args()
    dest=args.build/'one'
    ints=compile_integer(dest)
    work=compile_work(dest)
    if args.verify:
        result=replay(ints,work,args.verify,args.original)
    else:
        if args.case:
            from cascade_band_bench import CASES,SMOKE
            chosen={c.name:c for c in (*CASES,*SMOKE)}[args.case]
            data=chosen.data(args.frame)
            width=chosen.w
        else:
            data=fields(args.input)
            width=args.width
        require(width is not None,'provide --width for input array')
        result=solve((compile_lib(dest),ints,work),data,width,args.first,
                     args.method,args.lift,args.save)
    print(json.dumps(result,indent=2,allow_nan=False))
