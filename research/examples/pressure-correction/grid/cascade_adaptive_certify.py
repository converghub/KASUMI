"""One pressure solve or independent replay, including arbitrary density."""
import argparse
import json
from pathlib import Path
import numpy as np
from cascade_band import compile_lib,check,require
from cascade_band_certify import fields
from cascade_band_integer import report,upper
from cascade_adaptive import FastCertificate,PressureStep,accept,blend_report,compile_adaptive,signed_report


def claim(proof,bounds):
    return dict(**report(bounds),**blend_report(proof.blend),**signed_report(proof.work),
                equation_upper=upper(accept(bounds)))


def solve(dest,ints,data,width,first,workers,save):
    rho,s,u=data
    n=rho.shape[0]
    if first is None:
        first=(n-width)//2
    require(1<=first and width>=2 and first+width<n)
    c=float(rho[first+width-1,0,0])
    m=float(s[first,0,0])
    layers=tuple(v[:,0,0].copy() for v in (rho,s))
    step=PressureStep(compile_lib(dest),ints,rho.shape,width,c,m,first,layers,workers)
    try:
        obj,proof,bounds,log=step.solve(data)
        values=claim(proof,bounds)
        if save:
            with Path(save).open('xb') as output:
                np.savez_compressed(output,rho=rho,storage=s,u=u,p=obj.p,f=obj.f,h=proof.h,
                                    contrast=c,middle=log['middle'],claim=json.dumps(values,sort_keys=True))
        return dict(method=obj.method,iterations=int(log['its']),total_ms=log['total_ms'],claim=values)
    finally:
        step.close()


def verify(ints,arrays,workers=2,original=None):
    data=arrays['rho'],arrays['storage'],arrays['u']
    if original is not None:
        for x,y in zip(data,original):
            require(x.dtype==y.dtype and x.shape==y.shape and x.tobytes()==y.tobytes(),'input differs')
    p,f,h=arrays['p'],arrays['f'],arrays['h']
    proof=FastCertificate(ints,data[0].shape,float(arrays['contrast']),
                          middle=int(arrays['middle']),workers=workers)
    try:
        proof.h=h
        _,b=proof.verify(data,p,f)
        result=claim(proof,b)
        check(data,p,f)
        require(result==json.loads(str(arrays['claim'])),'recorded claim differs')
        return result
    finally:
        proof.close()


def replay(ints,path,workers,original,controls):
    with np.load(path,allow_pickle=False) as z:
        values={k:z[k] for k in z.files}
    original=fields(original) if original is not None else None
    result=verify(ints,values,workers,original)
    if controls:
        for field in ('h','u','claim'):
            changed=dict(values)
            if field=='claim':
                false=dict(result)
                false['blended_pressure_upper']='0'
                changed[field]=np.array(json.dumps(false))
            else:
                changed[field]=values[field].copy()
                if field=='h':
                    changed[field].flat[0]^=np.uint64(1)
                else:
                    changed[field].flat[0]+=1.
            try:
                verify(ints,changed,workers,original)
            except ArithmeticError as e:
                print('rejected',field,str(e)[:160])
            else:
                raise AssertionError(('accepted modified archive',field))
    return result


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('dest',type=Path)
    src=ap.add_mutually_exclusive_group(required=True)
    src.add_argument('--input',type=Path)
    src.add_argument('--verify',type=Path)
    ap.add_argument('--save',type=Path)
    ap.add_argument('--original',type=Path)
    ap.add_argument('--width',type=int)
    ap.add_argument('--first',type=int)
    ap.add_argument('--workers',type=int,default=8)
    ap.add_argument('--controls',action='store_true')
    args=ap.parse_args()
    ints=compile_adaptive(args.dest)
    if args.verify:
        require(args.save is None and args.width is None and args.first is None)
        values=replay(ints,args.verify,args.workers,args.original,args.controls)
    else:
        require(args.width is not None and args.original is None and not args.controls)
        values=solve(args.dest,ints,fields(args.input),args.width,args.first,args.workers,args.save)
    print(json.dumps(values,sort_keys=True,indent=2))
