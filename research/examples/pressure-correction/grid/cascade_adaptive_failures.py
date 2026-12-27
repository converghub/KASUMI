"""Replay all legacy failures. Record controlled changes, retaining the old CSV."""
import argparse
import csv
from pathlib import Path
import numpy as np

from cascade_band import Solver,EPS,CAP,check,compile_lib,require,weights
from cascade_band_bench import CASES,digest
from cascade_adaptive_bench import prior_rows,prior_hash


def diagonal(rho,s):
    w=weights(rho)
    v=s+w.sum(axis=0)
    for a in range(3):
        v+=np.roll(w[a],1,axis=a)
    return v


def rayleigh(c,data,method):
    """Lower bound on generalized spectral spread, for diagnosis only."""
    a=(c.n-c.w)//2
    if method.endswith(('jump','scale')):
        # Unit diffusion in w. For the condensed system the constant's
        # Rayleigh quotient includes the exact two modal DC responses.
        def dtn(depth,v):
            d=0.
            for _ in range(depth):
                d=(d+v)/(1+d+v)
            return d
        m=c.storage
        if method.startswith('full'):
            lower=(m*(a+c.w//2)+m*c.contrast*(c.n-a-c.w//2))/c.n
        else:
            lower=(m*(c.w//2)+m*c.contrast*(c.w-c.w//2)+dtn(a,m)
                   +dtn(c.n-c.w-a,m*c.contrast))/c.w
        # A y,z Nyquist checkerboard has Rayleigh quotient >=8.
        return 'modal_DC',lower,8.,8/lower
    rho,s,_=data
    ref=np.ones_like(rho)
    ref[a+c.w//2:]=c.contrast
    ratio=(diagonal(rho,s)/diagonal(ref,s))[a+1:a+c.w-1]
    lo,hi=float(np.min(ratio)),float(np.max(ratio))
    return 'PCG_quotient',lo,hi,hi/lo


def attempt(lib,c,data,method,contrast,storage):
    obj=Solver(lib,c.shape,c.w,contrast,storage,method)
    try:
        r=obj.solve(data,eps=EPS,cap=CAP)
        stats=check(data,obj.p,obj.f,eps=np.inf)
        require(np.isfinite(stats).all())
        return dict(code=r['code'],iterations=r['its'],residual=r['defect'],equation=stats[2],
                    max_check=max(stats),wall_ms=r['wall_ms'])
    finally:
        obj.close()


def replay(dest):
    dest.mkdir(exist_ok=True,parents=True)
    lib=compile_lib(dest)
    prior=prior_rows()
    stamp=prior_hash()
    failures=[(k,r) for k,r in prior.items() if r['status']!='ok']
    require(len(failures)==32 and len(prior)==694)
    cases={c.name:c for c in CASES}
    rows=[]
    with (dest/'failure_audit.csv').open('w',newline='') as f:
        writer=None
        for (case,step,method),r in failures:
            c=cases[case]
            data=c.data(step)
            rho,s,u=data
            require(digest(*data)==r['input_sha256'])
            family,lo,hi,spread=rayleigh(c,data,method)
            matched=attempt(lib,c,data,method,c.contrast,c.storage)
            require(matched['code']==1 and matched['iterations']==CAP and
                    matched['residual']==float(r['defect']),'replay discrepancy',r,matched)
            if family=='modal_DC':
                remedy=method.split('_')[0]+'_dc'
                alt1=(rho,np.zeros_like(s),u)
                alt2=(rho,np.full_like(s,1.e-6),u)
                c1=attempt(lib,c,alt1,method,c.contrast,0.)
                c2=attempt(lib,c,alt2,method,c.contrast,1.e-6)
                names=('zero_storage','storage_1e-6')
            else:
                remedy='mg' if method=='full' else 'strip_mg'
                flat=np.ones_like(rho)
                flat[(c.n-c.w)//2+c.w//2:]=c.contrast
                alt1=(flat,s,u)
                alt2=(1.+(rho-1.)*(9./(c.contrast-1)),s,u)
                # Match the fixed anchors exactly, independent of evaluation
                # order in 9/(C-1) times (C-1).
                alt2[0][rho==c.contrast]=10.
                c1=attempt(lib,c,alt1,method,c.contrast,c.storage)
                c2=attempt(lib,c,alt2,method,10,c.storage)
                names=('flat_coefficients','contrast_10')
            require(digest(*data)==r['input_sha256'])
            fixed=attempt(lib,c,data,remedy,c.contrast,c.storage)
            row=dict(case=case,frame=step,method=method,input_sha256=r['input_sha256'],
                     archive_sha256=stamp,legacy_status=r['status'],legacy_iterations=r['its'],
                     legacy_residual=r['defect'],diagnosis=family,small_quotient=lo,
                     large_quotient=hi,condition_lower_estimate=spread,remedy=remedy,
                     variation_A=names[0],variation_B=names[1])
            for key,vals in [('replay',matched),('same_problem',fixed),('A',c1),('B',c2)]:
                row.update({key+'_'+k:v for k,v in vals.items()})
            rows.append(row)
            if writer is None:
                writer=csv.DictWriter(f,fieldnames=tuple(row))
                writer.writeheader()
            writer.writerow(row)
            f.flush()
            print(case,step,method,'residual',matched['residual'],'condition >=',spread,
                  'same problem',remedy,fixed['iterations'],'controlled iterations',c1['iterations'],
                  c2['iterations'],flush=True)
    require(stamp==prior_hash(),'legacy archive changed')
    require(all(row['same_problem_code']==0 and row['same_problem_max_check']<=EPS for row in rows))
    print('verified',len(rows),'of',len(prior),'previously rejected rows, archive',stamp)


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('dest',type=Path)
    replay(ap.parse_args().dest)
