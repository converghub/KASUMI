"""Signed pressure-stage energy error from an exact functional and a certificate.

For b=B u, L(p)=b^T p - .5 p^T A p and L(p*)-L(p)=.5 ||p-p*||_A^2.
Rounding the corrected face separately adds a computable, signed term.
"""
import ctypes as ct
from fractions import Fraction as Q
from pathlib import Path
import os
import subprocess
import sys
import numpy as np
from cascade_band import ROOT,I,P,require,weights,B
from cascade_band_integer import sqrt_up,upper


def compile_work(dest):
    dest=Path(dest).resolve()
    dest.mkdir(exist_ok=True,parents=True)
    mac=sys.platform=='darwin'
    file=dest/('work.dylib' if mac else 'work.so')
    cmd=[os.environ.get('CXX','clang++'),'-std=c++17','-Wall','-Wextra','-Wpedantic','-Werror',
         '-O3','-ffp-contract=off','-fPIC','-dynamiclib' if mac else '-shared',
         'cascade_band_work.cpp','-o',str(file)]
    print(' '.join(cmd),flush=True)
    subprocess.run(cmd,cwd=ROOT,check=True)
    return load_work(file)


def load_work(file):
    lib=ct.CDLL(str(Path(file).resolve()))
    lib.integer_work.argtypes=[I,I,I,P,P,P,P,I,I,P,I]
    lib.integer_work.restype=I
    return lib


def decimal(x,up,places=36):
    q=Q(x)
    n=q.numerator*10**places
    d=q.denominator
    j=-((-n)//d) if up else n//d
    sign='-' if j<0 else ''
    j=abs(j)
    result=f'{sign}{j//10**places}.{j%10**places:0{places}d}'
    require(Q(result)>=q if up else Q(result)<=q)
    return result


def unpack(row):
    ans=0
    for i in np.flatnonzero(np.any(row,axis=1)).tolist():
        a,b,c=map(int,row[i])
        high=c-(1<<64) if c>=1<<63 else c
        ans+=(a+(b<<64)+(high<<128))<<i
    return Q(ans,1<<2150)


def exact_work(lib,data,p,f,density,middle=1):
    rho,s,u=data
    for a,shape in zip((rho,s,u,p,f),(p.shape,p.shape,(3,*p.shape),p.shape,(3,*p.shape))):
        require(a.shape==shape and a.dtype==np.float64 and a.flags.c_contiguous)
    require(len(p.shape)==3 and int(density)==density and int(middle)==middle)
    require(1<=middle<=density<=10**8 and np.all(np.isfinite(s)) and np.all(s>=0))
    table=np.empty((20,4096,3),np.uint64)
    ret=lib.integer_work(*p.shape,rho.ctypes.data,u.ctypes.data,p.ctypes.data,f.ctypes.data,
                         int(middle),int(density),table.ctypes.data,table.size)
    require(ret==0,'work input',ret)
    a=list(map(unpack,table))
    d=(2,1+middle,2*middle,1+density,middle+density,2*density)
    require(all(z>=0 for z in a[:18]) and a[19]>=0)
    u2=sum(a[i]*d[i] for i in range(6))/2
    f2=sum(a[i+6]*d[i] for i in range(6))/2
    q=sum(a[i+12]/d[i] for i in range(6))
    g=a[18]
    if np.all(s==s.flat[0]):
        storage=a[19]*Q(float(s.flat[0]))/2
    else:
        # The benchmark uses uniform storage. This slower path is also
        # exercised against small heterogeneous rational references.
        storage=sum(Q(float(x))*Q(float(y))**2 for x,y in zip(s.flat,p.flat))/2
    stored=(u2-f2)/2-storage
    primal=g-q-storage
    return dict(u2=u2,f2=f2,gradient_half=q,load=g,storage_half=storage,
                stored=stored,primal=primal,rounding=stored-primal,
                smax=Q(float(np.max(s))))


def trial_work(lib,data,p,f,density,middle=1):
    """One damped Jacobi trial, evaluated as an exact stored vector.

    No accuracy property of this candidate is assumed. Even if it is a
    poor descent step, the maximum of the lower bounds stays valid.
    """
    rho,s,_=data
    w=weights(rho)
    diag=s+w.sum(axis=0)
    for axis in range(3):
        diag+=np.roll(w[axis],1,axis=axis)
    candidate=p+.75*(B(f)-s*p)/diag
    return exact_work(lib,data,candidate,f,density,middle)['primal']


def interval(work,bounds):
    gap=bounds['energy2']/2
    # Unit-vector, scalar rescaling, and one optional Jacobi trial are
    # independent lower bounds on the same pressure functional gap.
    lower=max(Q(0),bounds['defect']-Q(2*int(bool(bounds['clipped'])),1<<int(bounds['scale']))
              -6*bounds['constitutive'])
    unit=lower**2/(2*(6+work['smax']))
    a=2*(work['gradient_half']+work['storage_half'])
    scalar=(work['load']-a)**2/(2*a) if a else Q(0)
    trial=work.get('trial',work['primal'])-work['primal']
    best=max(unit,scalar,trial)
    require(0<=best<=gap,'primal and dual gap bounds crossed',best,gap)
    lo=work['rounding']-gap
    hi=work['rounding']-best
    sign='positive' if lo>0 else 'negative' if hi<0 else 'undetermined'
    target=work['primal']
    e=Q(sqrt_up(bounds['energy2']))+Q(sqrt_up(min(bounds['h2'],bounds['d2'])))
    kinetic=e*(Q(sqrt_up(work['f2']))+e/2)
    return dict(stored_lower=decimal(work['stored'],False),
                stored_upper=decimal(work['stored'],True),
                exact_stage_lower=decimal(target+best,False),
                exact_stage_upper=decimal(target+gap,True),
                rounding_lower=decimal(work['rounding'],False),
                rounding_upper=decimal(work['rounding'],True),
                unit_lower=decimal(unit,False),scalar_lower=decimal(scalar,False),
                trial_lower=decimal(trial,False),
                pressure_gap_lower=decimal(best,False),pressure_gap_upper=decimal(gap,True),
                signed_error_lower=decimal(lo,False),signed_error_upper=decimal(hi,True),
                sign=sign,kinetic_error_upper=upper(kinetic))
