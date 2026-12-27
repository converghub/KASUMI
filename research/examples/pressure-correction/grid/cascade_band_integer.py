"""Generate and verify a face witness, then bound errors with rational arithmetic.

The integer kernels use fixed-width exact arithmetic, checked shifts, checked
products and 48 significant bits rounded up before squaring each nonnegative
term. No reference pressure or reference velocity is passed to either routine.
"""
import ctypes as ct
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
from time import perf_counter_ns
import sys
import os
import subprocess
import numpy as np
from cascade_band import I,P,ROOT,require


def compile_integer(dest):
    dest=Path(dest).resolve()
    dest.mkdir(exist_ok=True,parents=True)
    mac=sys.platform=='darwin'
    file=dest/('integer.dylib' if mac else 'integer.so')
    cmd=[os.environ.get('CXX','clang++'),'-std=c++17','-Wall','-Wextra','-Wpedantic',
         '-O3','-ffp-contract=off','-fPIC','-dynamiclib' if mac else '-shared',
         'cascade_band_integer.cpp','-o',str(file)]
    print(' '.join(cmd),flush=True)
    subprocess.run(cmd,cwd=ROOT,check=True)
    return load_integer(file)


def load_integer(file):
    lib=ct.CDLL(str(Path(file).resolve()))
    lib.integer_generate.argtypes=[I,I,I,I,P,P,P,I,P,I,P,P]
    lib.integer_verify.argtypes=[I,I,I,I,P,P,P,P,P,I,I,I,P,P,I]
    lib.integer_error.argtypes=[]
    lib.integer_error.restype=ct.c_char_p
    return lib


def sqrt_up(q,places=28):
    """Exact Q -> upper decimal, including all borderline squares."""
    require(q>=0)
    q=Q(q)
    n=q.numerator*10**(2*places)
    d=q.denominator
    i=isqrt(n//d)
    i+=int(i*i*d!=n)
    return f'{i//10**places}.{i%10**places:0{places}d}'


def upper(q,places=28):
    return sqrt_up(Q(q)**2,places)


class Certificate:
    """Witness H represents h=H/(2^precision * mult) on oriented faces."""
    def __init__(self,lib,shape,contrast,mode='spread',precision=96,middle=1):
        self.lib=lib
        self.density=int(contrast)
        require(1<=self.density<=10**8 and contrast==self.density)
        self.middle=int(middle)
        require(self.middle==middle and 1<=self.middle<=self.density)
        self.mode=('tree','spread','reaction').index(mode)
        self.shape=shape
        self.F=precision
        self.h=np.empty((3,*shape,2),np.uint64)
        self.log=np.empty(2*(12+19*128),np.uint64)

    def pointers(self,data,p,f):
        fields=(*data,p,f)
        shapes=(self.shape,self.shape,(3,*self.shape),self.shape,(3,*self.shape))
        require(len(fields)==len(shapes))
        for a,shape in zip(fields,shapes):
            require(a.shape==shape and a.flags.c_contiguous and a.dtype==np.float64)
        require(self.h.shape==(3,*self.shape,2) and self.h.dtype==np.uint64 and self.h.flags.c_contiguous)
        require(self.log.shape==(2*(12+19*128),) and self.log.dtype==np.uint64 and self.log.flags.c_contiguous)
        return [v.ctypes.data for v in fields]

    def generate(self,data,p,f,seed=None):
        _,s,_,a,b=self.pointers(data,p,f)
        args=(0,None,None)
        if seed is not None:
            k,v=seed
            require(k.ndim==1 and k.dtype==np.uint32 and k.flags.c_contiguous)
            require(v.shape==k.shape and v.dtype==np.float64 and v.flags.c_contiguous)
            args=(len(k),k.ctypes.data,v.ctypes.data)
        t=perf_counter_ns()
        if self.lib.integer_generate(*self.shape,self.F,s,a,b,self.mode,self.h.ctypes.data,*args):
            raise ArithmeticError(self.lib.integer_error())
        return 1e-6*(perf_counter_ns()-t)

    def verify(self,data,p,f):
        args=self.pointers(data,p,f)
        t=perf_counter_ns()
        if self.lib.integer_verify(*self.shape,self.F,*args,self.density,self.middle,self.mode,
                                   self.h.ctypes.data,self.log.ctypes.data,len(self.log)):
            raise ArithmeticError(self.lib.integer_error())
        ret=self.bound(data[1])
        return 1e-6*(perf_counter_ns()-t),ret

    def bound(self,s):
        words=[int(a)+(int(b)<<64) for a,b in self.log.reshape(-1,2)]
        k,clipped,Qabs,rmax,mult=words[:5]
        require(k==np.count_nonzero(s) and 0<=clipped<=k)
        require(mult==(1 if self.mode==2 else max(1,k)*(s.shape[1]*s.shape[2] if self.mode else 1)))
        m,c=self.middle,self.density
        d=(2,1+m,2*m,1+c,m+c,2*c)
        # For exact input storage, Q_i is truncated toward zero and
        # |2^F * sigma_i*p_i - Q_i| < 1 on each clipped cell.
        # sigma_i*t_i = (Q_i - sum(Q_i)/k)/2^F - sigma_i*p_i.
        unit=1<<self.F
        t2=Q(0)
        if k:
            least=Q(float(np.min(s,where=s>0,initial=np.inf)))
            t2=Q(Qabs**2+2*clipped*Qabs+clipped*k,k*unit**2)/least
        def sq(group):
            start=12+group*128
            return sum(v<<(2*j) for j,v in enumerate(words[start:start+128]))
        if self.mode==2:
            require(k==s.size)
            t2=Q(sq(18),unit**2)/least
        a=sum(Q(sq(j),2*d[j]*(mult*unit)**2) for j in range(6))
        b=sum(Q(d[j]*sq(j+6),2*(mult*unit)**2) for j in range(6))
        c=sum(Q(sq(j+12),2*d[j]*unit**2) for j in range(6))
        delta=max(Q(words[5+j],unit*d[j]) for j in range(6))
        return dict(positive=k,clipped=clipped,scale=self.F,denominator=mult,reaction=int(self.mode==2),
                    defect=Q(rmax+int(bool(clipped)),unit),constitutive=delta,
                    t2=t2,h2=b,d2=c,balance2=a,energy2=a+t2)


def report(bounds):
    e=sqrt_up(bounds['energy2'])
    both=Q(e)+Q(sqrt_up(min(bounds['h2'],bounds['d2'])))
    return dict(positive=bounds['positive'],clipped=bounds['clipped'],
                scale=bounds['scale'],denominator=bounds['denominator'],
                residual_upper=upper(bounds['defect']),
                face_upper=upper(bounds['constitutive']),
                h_norm_upper=sqrt_up(bounds['h2']),
                t_norm_upper=sqrt_up(bounds['t2']),
                d_norm_upper=sqrt_up(bounds['d2']),
                balance_upper=sqrt_up(bounds['balance2']),
                pressure_energy_upper=e,stored_flux_upper=upper(both))
