"""One decision before a pressure solve, followed by a reference-free check.

The selector never sees the right-hand side, a name, a time index or the
results of a previous solve. The integer verifier can be used separately.
"""
import ctypes as ct
from dataclasses import dataclass
from fractions import Fraction as Q
import os
from pathlib import Path
import subprocess
import sys
from time import perf_counter_ns,process_time_ns
import numpy as np

from cascade_band import CAP,D,EPS,I,P,ROOT,Solver,check,require
from cascade_band_integer import Certificate,load_integer,report,sqrt_up,upper
from cascade_band_work import decimal


def elapsed(stamp):
    return (perf_counter_ns()-stamp)*1.e-6


def compile_adaptive(dest):
    dest=Path(dest).resolve()
    dest.mkdir(exist_ok=True,parents=True)
    mac=sys.platform=='darwin'
    path=dest/('adaptive.dylib' if mac else 'adaptive.so')
    cmd=[os.environ.get('CXX','clang++'),'-std=c++17','-Wall','-Wextra','-Wpedantic','-Werror',
         '-O3','-ffp-contract=off','-pthread','-fPIC','-dynamiclib' if mac else '-shared',
         'cascade_adaptive.cpp','-o',str(path)]
    print(' '.join(cmd),flush=True)
    subprocess.run(cmd,cwd=ROOT,check=True)
    return load_adaptive(path)


def load_adaptive(path):
    lib=load_integer(path)
    lib.adaptive_init.argtypes=[I,I,I,I,I]
    lib.adaptive_init.restype=P
    lib.adaptive_free.argtypes=[P]
    lib.adaptive_free.restype=None
    lib.adaptive_generate.argtypes=[P,P,P,P,P,I,P,P]
    lib.adaptive_verify.argtypes=[P,P,P,P,P,P,I,I,I,P,P,I,P,I,P]
    lib.adaptive_inspect.argtypes=[I,I,I,I,I,D,D,P,P,P]
    return lib


def grid(shape):
    v=tuple(map(int,shape))
    require(len(v)==3 and v==tuple(shape) and 2<=v[0]<=4096 and
            all(2<=a<=2048 for a in v[1:]) and v[0]*v[1]*v[2]<=32000000,'grid')
    return v


def words(a):
    """Decode a sum of shifted, unsigned 128-bit words without binary64."""
    return [int(lo)+(int(hi)<<64) for lo,hi in a.reshape(-1,2)]


def aggregate(a,start,length,step):
    group=a[2*start:2*(start+length)].reshape(length,2)
    return sum((int(group[j,0])+(int(group[j,1])<<64))<<(step*j)
               for j in np.flatnonzero(np.bitwise_or(group[:,0],group[:,1])).tolist())


class FastCertificate(Certificate):
    """Use middle=0 for continuously varying binary64 density.

    Like Certificate, verify() returns the actual enclosures. Use accept()
    to enforce the tolerance as well, including the original pressure rows.
    """
    ptr=None

    def __init__(self,lib,shape,contrast,mode='spread',precision=96,middle=1,workers=8):
        shape=grid(shape)
        require(1<=workers<=64 and 0<=precision<=120)
        super().__init__(lib,shape,contrast if middle else 1,mode,precision,middle or 1)
        self.continuous=(middle==0)
        self.var=np.zeros(2*(1+3*320)+64,np.uint64)
        self.workers=min(workers,shape[0])
        self.layout=(self.shape,self.F)
        self.ptr=lib.adaptive_init(*self.shape,self.F,self.workers)
        if not self.ptr:
            raise ArithmeticError(lib.integer_error())

    def close(self):
        if self.ptr:
            self.lib.adaptive_free(self.ptr)
            self.ptr=None

    def __del__(self):
        self.close()

    def pointers(self,data,p,f):
        require(self.ptr and self.layout==(self.shape,self.F),'expired or changed verifier')
        require(self.var.dtype==np.uint64 and self.var.shape==(1986,) and self.var.flags.c_contiguous)
        args=super().pointers(data,p,f)
        for v in (*data,p,f,self.h,self.log,self.var):
            require(v.flags.aligned,'misaligned array')
        require(self.log.flags.writeable and self.var.flags.writeable)
        require(not np.shares_memory(self.log,self.var))
        for out in (self.h,self.log,self.var):
            require(all(not np.shares_memory(out,x) for x in (*data,p,f,self.h)
                        if not (out is self.h and x is self.h)),'certificate array alias')
        return args

    def generate(self,data,p,f,seed=None):
        require(self.h.flags.writeable)
        if self.mode!=1:
            return super().generate(data,p,f,seed)
        t=perf_counter_ns()
        _,s,_,a,b=self.pointers(data,p,f)
        args=(0,None,None)
        if seed is not None:
            k,v=seed
            require(k.ndim==1 and len(k)<=3*p.size and k.dtype==np.uint32 and k.flags.c_contiguous)
            require(v.shape==k.shape and v.dtype==np.float64 and v.flags.c_contiguous)
            require(all(arr.flags.aligned and not np.shares_memory(self.h,arr) for arr in (k,v)))
            args=(len(k),k.ctypes.data,v.ctypes.data)
        if self.lib.adaptive_generate(self.ptr,s,a,b,self.h.ctypes.data,*args):
            raise ArithmeticError(self.lib.integer_error())
        return elapsed(t)

    def verify(self,data,p,f):
        t=perf_counter_ns()
        args=self.pointers(data,p,f)
        extrema=(D*4)()
        self.work=None
        self.blend=None
        m=0 if self.continuous else self.middle
        if self.lib.adaptive_verify(self.ptr,*args,self.density,m,self.mode,self.h.ctypes.data,
                                    self.log.ctypes.data,self.log.size,self.var.ctypes.data,
                                    self.var.size,ct.byref(extrema)):
            raise ArithmeticError(self.lib.integer_error())
        result=self._bounds(extrema[0])
        a=[sum(int(x)<<(64*j) for j,x in enumerate(row)) for row in self.var[-64:].reshape(8,8)]
        self.blend=self._blend(result,a[6],a[7],extrema[0],extrema[3])
        self.work=self._work(result,a,*extrema[1:])
        return elapsed(t),result

    def _blend(self,bounds,squared,reaction,smin,smax):
        """Split residual transport between faces and positive storage.

        beta=0 keeps the original H. beta=1 uses only storage. Every
        intermediate beta is feasible, with no additional grid traversal.
        """
        best=bounds['energy2']
        beta=Q(0)
        separation=None
        endpoint=None
        n,y,z=self.shape
        if bounds['positive']==n*y*z and not bounds['reaction']:
            # Use the exact Hilbert-space chord identity. The subtracted
            # term needs a LOWER bound: undo worst-case upward rounding
            # of H and, on the continuous path, the quantized weight.
            inflation=((1+Q(1,1<<35))**2*(1+Q(1,1<<23)) if self.continuous
                       else (1+Q(1,1<<47))**2)
            separation=(bounds['h2']/inflation+
                        Q(squared,(bounds['denominator']<<self.F)**2)/Q(smax))
            endpoint=bounds['d2']+Q(reaction,1<<(2*self.F))/Q(smin)
            if separation:
                beta=max(Q(0),min(Q(1),(best+separation-endpoint)/(2*separation)))
            elif endpoint<best:
                beta=Q(1)
            best=(1-beta)*best+beta*endpoint-beta*(1-beta)*separation
            require(0<=best<=min(bounds['energy2'],endpoint),'invalid blend')
        return dict(energy2=best,beta=beta,separation2=separation,endpoint2=endpoint,
                    h2=(1-beta)**2*bounds['h2'],d2=bounds['d2'])

    def _work(self,bounds,a,rmin,rmax,smax):
        """Signed work without forming a single non-dyadic face quotient."""
        rmin,rmax,smax=map(Q,(rmin,rmax,smax))
        L=1<<self.F
        scale=1<<64 if self.continuous else 1
        linear=Q(a[0]-a[1],2*scale*L**2)
        correction=bounds['d2']/2
        loss=int(bool(bounds['clipped']))
        err=loss+6*L*bounds['constitutive']
        unit=max(Q(0),bounds['defect']-Q(loss,L)-err/L)**2/(2*(6/rmin+smax))
        color=Q(0)
        if not self.shape[1]%2 and not self.shape[2]%2:
            for sq,ab in ((a[2],a[3]),(a[4],a[5])):
                color=max(color,(sq-2*err*ab)/(2*(12+rmax*smax)*L**2*scale))
        lower=max(unit,color)
        upper=self.blend['energy2']/2
        require(0<=lower<=upper,'inconsistent work interval')
        lo,hi=linear-upper,linear+correction-lower
        return dict(linear=linear,rounding_upper=linear+correction,
                    unit=unit,color=color,gap_lower=lower,gap_upper=upper,
                    lo=lo,hi=hi,sign='positive' if lo>0 else 'negative' if hi<0 else 'undetermined')

    def _bounds(self,smin):
        head=words(self.log[:24])
        k,j,q,r,mult=head[:5]
        n,y,z=self.shape
        require(0<=j<=k<=n*y*z)
        require(mult==(1 if self.mode==2 else max(1,k)*(y*z if self.mode else 1)))
        unit=1<<self.F
        def sq(g):
            return aggregate(self.log,12+128*g,128,2)
        t2=Q(0)
        if k:
            least=Q(smin)
            require(least>0)
            t2=Q(q*q+2*j*q+j*k,k*unit**2)/least
        if self.mode==2:
            require(k==n*y*z)
            t2=Q(sq(18),unit**2)/least
        if self.continuous:
            def weighted(g,m):
                return Q(aggregate(self.var,1+320*g,320,1),(m*unit)**2<<65)
            a,b,c=weighted(0,mult),weighted(1,mult),weighted(2,1)
            delta=Q(words(self.var[:2])[0],unit)
        else:
            mid,high=self.middle,self.density
            d=(2,1+mid,2*mid,1+high,mid+high,2*high)
            a=sum(Q(sq(j),2*d[j]*(mult*unit)**2) for j in range(6))
            b=sum(Q(d[j]*sq(j+6),2*(mult*unit)**2) for j in range(6))
            c=sum(Q(sq(j+12),2*d[j]*unit**2) for j in range(6))
            delta=max(Q(head[5+j],unit*d[j]) for j in range(6))
        return dict(positive=k,clipped=j,scale=self.F,denominator=mult,reaction=int(self.mode==2),
                    defect=Q(r+int(bool(j)),unit),constitutive=delta,
                    t2=t2,h2=b,d2=c,balance2=a,energy2=a+t2)


def accept(bounds,eps=EPS):
    # Bu - Ap = Bf - Sigma*p - B*d, with at most six incident faces.
    row=bounds['defect']+6*bounds['constitutive']
    require(0<eps<=EPS and row<=Q(eps),'exact pressure or flux tolerance exceeded',row)
    return row


def signed_report(work):
    return dict(rounding_lower=decimal(work['linear'],False),rounding_upper=decimal(work['rounding_upper'],True),
                unit_lower=decimal(work['unit'],False),color_lower=decimal(work['color'],False),
                pressure_gap_lower=decimal(work['gap_lower'],False),pressure_gap_upper=decimal(work['gap_upper'],True),
                signed_error_lower=decimal(work['lo'],False),signed_error_upper=decimal(work['hi'],True),
                sign=work['sign'])


def blend_report(blend):
    e=sqrt_up(blend['energy2'])
    f=Q(e)+Q(sqrt_up(min(blend['h2'],blend['d2'])))
    return dict(beta=str(blend['beta']),blended_pressure_upper=e,blended_flux_upper=upper(f),
                separation2_lower='' if blend['separation2'] is None else decimal(blend['separation2'],False),
                reaction_upper='' if blend['endpoint2'] is None else sqrt_up(blend['endpoint2']))


@dataclass(frozen=True)
class Features:
    faces:int
    storage:int
    changed:int
    mixed:int
    lateral:int
    peak:float
    middle:int
    backward:int


def inspect(lib,shape,first,width,contrast,sigma,rho,sig):
    shape=grid(shape)
    require(1<=first<shape[0] and 2<=width<shape[0]-first)
    for a in (rho,sig):
        require(a.shape==shape and a.dtype==np.float64 and a.flags.c_contiguous and a.flags.aligned)
    v=np.empty(8)
    if lib.adaptive_inspect(*shape,first,width,contrast,sigma,rho.ctypes.data,sig.ctypes.data,v.ctypes.data):
        raise ArithmeticError(lib.integer_error())
    return Features(*map(int,v[:5]),float(v[5]),int(v[6]),int(v[7]))


def coarsens(x,y,z):
    while x*y*z>96:
        new=tuple(a//2 if a>=4 and not a%2 else a for a in (x,y,z))
        if new==(x,y,z):
            return False
        x,y,z=new
    return True


def choose(shape,width,features):
    """Return a single method. No candidate is tried while selecting."""
    x,y,z=shape
    f=features
    band=width*y*z
    if 0<f.peak<=1.e-9:
        return 'strip_dc'
    if not f.changed:
        return 'strip'
    compact=(5*(f.faces+f.storage)<=3*band and 2*f.lateral<=band and not f.backward)
    if compact and f.peak<=.2:
        return 'strip_dc'
    if 3*width>=2*x and coarsens(x,y,z):
        return 'mg'
    if compact and not f.mixed and width<=8 and f.peak>=1.:
        return 'strip_lift'
    if coarsens(width+2,y,z):
        return 'strip_mg'
    if coarsens(x,y,z):
        return 'mg'
    return 'strip_dc' if f.peak<=.2 or f.mixed else 'strip_lift'


class PressureStep:
    """A plan cache for fixed geometry and exterior layers.

    The default leaves the method entirely to choose(). 'fixed' exists for
    interleaved control runs. Neither policy retries on numerical failure.
    """
    def __init__(self,solver_lib,integer_lib,shape,width,contrast,sigma,first=None,layers=None,
                 workers=8,fixed=None,scalar_proof=False):
        self.shape=grid(shape)
        self.first=(self.shape[0]-width)//2 if first is None else first
        self.width=width
        self.contrast=contrast
        self.sigma=sigma
        self.workers=workers
        self.fixed=fixed
        self.ints=integer_lib
        self.lib=solver_lib
        self.layers=tuple(a.copy() if a is not None else None for a in layers) if layers is not None else None
        self.scalar=scalar_proof
        self.plans={}
        self.proofs={}
        self.last={}

    def close(self):
        for obj in self.plans.values():
            obj.close()
        for a in self.proofs.values():
            if isinstance(a,FastCertificate):
                a.close()
        self.plans.clear()
        self.proofs.clear()

    def solve(self,data,eps=EPS,cap=CAP):
        require(0<eps<=EPS and 0<cap<=CAP,'tolerance or budget')
        cpu=process_time_ns()
        start=perf_counter_ns()
        self.last=log={}
        require(len(data)==3 and all(a.flags.aligned for a in data),'unaligned inputs')
        features=inspect(self.ints,self.shape,self.first,self.width,self.contrast,self.sigma,*data[:2])
        method=self.fixed or choose(self.shape,self.width,features)
        log.update(method=method,**vars(features),selection_ms=elapsed(start))
        fresh=method not in self.plans
        if fresh:
            self.plans[method]=Solver(self.lib,self.shape,self.width,self.contrast,self.sigma,
                                      method,self.first,self.layers)
        obj=self.plans[method]
        log.update(fresh=int(fresh),setup_ms=obj.setup_ms if fresh else 0.)
        stats=obj.solve(data,eps,cap)
        log.update(**stats,selected_ms=elapsed(start))
        require(stats['code']==0 and 0<=stats['its']<=cap,'pressure solve failed',stats)
        p,f=obj.p,obj.f
        t=perf_counter_ns()
        middle=features.middle
        if middle not in self.proofs:
            if self.scalar:
                require(middle!=0,'scalar verifier needs integer labels')
                cert=Certificate(self.ints,self.shape,self.contrast,middle=middle)
            else:
                cert=FastCertificate(self.ints,self.shape,self.contrast,middle=middle,workers=self.workers)
            self.proofs[middle]=cert
        cert=self.proofs[middle]
        log.update(proof_setup_ms=elapsed(t))
        t=perf_counter_ns()
        seed=obj.seed() if method.endswith('_dc') else None
        log.update(predict_ms=elapsed(t),lift='support' if seed is not None else 'spread')
        t=perf_counter_ns()
        cert.generate(data,p,f,seed)
        log.update(generate_ms=elapsed(t))
        t=perf_counter_ns()
        _,bounds=cert.verify(data,p,f)
        equation_bound=accept(bounds,eps)
        detail=report(bounds)
        if isinstance(cert,FastCertificate):
            detail.update(signed_report(cert.work))
            detail.update(blend_report(cert.blend))
        log.update(verify_ms=elapsed(t),certified_ms=elapsed(start),**detail,
                   equation_upper=upper(equation_bound))
        t=perf_counter_ns()
        face,defect,equation=check(data,p,f,eps)
        log.update(numpy_ms=elapsed(t),independent_face=face,independent_residual=defect,
                   independent_equation=equation,total_ms=elapsed(start),
                   cpu_ms=(process_time_ns()-cpu)*1.e-6)
        return obj,cert,bounds,log
