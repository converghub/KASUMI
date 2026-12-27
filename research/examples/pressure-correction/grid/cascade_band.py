"""Moving-interface pressure stage on a frozen Cartesian lattice.

All methods use the same face loads, storage, material labels, stopping
criteria and real-space checks. Outside the active band x has Neumann
walls and y,z are periodic. Setup and pressure stages are timed separately.
"""
import ctypes as ct
import os
import platform
import subprocess
import sys
from pathlib import Path
from time import perf_counter_ns
import numpy as np

ROOT = Path(__file__).resolve().parent
EPS = 1e-9
CAP = 3000
METHODS = ('full', 'strip', 'full_lift', 'strip_lift', 'full_jump', 'strip_jump', 'full_scale', 'strip_scale', 'full_dc', 'strip_dc', 'mg', 'strip_mg')
STATS = ('prep_ms', 'condense_ms', 'krylov_ms', 'restore_ms', 'check_ms',
         'defect', 'its', 'restarts', 'jump_faces', 'storage_cells', 'update_ms')
D,I,P = ct.c_double,ct.c_int,ct.c_void_p


def require(ok, *args):
    if not ok:
        raise ArithmeticError(args)


def compile_lib(dest, portable=False):
    dest=Path(dest).resolve()
    dest.mkdir(exist_ok=True, parents=True)
    mac = sys.platform=='darwin'
    suffix='dylib' if mac else 'so'
    target=dest/f'band{int(portable)}.{suffix}'
    flags=['-std=c++17','-Wall','-Wextra','-Wpedantic','-O3','-ffp-contract=off',
           '-mcpu=native' if platform.machine() in ('arm64','aarch64') else '-march=native',
           '-fPIC','-dynamiclib' if mac else '-shared']
    if portable: flags+=['-DKASUMI_PORTABLE']
    elif mac: flags+=['-framework','Accelerate']
    cmd=[os.environ.get('CXX','clang++'),*flags,'cascade_band.cpp','-o',str(target)]
    print(' '.join(cmd),flush=True)
    subprocess.run(cmd,cwd=ROOT,check=True)
    return load(target)


def load(target):
    lib=ct.CDLL(str(Path(target).resolve()))
    lib.band_setup.argtypes=[I,I,I,I,I,D,D,I,P,P]
    lib.band_setup.restype=P
    lib.band_destroy.argtypes=[P]
    lib.band_destroy.restype=None
    lib.band_seed.argtypes=[P,P,P,I]
    lib.band_seed.restype=I
    lib.band_run.argtypes=[P,P,P,P,P,P,P,D,I]
    lib.band_run.restype=I
    lib.band_message.argtypes=[]
    lib.band_message.restype=ct.c_char_p
    lib.band_accelerate.argtypes=[]
    lib.band_accelerate.restype=I
    return lib


class Solver:
    def __init__(self,lib,shape,width,contrast,sigma,method,first=None,layers=None):
        self.ptr=None
        require(len(shape)==3 and all(isinstance(v,(int,np.integer)) and 0<v<=4096 for v in shape))
        self.shape=tuple(shape)
        self.lib=lib
        self.method=method
        i=METHODS.index(method)
        a=(shape[0]-width)//2 if first is None else first
        require(1<=a and width>=2 and a+width<shape[0],'strip bounds')
        self.first=a
        fields=(None,None) if layers is None else layers
        require(len(fields)==2,'two layer profiles expected')
        args=[]
        for q in fields:
            if q is not None and (q.shape!=(shape[0],) or q.dtype!=np.float64 or not q.flags.c_contiguous):
                raise ValueError('layer profile')
            args.append(None if q is None else q.ctypes.data)
        inputs=(*shape,a,width,contrast,sigma,i,*args)
        t=perf_counter_ns()
        self.ptr=lib.band_setup(*inputs)
        if not self.ptr:
            raise ValueError(lib.band_message())
        self.p=np.empty(shape)
        self.f=np.empty((3,*shape))
        self.log=np.zeros(len(STATS))
        self.ok=False
        self.setup_ms=1e-6*(perf_counter_ns()-t)

    def close(self):
        if self.ptr:
            self.lib.band_destroy(self.ptr)
            self.ptr=None

    def __del__(self):
        self.close()

    def seed(self):
        require(self.ptr and self.ok,'missing accepted pressure')
        n=int(self.log[STATS.index('jump_faces')])
        k=np.empty(n,np.uint32)
        v=np.empty(n,np.float64)
        if self.lib.band_seed(self.ptr,k.ctypes.data,v.ctypes.data,n):
            raise ArithmeticError(self.lib.band_message())
        return k,v

    def solve(self,data,eps=EPS,cap=CAP):
        self.ok=False
        require(len(data)==3 and 0<cap<2147483647 and self.ptr,'missing data, iterations or solver')
        fields=(data[0],data[1],data[2],self.p,self.f,self.log)
        shapes=(self.shape,self.shape,(3,*self.shape),self.shape,(3,*self.shape),self.log.shape)
        args=[]
        for a,shape in zip(fields,shapes):
            if a.shape!=shape or a.dtype!=np.float64 or not a.flags.c_contiguous:
                raise ValueError("shape or layout")
            args.append(a.ctypes.data)
        if any(np.shares_memory(x,y) for x in fields[:3] for y in fields[3:]):
            raise ValueError('input aliases output')
        t=perf_counter_ns()
        code=self.lib.band_run(self.ptr,*args,eps,cap)
        elapsed=(perf_counter_ns()-t)*1e-6
        if code<0:
            raise ArithmeticError(self.lib.band_message())
        self.ok=(code==0)
        stats=dict(zip(STATS,self.log))
        stats.update(code=code,wall_ms=elapsed)
        return stats


def problem(shape,width,contrast,sigma,step=0,mode='wave',first=None):
    n,y,z=shape
    a=(n-width)//2 if first is None else first
    x=np.arange(n)[:,None,None]+.5
    Y=np.arange(y)[:,None]*(2*np.pi/y)
    Z=np.arange(z)[None,:]*(2*np.pi/z)
    t=.79*step
    h=(.56*np.sin(2*Y-3*Z+t)+.29*np.cos(3*Y+Z-1.4*t)
       +.15*np.sin(Y-4*Z+1.7*t))
    rng=np.random.default_rng(847338+step)
    if mode=='rough':
        h=rng.uniform(-1,1,(y,z))
    if mode=='flat':
        h=np.zeros_like(h)
    height=a+width/2+.499*(width-2)*h
    if mode=='diffuse':
        fraction=np.clip((x-height)+.5,0.,1.)
        rho=1+(contrast-1)*fraction
    else:
        rho=np.where(x<height,1.,float(contrast))
    if mode=='three':
        # A corrugated middle layer ending at two moving material fronts.
        # The labels are pressure coefficients only.
        require(contrast>1000 and width>=6)
        middle=(np.abs(x-height)<.9+.27*np.cos(Y-2*Z+t)) & (x>a+1) & (x<a+width-1)
        rho[middle]=1000.
    storage=np.full(shape,float(sigma))
    X=x*np.pi/n
    jet=np.tanh(x-height)
    f=np.stack((np.sin(X)*(.42*jet-.8*np.sin(Y+t)*np.cos(Z)),
                np.sin(Y)*np.cos(Z+t)+.2*np.sin(3*X-2*Z)+.22*jet,
                -.7*np.cos(Y)*np.sin(Z+t)-.12*np.cos(2*X-Y)+.11*jet))
    f+=rng.normal(size=f.shape)*.002
    f[0,-1]=0.
    return rho,storage,f


def B(f):
    v=np.roll(f[0],1,axis=0)
    v[0]=0.
    v-=f[0]
    for axis in (1,2):
        v+=np.roll(f[axis],1,axis=axis)-f[axis]
    return v


def G(p):
    d=np.stack([np.roll(p,-1,axis=a)-p for a in range(3)])
    d[0,-1]=0.
    return d


def weights(rho):
    W=np.stack([2/(rho+np.roll(rho,-1,axis=a)) for a in range(3)])
    W[0,-1]=0
    return W


def maximum(x):
    return float(np.max(np.abs(x)))


def check(data,p,f,eps=EPS):
    rho,s,u=data
    W=weights(rho)
    grad=W*G(p)
    face=maximum(u-grad-f)
    defect=maximum(B(f)-s*p)
    pressure=maximum(B(u)-B(grad)-s*p)
    require(np.isfinite(p).all() and np.isfinite(f).all(),"nonfinite output")
    require(face<=eps and defect<=eps and pressure<=eps,
            "independent full-array check",face,defect,pressure)
    return face,defect,pressure


class CheckedStep:
    """A priori choice with explicit retry. Benchmarks time each method separately."""
    def __init__(self,lib,shape,width,contrast,sigma,first=None,layers=None,primary=None):
        if primary is None:
            if contrast==1:
                primary='strip'
            elif sigma*contrast<=.2:
                primary='strip_dc'
            elif 3*width>=2*shape[0]:
                primary='mg'
            elif width<=6:
                primary='strip_lift'
            else:
                primary='strip_mg'
        self.order=tuple(dict.fromkeys((primary,'strip_mg','strip_dc','mg','strip_lift')))
        self.cache={}
        self.args=lib,shape,width,contrast,sigma
        self.kw=dict(first=first,layers=layers)
        self.history=[]

    def solve(self,data,eps=EPS,cap=CAP):
        self.history=[]
        for m in self.order:
            fresh=m not in self.cache
            if fresh:
                try:
                    self.cache[m]=Solver(*self.args,m,**self.kw)
                except ValueError as e:
                    if e.args!=(b'unsupported MG shape',):
                        raise
                    self.history.append(dict(method=m,error=str(e)))
                    continue
            obj=self.cache[m]
            detail=dict(method=m,setup_ms=obj.setup_ms if fresh else 0.)
            self.history.append(detail)
            try:
                r=obj.solve(data,eps,cap)
            except ArithmeticError as e:
                if e.args and e.args[0] in (b'preconditioner breakdown',b'curvature breakdown',
                        b'GMRES norm',b'GMRES breakdown',b'singular DC projection',
                        b'MG coarse pivot',b'MG trace scale'):
                    detail.update(error=str(e))
                    continue
                raise
            detail.update(r)
            if r['code']==0:
                try:
                    detail['independent']=check(data,obj.p,obj.f,eps)
                except ArithmeticError as e:
                    detail.update(error=str(e))
                    continue
                return obj
        raise ArithmeticError(('all pressure candidates rejected',self.history))
