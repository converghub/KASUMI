#!/usr/bin/env python3
"""Exact, independent cross-checks for run.py condition.

Builds algebraic pressure families in the unshifted variable, never the matrix
pencil. All pass/fail tests (including irrational singleton examples) use integer
or rational arithmetic. The test code is outside the Lean theorem.
"""
import csv
import dataclasses
import json
import math
import pathlib
import subprocess
import sys
import time
from fractions import Fraction as Q

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)
ROOT = pathlib.Path(__file__).resolve().parent
ZERO, ONE = Q(0), Q(1)


def check(ok, label):
    if not ok:
        raise AssertionError(label)


def window(a):
    return 1/(32*(1+(a+3)/(2*(a-1))))


def powers(f, k):
    """Newton sums for a monic polynomial f, coefficients ascending."""
    n = len(f)-1
    check(f[-1] == 1, "monic")
    s = [Q(n)]
    for j in range(1, k+1):
        c = j*f[n-j] if j <= n else ZERO
        s.append(-c-sum((f[n-t]*s[j-t] for t in range(1, min(j, n+1))), ZERO))
    return s


def dickson(n, a, b, level, origin=ZERO):
    """2 q^n T_n((x+origin-mid)/(2q)) + (-1)^n 2 q^n level."""
    mid = (a+b)/2-origin
    q = (b-a)/4
    p, r = [Q(2)], [-mid, ONE]
    for _ in range(2,n+1):
        t = [ZERO, *r]
        for i, c in enumerate(r):
            t[i] -= mid*c
        for i, c in enumerate(p):
            t[i] -= q*q*c
        p, r = r, t
    r[0] += (-1)**n*2*q**n*level
    return r


def jacobian(f):
    """(product(p_i+3), pairwise complement sum) via f(-3), f'(-3)."""
    value = sum((v*(-3)**i for i,v in enumerate(f)), ZERO)
    slope = sum((i*v*(-3)**(i-1) for i,v in enumerate(f) if i), ZERO)
    return (-1)**(len(f)-1)*value, (-1)**len(f)*slope


def raw(n, f, a, s):
    pp = powers(f,n)
    w = window(a)+s/2
    m = [Q(4*n)]
    for i in range(1,n+1):
        m.append(m[-1]+2*w*(pp[i]+3*pp[i-1]))
    return m


@dataclasses.dataclass
class Test:
    tag: str
    n: int
    a: Q
    b: Q
    s: Q
    t: Q
    eta: Q
    steps: list
    scans: list
    extra: list
    devices: list
    p1: Q
    prev: Q
    lower: Q
    upper: Q
    left: Q
    right: Q
    irrational: bool = False
    expect: str = "verified"
    literal: str = ""
    general: bool = False

    def line(self):
        if self.literal:
            return self.tag+" "+self.literal
        mode = "direct" if self.extra else "prefix"
        if self.general:
            mode = "wideDirect" if self.extra else "wide"
        return " ".join(map(str,[self.tag,mode,self.n,self.a,self.b,self.s,self.t,self.eta,
                                  len(self.steps),*self.steps,*self.scans,*self.extra,
                                  *(v for sensor in self.devices for v in sensor)]))

    def heat(self,c):
        return 4*self.t*(self.p1-5*self.n+16*self.prev/c)

    def price(self):
        return ZERO if self.irrational else (self.heat(self.left)-self.heat(self.right))/2


def ring(tag, n, pairs=(), direct=None, *, a=Q(2), b=Q(8), eta=Q(1,100000), tfrac=ONE):
    d = window(a)
    t, s = tfrac*d, d/3
    steps = [ZERO,t/13,2*t/13,10*t/13] if t else []
    p = dickson(n,a,b,ZERO)
    c, prev = jacobian(p)
    w = 2*((b-a)/4)**n
    raw0 = raw(n,p,a,s)
    left,right = -ONE, ONE
    lo,hi = (a+3)**n, (b+3)**n
    extra,devices = [], []
    if direct is not None:
        x,y = direct
        rl = raw(n,dickson(n,a,b,x),a,s)
        rr = raw(n,dickson(n,a,b,y),a,s)
        check(rl[:-1]==rr[:-1]==raw0[:-1] and x<=y, tag+" raw")
        extra = [(rl[-1]+rr[-1])/2,abs(rl[-1]-rr[-1])/2]
        lo,hi = max(lo,c+w*x),min(hi,c+w*y)
        left,right = max(left,x),min(right,y)
    for i,(k,o,x,y) in enumerate(pairs):
        check(o<=a and x<=y and -1<=x<=1 and -1<=y<=1,tag+" device")
        u,v = (powers(dickson(n,a,b,h,o),k)[k] for h in (x,y))
        if k<n:
            check(u==v,tag+" prefix")
        else:
            check(((-1)**n*(u-v)>0)==(x<y and w>0),tag+" direction")
            left,right = max(left,x),min(right,y)
        devices.append((k,o,d*(i%6)/5,(u+v)/2,abs(v-u)/2))
    check(jacobian(dickson(n,a,b,left))==(c+w*left,prev),tag+" jacobian")
    absent = left>right and w>0
    return Test(tag,n,a,b,s,t,eta,steps,raw0[:-1],extra,devices,-p[-2],prev,
                lo,hi,c+w*left,c+w*right,expect="absent" if absent else "verified")


def demo(tag, devices):
    o = ring(tag,2)
    return dataclasses.replace(o,s=ZERO,scans=[Q(8),Q(58,7)],steps=[o.t],devices=devices)


def suite():
    # p = 5+-d, z=d^2 in [0,9]. Two noisy channels observe opposite sides.
    u = (2,0,0,51,1)             # 50 + 2z in [50,52]
    v = (3,0,Q(1,112),400,120)  # 250 + 30z in [280,520]
    yield demo("none",[])
    yield dataclasses.replace(demo("k2",[u]),left=Q(63))
    yield dataclasses.replace(demo("k3",[v]),right=Q(63))
    yield dataclasses.replace(demo("both",[u,v]),left=Q(63),right=Q(63))
    yield dataclasses.replace(demo("both_swap",[v,u,u,v]),left=Q(63),right=Q(63))
    yield dataclasses.replace(demo("gap",[u,(3,0,0,401,120)]),expect="absent")
    yield dataclasses.replace(demo("almost_gap",[u,(3,0,0,400+Q(1,2**29),120)]),expect="absent")
    # z^2+150z=150 => C=139-sqrt(5775). No rational point fits.
    den = 2**210
    q = math.isqrt(5775*den**2)
    l,h = Q(139)-Q(q+1,den),Q(139)-Q(q,den)
    check((139-h)**2<5775<(139-l)**2,"surd")
    iv = (4,0,0,1550,0)
    for name,devices in [
            ("irrational",[iv]),
            ("surd_touch",[(4,0,0,1400,150),(4,0,0,1700,150),u]),
            ("surd_repeat",[iv,iv,(2,-3,0,130,10)])]:
        yield dataclasses.replace(demo(name,devices),left=l,right=h,irrational=True)
    iv2 = (4,0,0,1664,0)
    q = math.isqrt(2*den**2)
    ll,hh = Q(139)-54*Q(q+1,den),Q(139)-54*Q(q,den)
    check((139-hh)**2<2*54**2<(139-ll)**2,"surd2")
    yield dataclasses.replace(demo("surd2",[iv2]),left=ll,right=hh,irrational=True)
    for bits in (3,16,38):
        q = math.isqrt(5775*2**(2*bits))
        zlo,zhi = Q(q,2**bits)-75,Q(q+1,2**bits)-75
        for cut,above in ((zlo,False),(zhi,True)):
            # z <= cut
            name = "surd_{}_{}".format("in" if above else "out",bits)
            yield dataclasses.replace(demo(name,[iv,(2,0,0,50+cut,cut)]),
                left=l,right=h,irrational=True,expect="verified" if above else "absent")
    for n in (2,3,4,5,6,8):
        yield ring(f"all{n}",n)
        yield ring(f"cut{n}",n,[
             (0,0,0,0),(n-1,-1,0,1),(2*n+3,-3,Q(-1,3),1),(2*n+1,2,-1,Q(2,5))])
        yield ring(f"fix{n}",n,[(n+4,1,0,0)],direct=(-1,1))
        yield ring(f"bad{n}",n,[(n+1,-3,0,1),(2*n,2,-1,Q(-1,7))],direct=(-1,1))
    yield ring("direct_cut",4,[(8,-3,Q(-4,5),Q(1,5))],direct=(Q(-1,4),Q(3,4)))
    yield ring("direct_absent",3,[(16,1,-1,0)],direct=(Q(1,16),1))
    yield ring("direct_fix",2,[(4,-3,-1,1)],direct=(0,0))
    yield ring("zero_time",3,[(7,2,-1,1)],tfrac=ZERO)
    yield ring("zero_span",4,[(10,2,0,1)],b=Q(2))
    yield ring("tiny_eta",2,[(11,2,-1,0)],eta=Q(1,2**50))
    yield ring("tiny_window",3,[(8,0,-1,1)],a=1+Q(1,1000000))
    yield ring("wide_window",3,[(16,2,-1,Q(1,3))],b=Q(1000))
    yield ring("large_degree",3,[(99,-3,-1,1),(137,0,-1,Q(1,3)),(201,2,0,1)])
    yield ring("long_list",3,[(j,1,-1 if j%2 else 0,0 if j%2 else 1) for j in range(26)])
    yield ring("fractional",5,[(18,Q(-1,7),Q(-1,5),Q(1,6))],a=Q(9,8),b=Q(43,7))
    for n in (2,3,5):
        o = ring(f"wrong{n}",n,[(n-1,2,0,0)])
        k,p,t,c,e = o.devices[0]
        yield dataclasses.replace(o,devices=[(k,p,t,c+1,e)],expect="absent")
    # A third-degree prefix, centered sixth moment. Two disconnected products.
    n3 = ring("disconnected",3)
    a,b = [Q(3),Q(6),Q(6)],[Q(4),Q(4),Q(7)]
    m = math.prod((p+3 for p in a),start=ONE)
    M = math.prod((p+3 for p in b),start=ONE)
    check((m,M)==(486,490) and (m+M)/2==488,"split products")
    for xs in (a,b):
        check(sum(xs)==15 and sum(p*p for p in xs)==81,"prefix split")
        check(sum((p-5)**6 for p in xs)==66,"sixth split")
    yield dataclasses.replace(n3,s=ZERO,scans=[Q(12),Q(87,7),Q(411,28)],
        devices=[(6,5,0,66,0)],expect="domain")
    # Origin above the allowed range invalidates the direction proof.
    base = demo("invalid",[])
    for tag,change in [
        ("interior",dict(devices=[(4,5,0,2,0)])),
        ("negative",dict(devices=[(2,0,0,0,-1)])),
        ("late",dict(devices=[(2,0,1,0,0)])),
        ("negative_time",dict(devices=[(2,0,-1,0,0)])),
        ("bad_clock",dict(steps=[base.t/2])),
        ("bad_step",dict(steps=[-base.t,2*base.t])),
        ("bad_a",dict(a=Q(1))),("bad_b",dict(b=Q(1))),
        ("bad_eta",dict(eta=ZERO)),("bad_s",dict(s=Q(-1))),
        ("bad_count",dict(scans=[Q(9),Q(58,7)])),("too_short",dict(n=1,scans=[Q(4)])),
        ("bad_extra",dict(extra=[0,-1]))]:
        yield dataclasses.replace(base,tag=tag,expect="domain",**change)
    for i,txt in enumerate(["prefix 2 2 8 0 0 1 0 8 58/7 2 0 0 52 1/0",
                            "prefix 2 2 8 0 0 1 0 8 58/7 -2 0 0 52 1",
                            "prefix 2 2 8 0 0 1 0 8", "direct 2 2 8 0 0 1 0 8 58/7",
                            "pick 2 2 8 0 0 1 0 8 58/7 ? 0","pickDirect 2 2 8 0 0 1 0 8 58/7 9 0 ! 1",
                            "prefix 2 2 8 0 0 1 0 8 58/7 ?","wide 2 2 8 0 0 1 0 8 58/7 ! 1 2"]):
        yield dataclasses.replace(base,tag=f"syntax{i}",expect="malformed",literal=txt)



def order_by_bernstein(n,k,p):
    """Determine monotonicity independently on the whole [-1,1] level range.

    Interpolate the shifted moment in t=(level+1)/2 using k+1 rational
    samples. Its degree is at most k since every Newton step multiplies
    by at most one affine coefficient. Ordered Bernstein coefficients
    certify the derivative sign everywhere, including repeated roots.
    """
    if not k:
        return 0
    samples = [powers(dickson(n,Q(2),Q(8),2*Q(i,k)-1,p),k)[k] for i in range(k+1)]
    delta, coeff, basis = samples[:], [ZERO]*(k+1), [ONE]
    for j in range(k+1):
        for i,r in enumerate(basis):
            coeff[i] += delta[0]*r
        basis = [(k*x-j*y)/(j+1) for x,y in zip([ZERO]+basis,basis+[ZERO])]
        delta = [v-u for u,v in zip(delta,delta[1:])]
    beta = [sum((coeff[j]*math.comb(i,j)/math.comb(k,j) for j in range(i+1)),ZERO)
            for i in range(k+1)]
    check((beta[0],beta[-1])==(samples[0],samples[-1]),(n,k,p,"interpolation"))
    sign = (beta[-1]>beta[0])-(beta[-1]<beta[0])
    check(all((v-u)*sign>=0 and (sign or v==u) for u,v in zip(beta,beta[1:])),(n,k,p,beta))
    return sign


def shifted(tag,n,spec,direct=None):
    case = ring(tag,n,direct=direct,eta=Q(1,1000))
    f = dickson(n,case.a,case.b,ZERO)
    c = jacobian(f)[0]
    w = 2*((case.b-case.a)/4)**n
    left,right = case.left,case.right
    devices = []
    for i,(k,p,x,y) in enumerate(spec):
        check(-1<=x<=y<=1,(tag,k,p,x,y))
        u,v = (powers(dickson(n,case.a,case.b,h,p),k)[k] for h in (x,y))
        sign = order_by_bernstein(n,k,p)
        if sign:
            check((v-u)*sign>=0 and (u!=v or x==y),tag+" orientation")
            left,right = max(left,c+w*x),min(right,c+w*y)
        else:
            check(u==v,tag+" flat")
        devices.append((k,p,case.t*(i%4)/3,(u+v)/2,abs(v-u)/2))
    return dataclasses.replace(case,devices=devices,general=True,left=left,right=right,
                               expect="absent" if left>right else "verified")


def directional_cases():
    twin = [(2,0,0,51,1),(2,0,Q(1,112),60,8)]
    yield dataclasses.replace(demo("twins",twin),left=Q(63),right=Q(63))
    yield shifted("flipped2",2,[(7,7,Q(-2,5),1),(11,5,0,0),(8,8,-1,Q(1,7))])
    yield shifted("flat2",2,[(9,5,0,0),(99,5,0,0),(0,7,0,0)])
    yield shifted("gap2",2,[(5,6,0,1),(9,7,-1,Q(-1,3))])
    yield shifted("flipped3",3,[(3,6,-1,1),(4,5,0,0),(5,6,-1,Q(1,4)),
        (7,5,Q(-2,3),1),(8,9,Q(-1,4),1),(6,8,-1,Q(1,2))])
    yield shifted("gap3",3,[(6,9,0,1),(4,7,-1,Q(-1,2))])
    yield shifted("flipped4",4,[(7,6,Q(-4,5),1),(9,9,-1,Q(1,5)),
        (8,5,Q(-1,2),1)],direct=(Q(-3,4),Q(3,4)))
    yield shifted("flipped5",5,[(8,6,Q(-4,5),1),(7,5,-1,Q(1,5))])


def wide_cases():
    """Include disconnected sets with several components and outside origins."""
    q2 = demo("q2",[])
    q3 = dataclasses.replace(ring("q3",3),s=ZERO,scans=[Q(12),Q(87,7),Q(411,28)],steps=[q2.t],
                             p1=Q(15),prev=Q(189),left=Q(486),right=Q(490))
    def task(o,mode,tag,tail,left=None,right=None,status="verified",irr=False):
        words = o.line().split()
        cmd = " ".join([mode,*words[2:]]+tail.split())
        return dataclasses.replace(o,tag=tag,literal=cmd,
            left=o.left if left is None else Q(left),right=o.right if right is None else Q(right),
            expect=status,irrational=irr)

    yield task(q2,"wide","reverse","3 10 0 -310 30",61,63)
    yield task(q2,"wide","inner","4 5 0 2 0",63,63)
    # N=3, (M0,M1,M2) determines p-5 with power sums 0,6.
    # Product C=488+prod(p-5), 486<=C<=490. Every value in this interval
    # occurs by the cubic T3. The sixth power sum equals 54+3(C-488)^2.
    yield task(q3,"wide","split","6 5 0 66 0")  # exactly 486 and 490
    yield task(q3,"wide","two_islands","6 5 0 123/2 9/2")  # [486,487] U [489,490]
    yield task(q3,"wide","cubic_pick","6 5 0 123/2 9/2 3 5 1/112 -5 4",486,487)
    yield task(q3,"wide","center","6 5 0 54 0",488,488)
    yield task(q3,"wide","narrow","6 5 0 57 0",487,489)
    yield task(q3,"wide","no_center","6 5 0 53 0",status="absent")
    yield task(q3,"wide","no_pair","6 5 0 66 0 3 5 0 0 1",status="absent")
    yield task(q3,"wide","outside_psd","6 5 0 67 0",status="absent")
    yield task(q3,"wide","wrong_time","6 5 1 54 0",status="domain")
    yield task(q3,"wide","wrong_radius","6 5 0 54 -1",status="domain")
    direct = ring("direct",2,direct=(Q(1,3),ONE))
    check((direct.left,direct.right)==(61,64),"direct bounds")
    yield task(direct,"wideDirect","above_direct","3 10 0 -340 30",61,62)
    yield task(direct,"wideDirect","above_missing","3 10 0 -400 30",status="absent")
    p2 = "2@0@0"
    p3 = "3@0@1/112"
    z = f"{p2} -50 + 1/2 *"
    a,b = f"{p2} -54 + 1/2 *",f"{p3} -310 + 1/30 *"
    unit = f"{z} -1 +"
    u,v = f"{z} -1 +",f"{p3} -340 + 1/30 *"
    square = lambda expr: f"{expr} {expr} *"
    yield task(q2,"mix","ellipse",f"1 1 {square(a)} {square(b)} + .",61,63)
    yield task(q2,"mix","correlated",f"2 2 {square(u)} {square(v)} + {u} {v} * + .",61,63)
    yield task(q2,"mix","zero_product",f"0 0 {u} {v} * .",61,63)
    yield task(q2,"mix","pick_product",f"0 0 {u} {v} * . 3 1 {z} .",61,61)
    yield task(q2,"mix","zero_absent",f"0 0 {u} {v} * . 2 1/2 {z} .",status="absent")
    yield task(q2,"mix","quad_touch",f"0 0 {square(square(unit))} .",63,63)
    den = 2**210
    root = math.isqrt(2*den**2)
    yield task(q2,"mix","sqrt2",f"2 0 {square(z)} .",Q(64)-Q(root+1,den),Q(64)-Q(root,den),irr=True)
    yield task(direct,"mixDirect","mixed_direct",f"0 0 {u} {v} * .",61,63)
    yield task(q2,"mix","constant","42 0 6 7 * .",55,64)
    yield task(q2,"mix","constant_no","41 0 6 7 * .",status="absent")
    yield task(q2,"mix","late_expr","2 0 0@0@1 .",status="domain")
    yield task(q2,"mix","negative_error","1 -1 2@0@0 .",status="domain")
    # Realise any finite union of disjoint closed subsets by sign.
    for name,intervals in [
      ("islands",[(0,1),(2,3),(5,6),(7,8)]),
      ("points",[(1,1),(2,2),(3,3),(4,4),(7,7)]),
      ("touch_and_span",[(0,0),(1,3),(4,4),(6,8),(9,9)])]:
        factor = lambda x: f"{z} {-x} +"
        expr = "1 "+" ".join(f"{factor(l)} {factor(r)} * *" for l,r in intervals)
        bound = Q(81**len(intervals),2)
        yield task(q2,"mix",name,f"{-bound} {bound} {expr} .",64-intervals[-1][1],64-intervals[0][0])
    for i,tail in enumerate(["0 0 + .","0 0 2@0 .","0 0 1 1 .","0 0 1","0 0 .","0 0 -1@0@0 ."]):
        yield task(q2,"mix",f"expr_syntax{i}",tail,status="malformed")



def support_cases():
    """The family in ConditionIrreducible. The true feasible extrema after
    deletion are known analytically, independently of the bisection solver.
    """
    for m in (0,1,2,3,4,8,16,32):
        o = dataclasses.replace(ring("n3",3),s=ZERO,scans=[Q(12),Q(87,7),Q(411,28)],
            steps=[Q(1,112)],p1=Q(15),prev=Q(189),eta=Q(1,100000))
        offsets = [Q(i+1,32*(m+1)) for i in range(m+1)]
        centers = [15*r+10*r**3 for r in offsets]
        d = centers[0]
        loss = 54*d/(488*489)
        check(all(d<=v-u<2*d for u,v in zip(centers,centers[1:])) and
              0<d<=centers[-1]<Q(1,2),"interval cover")
        sensors = [(3,5,0,3*centers[-1]/2,3*centers[-1]/2)]
        for r,v in zip(offsets,centers):
            base = 54+270*r*r+90*r**4+3*r**6-3*v*v
            sensors.append((6,5+r,0,base+3*(1+d*d)/2,3*(1-d*d)/2))
        check(all(s[-1]>0 for s in sensors),"positive widths")
        deletions = range(m+2) if m<9 else [0,1,m//2+1,m+1]
        for index in [-1,*deletions]:
            if index<0:
                label = "complete"
                low = high = ZERO
                subset = sensors
            elif index==0:
                label = "no_cap"
                low,high = centers[-1]-1,centers[0]+1
                subset = sensors[1:]
            else:
                label = f"no_{index-1}"
                low,high = ZERO,centers[-1] if index>m else centers[index]-d
                subset = sensors[:index]+sensors[index+1:]
            tag = f"family{m}_{label}"
            task = dataclasses.replace(o,tag=tag,left=488+low,right=488+high,devices=subset)
            check((task.price()==0 if index<0 else loss<=task.price()),tag+" loss")
            # Independently evaluate the actual cubic and sixth moments by
            # Newton recurrence in p-origin at both predicted extrema.
            for delta in (low,high):
                for k,origin,t,center,err in subset:
                    # y=p-5 obeys y^3 - 3 y - delta = 0.
                    a = Q(origin)-5
                    f = [a**3-3*a-delta,3*a*a-3,3*a,ONE]
                    check(abs(powers(f,k)[k]-center)<=err,tag+" endpoint")
            yield dataclasses.replace(task,literal=task.line().split(" ",1)[1].replace("prefix ","wide ",1))


def strip_cases():
    """Single common radius and single-order readings. Every deletion matters.
    For gate deletion alone an extra direct interval clips the two irrational
    outermost candidates. This can only improve the error bound for the
    reduced measurement set and still leaves the explicit escaping train.
    """
    v = lambda r: 15*r+10*r**3
    s,b,w = [v(x) for x in [Q(1,64),Q(1,32),Q(3,32)]]
    err = 3*((w+s)**2-(w-b)**2)/2
    check(err==Q(94061547675,34359738368),"common error")
    check(2*s<Q(1,2) and b<Q(1,2) and 2*w-b>2 and
          1<2*err/3<4-s*s and 54*s/489**2>Q(1,20000),"constants")
    a,c = (2,5,0,8-err,err),(2,5+Q(3,32),0,8+2*Q(3,32)**2+err,err)
    for tag,dev,lo,hi in [("complete",[a,c],Q(60),Q(60)),
            ("no_lower",[c],60-err,Q(60)),("no_upper",[a],Q(60),60+err)]:
        case = dataclasses.replace(demo("uniform2_"+tag,dev),general=True,left=lo,right=hi)
        check(case.price()==0 if tag=="complete" else case.price()>Q(1,20000),tag+" two")
        yield case
    slot = lambda r,d: (6,5+r,ZERO,54+270*r*r+90*r**4+3*r**6-3*v(r)**2+3*d*d+err,err)
    def raw3(delta):
        return raw(3,[-110-delta,Q(72),Q(-15),ONE],Q(2),ZERO)
    for m in (0,1,2,4,8,16):
        window3 = [Q(12),Q(87,7),Q(411,28)]
        case = dataclasses.replace(ring("base",3),general=True,s=ZERO,scans=window3,
            steps=[Q(1,112)],p1=Q(15),prev=Q(189),eta=Q(1,100000))
        h = Q(1,64*(m+1))
        d = v(h)
        origins = [(m+i+1)*h for i in range(m+2)]
        centers = [v(r) for r in origins]
        check(centers[0]==s and centers[-1]==b and d<=s and
              all(d<=z-y<2*d for y,z in zip(centers,centers[1:])),"uniform spacing")
        sensors = [slot(Q(3,32),w-b),slot(ZERO,s)]+[slot(r,d) for r in origins]
        check(len({f[1] for f in sensors})==m+4 and
              all(k==6 and 5<=p<=5+Q(3,32) and t==0 and e==err for k,p,t,_,e in sensors),
              "distinct common channels")
        removed = range(m+4) if m<=4 else [0,1,2,2+m//2,m+3]
        for i in [-1,*removed]:
            task = case
            chosen = sensors if i<0 else sensors[:i]+sensors[i+1:]
            name = "complete" if i<0 else f"no_{i}"
            if i<0:
                low = high = -s
            elif i==0:
                low,high = -2*s,-s
                x,y = raw3(low),raw3(b)
                check(x[:-1]==y[:-1]==window3,"direct prefix")
                task = dataclasses.replace(case,lower=488+low,upper=488+b,
                    extra=[(x[-1]+y[-1])/2,abs(y[-1]-x[-1])/2])
            elif i==1:
                low,high = -s,s-d
            else:
                low,high = -s,b if i==m+3 else centers[i-1]-d
            tag = f"strip{m}_{name}"
            task = dataclasses.replace(task,tag=tag,left=488+low,right=488+high,devices=chosen)
            check(task.price()==0 if i<0 else task.price()>Q(1,20000),tag+" fixed gap")
            escape = -s if i<0 else -2*s if i==0 else ZERO if i==1 else centers[i-2]
            check(low<=escape<=high and (i<0 or abs(escape+s)>=s),tag+" escape")
            for delta in (low,high,escape):
                for j,(k,p,t,center,radius) in enumerate(sensors):
                    x = p-5
                    value = powers([x**3-3*x-delta,3*x*x-3,3*x,ONE],k)[k]
                    valid = abs(value-center)<=radius
                    if j!=i or delta==escape:
                        check(valid==(j!=i),tag+" endpoint")
            yield task


def integrals(o,order):
    density = (4+3*o.b)/2
    budget = 1/density
    m = math.ceil((o.n+1)*budget/o.eta)
    check(14**order<=m<14**(order+1),o.tag+" series order")
    x = [128*h/(17*density) for h in o.steps]
    # exp(-2 x)(1+x)/(1-x) = 1 + sum(j>=3) a_j x^j
    coef = [ONE,ZERO,ZERO]
    for j in range(3,order+1):
        coef.append(((j-2)*coef[j-2]+2*coef[j-3])/j)
    lower = upper = implicit = predicted = ONE
    for v in x:
        poly = sum((c*v**j for j,c in enumerate(coef[:order+1])),ZERO)
        z = poly*(1-v)
        lower *= z/(1+v)
        upper *= (z+v**(order+1))/(1+v)
        implicit /= (1+v)**2
        predicted *= (1-v)**2
    # Independent alternating Taylor estimates for the exact exponential.
    u = 2*sum(x,ZERO)
    check(0<=u<1,o.tag+" range")
    exact_lo = term = ONE
    for j in range(1,2*order+10):
        term *= -u/j
        exact_lo += term
    check(lower<=exact_lo<=exact_lo-term<=upper,o.tag+" true FV")
    return tuple(budget*(1-p) for p in (upper,lower,implicit,predicted))


def probes(o):
    if o.expect != "verified":
        return []
    price = o.price()
    if o.tag.startswith(("strip","uniform2_")):
        return [ZERO,Q(1,20000),price]
    if o.tag.startswith("family"):
        m = int(o.tag.split("_",1)[0][6:])
        x = Q(1,32*(m+1))
        loss = 54*(15*x+10*x**3)/(488*489)
        return [ZERO,loss/2,price]
    if o.tag in ("both","surd_touch","direct_cut","fix5","cut3","tiny_eta"):
        d = Q(1,2**68)
        return [-1,ZERO,price-d,price,price+d,ONE]
    return [-1,ZERO,price,ONE]


def validate(o, fields, queries=True):
    check(fields[0]==o.tag and fields[1]==o.expect,(o.tag,o.expect,fields[:3]))
    out = dict(tag=o.tag,status=o.expect,n=o.n,degree=max((v[0] for v in o.devices),default=-1),
        channels=len(o.devices),irrational=int(o.irrational),eta=str(o.eta),rounds="",order="",
        existence="",l="",u="",risk="",joint="",ratio="",raw_width="")
    if o.expect == "absent":
        if o.general or o.literal.startswith(("wide ","wideDirect ","mix ","mixDirect ")):
            check(len(fields)==2,fields[:3])
            return out
        check(len(fields)==3 and int(fields[2])>=0,fields[:3])
        out["existence"] = int(fields[2])
        return out
    if o.expect != "verified":
        check(len(fields)==2,fields[:3])
        return out
    qs = probes(o) if queries else []
    check(len(fields)==24+len(qs),(o.tag,len(fields)))
    for R,record in zip(qs,fields[24:]):
        d,depth = record.split("/")
        expected = "GT" if R<o.price() else "LT" if o.price()<R else "EQ"
        check(d==expected and int(depth)>=0,(o.tag,R,d,expected))
    fields = fields[:24]
    k,order = map(int,fields[2:4])
    low,high,r,s,j,P,S,F,X,Y,Z,fl,fh,B,V,l,u,x,y = map(Q,fields[4:-1])
    work = int(fields[-1])
    check(o.lower<=l<=o.left<=o.right<=u<=o.upper,o.tag+" enclosure")
    check(o.lower<=x<=y<=o.upper and x<=o.right and o.left<=y,o.tag+" witness")
    if o.general or o.literal.startswith(("wide ","wideDirect ","mix ","mixDirect ")):
        check(work==k and x==l and x<=o.left<=y,o.tag+" left witness")
    check((y-x)*2**work == (o.upper-o.lower if work else 0),o.tag+" witness width")
    gain = 64*o.t*o.prev/(o.a+3)**(2*o.n)
    width = o.upper-o.lower
    check(k==max(1, math.ceil(gain*width/o.eta).bit_length()),o.tag+" depth")
    check((o.left-l)*2**k<=width and (u-o.right)*2**k<=width,o.tag+" product error")
    check((low,high)==(o.heat(u),o.heat(l)),o.tag+" heat")
    check(low<=o.heat(o.right)<=o.heat(o.left)<=high,o.tag+" attainable heat")
    check(max(o.heat(o.right)-low,high-o.heat(o.left))<o.eta,o.tag+" endpoint error")
    check(2*S==low+high and 2*r==high-low,o.tag+" center")
    check((fl,fh,B,V)==integrals(o,order),o.tag+" method")
    check(2*s==o.n*(fh-fl) and 0<=2*s<o.eta,o.tag+" discretization")
    check(j==max(r,s),o.tag+" joint")
    risk = o.price()
    check(0<=j-risk<o.eta,o.tag+" excess")
    G = 4*o.t*(o.p1+3*o.n)
    check(P+S+F==G and F==16*o.n*o.t,o.tag+" physical")
    check(2*(X+G)==o.n*(fl+fh) and G+X+Y==o.n*B and Z==o.n*(V-B),o.tag+" errors")
    check(P+S+F+X+Y+Z==o.n*V,o.tag+" balance")
    out.update(rounds=k,order=order,existence=work,l=str(l),u=str(u),risk=str(risk),joint=str(j),
               ratio=float((j-risk)/o.eta),raw_width=float(high-low))
    return out


def extra_queries(cases):
    for o in cases:
        if o.tag in ("none","both","irrational","surd2","direct_cut","fix3","zero_time","split","zero_product","sqrt2"):
            yield (dataclasses.replace(o,tag="at_"+o.tag),o.price())
            yield (dataclasses.replace(o,tag="under_"+o.tag),o.price()-Q(1,2**23))
            yield (dataclasses.replace(o,tag="over_"+o.tag),o.price()+Q(1,2**23))


def check_strict(case,cap,fields):
    check(case.tag==fields[0],case.tag)
    if cap<=case.price():
        check(fields[1:]==["unattainable"],case.tag+" decline")
        return dict(tag=case.tag,answer="unattainable",eta="",cap=str(cap),joint="")
    check(len(fields)==26 and fields[-2]=="strict",case.tag+" format")
    delta = Q(fields[-1])
    check(0<delta<=case.eta,case.tag+" refinement")
    rec = validate(dataclasses.replace(case,eta=delta),fields[:24],queries=False)
    check(Q(rec["joint"])<cap,case.tag+" strict limit")
    return dict(tag=case.tag,answer="strict",eta=str(delta),cap=str(cap),joint=rec["joint"])


def pick_cases(cases):
    tags = {"none","k2","k3","both","both_swap","gap","almost_gap","irrational",
            "surd_touch","surd_repeat","cut2","cut3","cut6","bad2","wrong2",
            "direct_fix","direct_absent","direct_cut","zero_span","zero_time",
            "tiny_eta","long_list","disconnected","bad_clock","bad_extra","negative"}
    tags |= {o.tag for o in directional_cases()}
    chosen = [o for o in cases if o.tag in tags]
    check(len(tags)==len(chosen),"selection cases")
    return chosen


def pick_line(o):
    mode = "pickDirect" if o.extra else "pick"
    return " ".join(["pick_"+o.tag,mode,*o.line().split()[2:]])


def check_pick(o,fields):
    check(fields[0]=="pick_"+o.tag,o.tag)
    if o.expect=="domain":
        check(fields[1:]==["domain"],o.tag+" invalid")
        return None
    count = 2 if o.devices else 0
    check(len(fields)==3+5*count and fields[1:3]==["picked",str(count)],o.tag+" size")
    selected = []
    for i in range(3,len(fields),5):
        device = (int(fields[i]),*map(Q,fields[i+1:i+5]))
        check(device in o.devices,o.tag+" membership")
        selected.append(device)
    if o.tag in ("both","gap","almost_gap","surd_touch","twins") or o.tag.startswith("cut"):
        start = 2 if o.tag.startswith("cut") else 0
        check(selected==o.devices[start:start+2],o.tag+" active")
    if o.tag=="both_swap":
        check(selected==o.devices[1::-1],o.tag+" reversed")
    if o.tag=="long_list":
        k,j = (f[0] for f in selected)
        check(k>=o.n and j>=o.n and k%2==0 and j%2==1,"long_list active")
    return dataclasses.replace(o,tag="replay_"+o.tag,devices=selected)


def replay_selected(dst,rows):
    requests = "".join(o.line()+(" ? "+" ".join(map(str,probes(o))) if probes(o) else "")+"\n" for o in rows)
    (dst/"replay.txt").write_text(requests)
    with (dst/"returned.txt").open("w") as f:
        subprocess.run([sys.executable,str(ROOT.parent/"run.py"),"condition"],cwd=ROOT,
                       input=requests,text=True,stdout=f,check=True,timeout=1800)
    outputs = (dst/"returned.txt").read_text().splitlines()
    check(len(outputs)==len(rows),("replay",len(rows),len(outputs)))
    records = [validate(o,line.split()) for o,line in zip(rows,outputs)]
    with (dst/"replay.csv").open("w",newline="") as f:
        w = csv.DictWriter(f,fieldnames=list(records[0]))
        w.writeheader()
        w.writerows(records)


def main(dst):
    dst.mkdir(parents=True,exist_ok=True)
    cases = list(suite())+list(wide_cases())+list(support_cases())+list(directional_cases())+list(strip_cases())
    check(len(cases)==len({x.tag for x in cases}),"duplicate")
    inputs = "".join(o.line()+(" ? "+" ".join(map(str,probes(o))) if probes(o) else "")+"\n" for o in cases)
    extras = list(extra_queries(cases))
    inputs += "".join(o.line()+" ! "+str(R)+"\n" for o,R in extras)
    pickers = pick_cases(cases)
    inputs += "".join(pick_line(o)+"\n" for o in pickers)
    (dst/"requests.txt").write_text(inputs)
    tic = time.monotonic()
    with (dst/"results.txt").open("w") as f:
        subprocess.run([sys.executable,str(ROOT.parent/"run.py"),"condition"],cwd=ROOT,
                       input=inputs,text=True,stdout=f,check=True,timeout=1800)
    outputs = (dst/"results.txt").read_text().splitlines()
    check(len(outputs)==len(cases)+len(extras)+len(pickers),
          (len(outputs),len(cases),len(extras),len(pickers)))
    selected = [check_pick(o,line.split()) for o,line in zip(pickers,outputs[-len(pickers):])]
    selected = [o for o in selected if o is not None]
    replay_selected(dst,selected)
    elapsed = time.monotonic()-tic
    strict = [check_strict(o,R,line.split()) for (o,R),line in zip(extras,outputs[len(cases):])]
    with (dst/"strict.csv").open("w",newline="") as f:
        w = csv.DictWriter(f,fieldnames=list(strict[0]))
        w.writeheader()
        w.writerows(strict)
    outputs = outputs[:len(cases)]
    rows = [validate(o,line.split()) for o,line in zip(cases,outputs)]
    with (dst/"audit.csv").open("w",newline="") as f:
        w = csv.DictWriter(f,fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)
    by_tag = {o.tag:o for o in cases}
    check(by_tag["both"].price()==by_tag["both_swap"].price()==0 and
          min(by_tag["k2"].price(),by_tag["k3"].price())>0,"synergy")
    ok = [r for r in rows if r["status"]=="verified"]
    summary = dict(size=len(rows)+len(strict)+len(pickers)+len(selected),strict_queries=len(strict),
        selection_cases=len(pickers),selection_replays=len(selected),
        replay_queries=sum(len(probes(o)) for o in selected),
        strict_synthesis=sum(r["answer"]=="strict" for r in strict),elapsed=round(elapsed,3),peak_degree=max(r["degree"] for r in ok),
        peak_length=max(r["n"] for r in ok),peak_count=max(r["channels"] for r in ok),
        max_ratio=max(r["ratio"] for r in ok),max_rounds=max(r["rounds"] for r in ok),
        max_existence=max(r["existence"] for r in rows if r["existence"]!=""),
        counts={s:sum(r["status"]==s for r in rows) for s in ("verified","absent","domain","malformed")},
        irrational=sum(r["irrational"] for r in ok),
        family_cases=sum(r["tag"].startswith("family") for r in ok),
        uniform_cases=sum(r["tag"].startswith(("strip","uniform2_")) for r in ok),
        exact_queries=sum(len(probes(o)) for o in cases),
        decision_depth=max(int(x.split("/")[1]) for row in outputs for x in row.split()[24:]))
    (dst/"summary.json").write_text(json.dumps(summary,indent=2)+"\n")
    print(json.dumps(summary,sort_keys=True))


if __name__ == "__main__":
    main(pathlib.Path(sys.argv[1]) if len(sys.argv)>1 else ROOT.parent/"build"/"condition-cases")
