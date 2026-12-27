#!/usr/bin/env python3
"""Independent exact-rational checks for the cubic window solver.

The decision oracle compares the target with the balanced contact, using
polynomial gcd and monotone isolation. It never runs the solver's signed
square test. All comparisons and measurement checks use fractions.
"""
from __future__ import annotations

import argparse
import sys
import random
import subprocess
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path

ROOT = Path(__file__).resolve().parent
QUARTER, HALF = Q(1,4), Q(1,2)


def require(test, msg):
    if not test:
        raise AssertionError(msg)


def frac(x):
    a = Q(x)
    return f"{a.numerator}/{a.denominator}"


def poly(a, x):
    y = Q()
    for c in reversed(a):
        y = y*x+c
    return y


def trimmed(p):
    p = list(p)
    while p and not p[-1]:
        p.pop()
    return p


def remainder(p, q):
    r = trimmed(p)
    while len(r) >= len(q):
        z, shift = r[-1]/q[-1], len(r)-len(q)
        for j, c in enumerate(q):
            r[j+shift] -= z*c
        r = trimmed(r)
    return r


def gcd(p, q):
    p, q = trimmed(p), trimmed(q)
    while q:
        p, q = q, remainder(p,q)
    return p


def crest(u):
    return u*u*(Q(3,2)-2*u)


def balance(h):
    # Crest minus symmetric center drop as a polynomial in u.
    return [h*(h*h-3)/4,3*h,Q(3,2)-3*h,Q(-2)]


@lru_cache(None)
def allowed(h, A):
    """Whether the full oscillation fits A, via the three minimum regimes."""
    h, A = Q(h), Q(A)
    require(h > 0, h)
    if h >= HALF:
        return A >= Q(1,16)
    if 9-19*h >= 0 and (9-19*h)**2 >= 24:
        return A >= Q(3,8)*h*(1-h)**2
    lo, hi = Q(0), min(h, QUARTER)
    f, g = balance(h), [-A,Q(0),Q(3,2),Q(-2)]
    require(poly(f,lo)<0<poly(f,hi), (h,A,f))
    # The unique root in (lo, hi) is simple. A common factor changes sign
    # there exactly at equality. This also covers exact irrational contacts
    # whenever they correspond to a rational value.
    divisor = gcd(f,g)
    if len(divisor)>1 and poly(divisor,lo)*poly(divisor,hi)<0:
        return True
    while True:
        if crest(hi) <= A:
            return True
        if crest(lo) >= A:
            return False
        mid = (lo+hi)/2
        value = poly(f,mid)
        if not value:
            return crest(mid) <= A
        if value < 0:
            lo = mid
        else:
            hi = mid


def feasible(mode,d,B):
    k = 1 if mode == "direct" else 2
    return allowed(k*d,k*B)


def bracket(mode, d, steps):
    lo, hi = Q(0), Q(1,16 if mode == "direct" else 32)
    for _ in range(steps):
        m = (lo+hi)/2
        if feasible(mode,d,m):
            hi = m
        else:
            lo = m
    require(not feasible(mode,d,lo) and feasible(mode,d,hi), ("bracket",mode,d,steps))
    return lo,hi,hi-lo


def fit(mode,d,B):
    # Fit the linear coefficient to the signed central difference.
    h,A = (d,B) if mode=="direct" else (2*d,2*B)
    if h>HALF:
        h,A = HALF,Q(1,16)
    x,y = (1-h)/2,(1+h)/2
    f = (Q(0),Q(0),Q(-3,2),Q(1))
    c = (poly(f,x)-poly(f,y)-A)/(y-x)
    p = (Q(0),c,Q(-3,2),Q(1))
    require(poly(p,x)-poly(p,y)==A, ("fit",h,A))
    return p


def single(mode,d,B,v,p):
    a,b = max(Q(0), v-d),min(Q(1), v+d)
    if mode=="direct":
        r = poly(p,v)
    elif d>QUARTER:
        r = Q(1,32)
    elif v<=HALF:
        r = min(poly(p,a),poly(p,b))+B
    else:
        r = max(poly(p,a),poly(p,b))-B
    return a,b,r


def dyadic(mode,B):
    j,d = 0,Q(1)
    while not feasible(mode,d,B):
        j += 1
        d /= 2
    return j,d


def energy(lo,hi,t,xi):
    b,s = lo+3,(hi-lo)*xi/4
    return 384*t*s**3 / (b*(b+4*s)*(b+s)*(b+3*s))


def rational_contacts():
    # Rational points on 3q^2=(lambda-1)^2+2, with h=lambda*u.
    for t in (Q(1,5),Q(1,4),Q(2,9),Q(3,10),Q(31,100),Q(33333,100000)):
        ratio = 6*t*(1-t)/(1-3*t*t)
        q = 1+t*(ratio-2)
        u = ratio/(2*ratio+1+(ratio+1)*q)
        h = u*ratio
        require(1<ratio<2 and 0<u<=QUARTER and u<h<HALF and not poly(balance(h),u),
                ("contact",t,h,u))
        require(9-19*h<0 or (9-19*h)**2<24, ("middle width",h))
        yield h,u,crest(u)

def collect():
    rows, expected = [], []
    counts = dict(probe=0, design=0, single=0, read=0, budget=0, fraction=0,
                  bracket=0, rejected=0, points=0, windows=0, saturated=0, contacts=0)
    rng = random.Random(707)

    def add(line, reply, kind=None):
        rows.append(line)
        expected.append(reply)
        counts[kind or line.split()[0]] += 1

    def ok(values):
        return "ok "+" ".join(map(frac,values))

    def read(mode,d,B,p,U,V,H,E,tight=False):
        require(len(U)==len(V) and all(abs(u-v)<=d for u,v in zip(U,V)), "mismatch")
        require(all(abs(sum(u**(i+1) for u in U)-x)<=e for i,(x,e) in enumerate(zip(H,E))),
                ("lower sums",U,H,E))
        z = sum(single(mode,d,B,v,p)[2] for v in V) - sum(c*h for c,h in zip(p[1:3],H))
        cost = sum(abs(c)*e for c,e in zip(p[1:3],E))
        raw = len(V)*B
        actual = abs(sum(x**3 for x in U)-z)
        require(actual <= raw+cost, ("accuracy",mode,d,B,U,V,H,E))
        if tight:
            require(actual == raw+cost, ("tightness",mode,d,B,actual,raw+cost))
        if actual==raw+cost:
            counts["saturated"] += 1
        add(f"read {mode} {frac(d)} {frac(B)} {len(V)} "+" ".join(map(frac,V+H+E)),
            ok([z,raw+cost,raw,cost]))

    cases = set()
    # Compare immediately to either side of the first transition.
    for h in [Q(1,1000),Q(1,16),Q(1,8),Q(1,5),Q(2158,10000),Q(2159,10000),
              Q(7,32),Q(1,4),Q(3,10),Q(1,3),Q(49,100),Q(4999,10000),
              Q(1,2),Q(501,1000),Q(7,8),Q(1),Q(2),Q(7,2)]:
        for A in {Q(0), Q(1,16), Q(1,8), Q(3,8)*h*(1-h)**2, Q(1,32)}:
            cases.add((h,A))
        lo,hi,_ = bracket("direct",h,24)
        cases.update({(h,lo),(h,hi)})
    for h,u,A in rational_contacts():
        for e in (Q(0),Q(-1,10**18),Q(1,10**18)):
            require(allowed(h,A+e)==(e>=0),("exact boundary",h,u,A,e))
            cases.add((h,A+e))
        p = fit("direct",h,A)
        require(poly(p,u)-poly(p,Q(0))==A==poly(p,Q(1))-poly(p,1-u), (h,u))
        counts["contacts"] += 1
    for _ in range(80):
        cases.add((Q(rng.randrange(1,511),1000),Q(rng.randrange(1,690),10000)))

    for mode,k in [("direct",1),("response",2)]:
        for h,A in sorted(cases):
            d,B = h/k,A/k
            yes = feasible(mode,d,B)
            base = f"{mode} {frac(d)} {frac(B)}"
            add("probe "+base, "ok "+str(yes).lower())
            if not yes:
                add("design "+base,"infeasible")
                continue
            p = fit(mode,d,B)
            add("design "+base,ok([Q(3,4)-p[1],*p]))
            for v in (Q(0),Q(1,2),Q(1)):
                add("single "+base+" "+frac(v),ok(single(mode,d,B,v,p)))
            for v in [Q(i,10) for i in range(11)]:
                a,b,z = single(mode,d,B,v,p)
                for i in range(9):
                    x = a+(b-a)*i/8
                    require(abs(poly(p,x)-z)<=B, ("point",mode,d,B,x,v))
                    counts["points"] += 1
            m = rng.randrange(1,8)
            U = [Q(rng.randrange(101),100) for _ in range(m)]
            V = [max(Q(0),min(Q(1), x+Q(rng.randrange(-10,11),10)*d)) for x in U]
            E = [Q(3,1024),Q(1,2048)]
            H = [sum(u**(i+1) for u in U)+rng.choice([-1,0,1])*e for i,e in enumerate(E)]
            read(mode,d,B,p,U,V,H,E)
            if h<=HALF:
                V = [HALF if mode=="response" else (1+h)/2]*m
                U = [(1-h)/2]*m
                H = [sum(U)+(E[0] if p[1]>=0 else -E[0]),sum(u**2 for u in U)-E[1]]
                read(mode,d,B,p,U,V,H,E,True)
        for d in (Q(1,512),Q(1,16),Q(1,8),Q(1,5),Q(1,4),Q(7,20),Q(1,2),Q(2)):
            for k in (0,1,18,64):
                add(f"bracket {mode} {frac(d)} {k}",ok(bracket(mode,d,k)))
        for xi in map(Q,["1/100","1/5","1/2","5/6","7/8","17/18","18/19","19/20","99/100"]):
            B = xi**3/32
            j,d = dyadic(mode,B)
            plan = f"{j} {frac(d)} {frac(B)} minimum"
            add(f"budget {mode} {frac(B)}","ok "+plan)
            for lo,hi,t in [(Q(2),Q(10),Q(1,128)),(Q(7,4),Q(9,2),Q(1,256))]:
                R = energy(lo,hi,t,xi)
                add(f"fraction {mode} "+" ".join(map(frac,[lo,hi,t,xi])),
                    f"ok {frac(R)} {plan}")
        for B in [Q(1,16),Q(1,32),Q(2),Q(1,10**24)]:
            j,d = dyadic(mode,B)
            add(f"budget {mode} {frac(B)}",f"ok {j} {frac(d)} {frac(B)} minimum")

    # Independent interval check near each of the two kinds of active pair.
    for h,u,A in rational_contacts():
        p = fit("direct",h,A)
        for s in [u*i/8 for i in range(9)]+[u+(h-u)*i/8 for i in range(1,9)]:
            for j in range(17):
                x = (1-s)*j/16
                require(abs(poly(p,x+s)-poly(p,x))<=A,("pair",h,u,A,s,x))
                counts["windows"] += 1
    d, B = Q(1,8),Q(729,27436)
    p = fit("response",d,B)
    U = [Q(1,16),Q(15,16),Q(1,2)]
    V = [Q(0),Q(1),Q(7,16)]
    read("response",d,B,p,U,V,[Q(3,2),Q(145,128)],[Q(0),Q(0)])
    read("response",d,B,p,[Q(0)]*3,[d]*3,[Q(0),Q(0)],[Q(0),Q(0)],True)
    read("response",d,B,p,[d]*3,[d]*3,[Q(11,32),Q(13,256)],[Q(1,32),Q(1,256)])
    naive = (poly(p,Q(0))+poly(p,2*d))/2
    require(poly(p,Q(2,9))-naive-B == Q(314191,2560108032),"endpoint counterexample")

    for row,expected_error in [
        ("probe response 0 1/2","domain"),
        ("probe direct -1 1/2","domain"),
        ("probe response 1/8 -1","ok false"),
        ("probe direct 1/8 /2","malformed"),
        ("single response 1/8 1/16 1/0","malformed"),
        ("single response 1/8 1/16 2","domain"),
        ("single response 1/8 0 0","infeasible"),
        ("single response 1/8 1/16 -","malformed"),
        ("bracket direct 1/4 -1","malformed"),
        ("bracket direct 0 10","domain"),
        ("bracket response 1/8 1/2","malformed"),
        ("read direct 1/8 1/16 1 0 0 0 0","malformed"),
        ("read direct 1/8 1/16 1 0 0 0 0 0 0","malformed"),
        ("read direct 1/8 1/16 1 0 0 0 -1 0","domain"),
        ("read direct 1/8 1/16 0 0 0 0 0","domain"),
        ("read direct 1/8 1/16 1 0 0 0 0 0.0","malformed"),
        ("read direct 1/8 1/16 1 -1 0 0 0 0","domain"),
        ("read direct 1/8 0 1 0 0 0 0 0","infeasible"),
        ("fraction response 1 10 1/128 5/6","domain"),
        ("fraction direct 2 10 1/100 5/6","domain"),
        ("fraction response 2 10 0 5/6","domain"),
        ("fraction response 2 2 1/128 5/6","domain"),
        ("fraction response 2 10 1/128 1","domain"),
        ("budget direct 0","domain"),
        ("budget response -1","domain"),
        ("budget arbitrary 1/2","malformed"),
        ("design direct 1/4 -/2","malformed"),
    ]:
        add(row,expected_error,"rejected")
    return rows,expected,counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean",nargs="+",default=[sys.executable,str(ROOT.parent/"run.py"),"cubic-window"],
                        help="command for the Lean example, last option")
    args=parser.parse_args()
    rows,expected,counts=collect()
    run=subprocess.run(args.lean,text=True,input="\n".join(rows)+"\n",
                       capture_output=True,check=False,timeout=360)
    require(run.returncode==0 and not run.stderr,
            ("Lean exit",run.returncode,run.stdout[:1200],run.stderr[:1200]))
    replies=run.stdout.splitlines()
    require(len(replies)==len(rows),("response count",len(replies),len(rows)))
    for i,(row,a,b) in enumerate(zip(rows,replies,expected)):
        require(a==b,(i,row,"observed",a,"expected",b))
    print(f"{len(rows)} exact Lean replies matched",counts)
    print("Boundary gcd comparisons and the strict endpoint-average violation passed.")


if __name__=="__main__":
    main()
