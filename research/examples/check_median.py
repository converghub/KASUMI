#!/usr/bin/env python3
"""Independent rational checks for the three-entry nonlinear rule.

Enumerate collisions of the first two sums, both with complete readings
and with only a median. Reconstruct the cubic mean from a trial median
using the other two entries' sums, and obtain slopes from differences.
Only Python's standard library is needed.
"""
from __future__ import annotations

import argparse
import sys
import random
import subprocess
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def require(test, evidence):
    if not test:
        raise AssertionError(evidence)


def frac(x):
    q = Q(x)
    return f"{q.numerator}/{q.denominator}"


def values(xs):
    return " ".join(map(frac,xs))


def mean3(triple):
    return sum(t**3 for t in triple)/Q(3)


def sums(triple):
    return sum(triple),sum(t*t for t in triple)


def witness(d):
    """Use the observed collision itself to compute the reference radius."""
    a = min(d,Q(1,4))
    x = [Q(0),Q(1,2)+a,1-a]
    y = [a,Q(1,2)-a,Q(1)]
    v = [(t+u)/2 for t,u in zip(x,y)]
    require(sums(x)==sums(y),("witness lower sums",x,y))
    require(max(abs(t-z) for t,z in zip(x,v))<=d,("witness x",d,x,v))
    require(max(abs(t-z) for t,z in zip(y,v))<=d,("witness y",d,y,v))
    return x,y,v


def radius(d):
    x,y,_ = witness(d)
    return (mean3(y)-mean3(x))/2


def collide(grid=64):
    """Group all sorted integer triples by exact first and second sums.

    Minimum simultaneous radius for a pair is half the largest coordinate
    gap, or half the middle gap after discarding the outer reports.
    """
    groups = defaultdict(list)
    for x in combinations_with_replacement(range(grid+1),3):
        groups[sums(x)].append((x,sum(t**3 for t in x)))
    full = [0]*(grid+1)
    mid = [0]*(grid+1)
    pairs = largest = 0
    for group in groups.values():
        largest = max(largest,len(group))
        for (x,s),(y,t) in combinations(group,2):
            pairs += 1
            j = (1+max(abs(a-b) for a,b in zip(x,y)))//2
            i = (1+abs(x[1]-y[1]))//2
            full[j] = max(full[j],abs(s-t))
            mid[i] = max(mid[i],abs(s-t))
    for j in range(grid+1):
        if j:
            full[j] = max(full[j],full[j-1])
            mid[j] = max(mid[j],mid[j-1])
        require(full[j]==mid[j],("compression loss",j,full[j],mid[j]))
        require(Q(full[j],6*grid**3)==radius(Q(j,grid)),("global sharpness",j,full[j]))
    return dict(triples=sum(map(len,groups.values())),groups=len(groups),pairs=pairs,
                largest=largest,budgets=grid+1)


def reconstruct(d,a,b,v,r):
    """Compute the trial mean by solving for the remaining two elements."""
    def trial(t):
        s = a-t
        q = b-t*t
        # y^3+z^3 = (3*(y^2+z^2)*(y+z)-(y+z)^3)/2
        return (2*t**3+3*s*q-s**3)/6

    def slope(t):
        return (trial(t+1)-trial(t-1))/2-1

    if d>=Q(1,4):
        # Linear combination exact at every point after replacing the
        # shifted monic Chebyshev remainder by its center.
        return (Q(3,2)*b-Q(9,16)*a+Q(3,32))/3,"plateau"
    if slope(v+d)<=0:
        return max(trial(Q()),trial(v+d))+r,"upper"
    if slope(v-d)<=0:
        return min(trial(Q(1)),trial(v-d))-r,"lower"
    return trial(a/3),"center"


def grid_check(grid=10):
    """Every true triple and every compatible noisy median on the grid."""
    branches = Counter()
    tight = 0
    for i in range(grid+1):
        d = Q(i,grid)
        r = radius(d)
        for x in combinations_with_replacement(range(grid+1),3):
            triple = [Q(t,grid) for t in x]
            a,b = sums(triple)
            expected = mean3(triple)
            for j in range(x[1]-i,x[1]+i+1):
                v = Q(j,grid)
                z,branch = reconstruct(d,a,b,v,r)
                require(abs(expected-z)<=r,("point",triple,d,v,z,r,branch))
                branches[branch] += 1
                if r and abs(expected-z)==r:
                    tight += 1
    require(set(branches)=={"upper","lower","center","plateau"},branches)
    return dict(points=sum(branches.values()),tight=tight,**branches)


def plan(B):
    j,d = 0,Q(1)
    while radius(d)>B:
        j += 1
        d /= 2
    return f"{j} {values([d,B,radius(d)])} minimum"


def energy(lo,hi,t,xi):
    b,s = lo+3,(hi-lo)*xi/4
    return 384*t*s**3/(b*(b+4*s)*(b+s)*(b+3*s))


def collect():
    rows,expected = [],[]
    counts = Counter()
    rng = random.Random(909)

    def add(row,reply,kind=None):
        rows.append(row)
        expected.append(reply)
        counts[kind or row.split()[0]] += 1

    def result(d,triple,reported):
        a,b = sums(triple)
        error = radius(d)
        if isinstance(reported,list):
            require(max(abs(x-y) for x,y in zip(triple,reported))<=d,(d,triple,reported))
            row = "read "+values([d,a,b,*reported])
            v = sorted(reported)[1]
        else:
            row = "single "+values([d,a,b,reported])
            v = reported
        require(abs(sorted(triple)[1]-v)<=d,(d,triple,v))
        z,branch = reconstruct(d,a,b,v,error)
        require(abs(mean3(triple)-z)<=error,("accuracy",triple,v,z,error))
        add(row,"ok "+values([v,z,error,3*z,3*error])+" "+branch)
        counts["branch_"+branch] += 1
        return z

    for d in [Q(i,64) for i in range(65)]+[Q(1,10**25),Q(1,4)-Q(1,10**25),
             Q(1,4)+Q(1,10**25),Q(2),Q(21,2),Q(10**10)]:
        r = radius(d)
        add("radius "+frac(d),"ok "+values([r,3*r]))
        for e in [r-Q(1,10**30),r,r+Q(1,10**30)]:
            add("probe "+values([d,e]),f"ok {str(r<=e).lower()} {frac(r)}")
        x,y,v = witness(d)
        add("witness "+frac(d),
            "ok "+values([2*y[0],*sums(x),mean3(x),mean3(y),*x,*y,*v]))
        zx,zy = result(d,x,v),result(d,y,v)
        require(zx==zy and zx-mean3(x)==r and mean3(y)-zy==r,("attainment",d))
        if r:
            counts["sharp_pairs"] += 1
        for true_median in [Q(),Q(1,2),Q(1)]:
            triple = [true_median]*3
            result(d,triple,true_median-d)
            result(d,triple,true_median+d)
        if r:
            add("budget "+frac(r),"ok "+plan(r))

    for _ in range(320):
        triple = [Q(rng.randrange(65),64) for _ in range(3)]
        d = rng.choice([Q(0),Q(1,1024),Q(1,8),Q(1,4),Q(rng.randrange(61),250)])
        reports = [max(Q(),min(Q(1),x+d*rng.randrange(-10,11)/10)) for x in triple]
        z1 = result(d,triple,reports)
        z2 = result(d,triple,sorted(reports)[1])
        require(z1==z2,("compression",triple,d,reports))

    for xi in map(Q,["1/100","1/5","1/2","3/4","5/6","7/8","11/12","18/19","99/100"]):
        B = xi**3/32
        add("budget "+frac(B),"ok "+plan(B))
        for lo,hi,t in [(Q(2),Q(10),Q(1,128)),(Q(7,4),Q(9,2),Q(1,256))]:
            add("fraction "+values([lo,hi,t,xi]),f"ok {frac(energy(lo,hi,t,xi))} {plan(B)}")
    for B in [Q(1,32),Q(1,32)-Q(1,10**24),Q(1,10**24),Q(10)]:
        add("budget "+frac(B),"ok "+plan(B))

    for row,error in [
        ("fraction 1 10 1/128 1/2","domain"),
        ("fraction 2 2 1/128 1/2","domain"),
        ("fraction 2 10 1/64 1/2","domain"),
        ("fraction 2 10 0 1/2","domain"),
        ("fraction 2 10 1/128 0","domain"),
        ("fraction 2 10 1/128 1","domain"),
        ("fraction 2 10 1/128 /2","malformed"),
        ("fraction 2 10 1/128 1/0","malformed"),
        ("budget 0","domain"),("budget -1/32","domain"),
        ("budget 0.1","malformed"),("budget 3/","malformed"),
        ("radius -1/2","domain"),("radius 1/2 1/2","malformed"),
        ("probe -1 0","domain"),("probe 0 -1","ok false 0/1"),
        ("witness -1","domain"),("witness -/2","malformed"),
        ("single 0 3/2 1 1 1","malformed"),("single 1/8 2 0 0","domain"),
        ("single 1/8 0 0 -1/4","domain"),("single 1/8 1 1 5/4","domain"),
        ("single 0 -1 1 0","domain"),("single 0 9/2 1 0","domain"),
        ("single 0 1 2 0","domain"),("single 1/8 1 -1 1/2","domain"),
        ("read 1/8 3/2 5/4 0 1 0 1","malformed"),
        ("read 1/8 3/2 5/4 0 1","malformed"),
        ("read 1/8 3/2 5/4 0 -1/8 1","domain"),
        ("read 1/8 3/2 5/4 0 3/2 1","domain"),
        ("read 1/8 3/2 5/4 0 1/0 1","malformed"),
        ("read -1/8 3/2 5/4 0 1/2 1","domain"),("missing 1","malformed")
    ]:
        add(row,error,"defensive")
    return rows,expected,dict(counts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean",nargs="+",default=[sys.executable,str(ROOT.parent/"run.py"),"median"],
                        help="command for the Lean example, last option")
    args = parser.parse_args()
    print("exhaustive matching pairs",collide(),flush=True)
    print("exhaustive median checks",grid_check(),flush=True)
    rows,expected,counts = collect()
    run = subprocess.run(args.lean,text=True,input="\n".join(rows)+"\n",
                         capture_output=True,check=False,timeout=360)
    require(run.returncode==0 and not run.stderr,
            ("Lean exit",run.returncode,run.stdout[:1200],run.stderr[:1200]))
    replies = run.stdout.splitlines()
    require(len(replies)==len(rows),("response count",len(replies),len(rows)))
    for i,(row,a,b) in enumerate(zip(rows,replies,expected)):
        require(a==b,(i,row,"observed",a,"expected",b))
    print(f"{len(rows)} exact Lean replies matched",counts)


if __name__=="__main__":
    main()
