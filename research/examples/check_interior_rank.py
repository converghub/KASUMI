#!/usr/bin/env python3
"""Independent integer, rational and interval checks for retained ranks.

Integer grids include ties. For certified pairs, expand both heat polynomials
in physical units and differentiate the second coefficient array. Independently
isolate selected roots with rational bisection. All comparisons are exact.
Run --lean followed by a command that accepts the line protocol on stdin.
"""
from __future__ import annotations

import argparse
import sys
import subprocess
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import prod
from pathlib import Path

ROOT = Path(__file__).resolve().parent
HALF = F(1,2)
ZERO = F(0)
ONE = F(1)
counts = Counter()
requests, answers = [], []


def require(test,evidence):
    if not test:
        raise AssertionError(evidence)


def frac(x):
    x = F(x)
    return f"{x.numerator}/{x.denominator}"


def line(xs):
    return " ".join(map(frac,xs))


def append(key,row,expected):
    counts[key] += 1
    requests.append(row)
    answers.append(expected)


def coeffs(truth):
    # Ascending powers of z. Each step multiplies by z - t.
    p = [ONE]
    for t in truth:
        p = [-t*p[0]]+[p[j-1]-t*p[j] for j in range(1,len(p))]+[p[-1]]
    return p


def eval_poly(p,x):
    y = ZERO
    for a in reversed(p):
        y = y*x+a
    return y


def moments(xs):
    return tuple(sum(t**k for t in xs) for k in range(1,len(xs)))


def integer_sweep():
    total = Counter()
    for n,m in [(3,36),(4,24),(5,20),(6,15),(7,11)]:
        buckets = defaultdict(list)
        for xs in combinations_with_replacement(range(m+1),n):
            buckets[moments(xs)].append(xs)
            total["tuples"] += 1
        for same in buckets.values():
            for x,y in combinations(same,2):
                require(not set(x).intersection(y),("common root",x,y))
                px,py = coeffs(x),coeffs(y)
                require(px[1:]==py[1:] and px[0]!=py[0],("coefficients",x,y))
                D = [abs(a-b) for a,b in zip(x,y)]
                require(D[0]<D[1] and D[-1]<D[-2],("strict",x,y,D))
                require(all((x[i]-y[i])*(x[i+1]-y[i+1])<0 for i in range(n-1)),("alternation",x,y))
                require(max(D[1:-1])==max(D),("mask",x,y))
                if n==3:
                    require(2*D[1]<=m,("median cap",x,y))
                    if 2*D[1]==m:
                        total["cap equality"] += 1
                if min(len(set(x)),len(set(y)))<n:
                    total["with ties"] += 1
                total[f"N{n} pairs"] += 1
            if len(same)>=3:
                # A raw report is obtained by taking centers of each range.
                # Every pair of exclusions leaves a valid color, all three do not.
                triple = same[:3]
                cx = [F(min(v)+max(v),2) for v in zip(*triple)]
                d = max(abs(x-y) for f in triple for x,y in zip(f,cx))
                require(0<d<=m*HALF and len({moments(f) for f in triple})==1,"triple")
                allow = [set(range(3))-{i} for i in range(3)]
                require(all(a & b for a,b in combinations(allow,2)) and
                        not set.intersection(*allow),"pairwise intersection")
                total["three or more"] += 1
    require(total["cap equality"]>0 and total["with ties"]>0 and total["three or more"]>0,total)
    return dict(total)


def sort_sweep():
    checks = 0
    for n in range(3,7):
        # All raw permutations against sorted truths on the four-level grid.
        for x in combinations_with_replacement(range(4),n):
            for y in product(range(4),repeat=n):
                r = max(abs(a-b) for a,b in zip(x,y))
                u = max(abs(a-b) for a,b in zip(x,sorted(y)))
                require(u<=r,(x,y,r,u))
                checks += 1
    return checks


def direct_pair(l,u,t,a,f):
    p = [l+(u-l)*x for x in f]
    rate = lambda z: (z-1)**2/(z+3)
    left = 4*t*sum(map(rate,p))
    q = coeffs(p)
    q[0] -= (u-l)**len(f)*a
    derivative = [k*b for k,b in enumerate(q) if k]
    pole = -eval_poly(derivative,-3)/eval_poly(q,-3)
    right = 4*t*(-q[-2]-5*len(f)+16*pole)
    return left,right


def isolate(p,L,H):
    fL,fH = eval_poly(p,L),eval_poly(p,H)
    require(fL*fH<0,("bracket",L,H))
    for _ in range(45):
        c = (L+H)/2
        fc = eval_poly(p,c)
        if not fc:
            return c,c
        if fL*fc<0:
            H = c
        else:
            L,fL = c,fc
    return L,H


def stress(l,u,t,f,p,bands,right):
    intervals = [isolate(p,L,H) for L,H in bands]
    low,high = zip(*intervals)
    for k,(v,w,z) in enumerate(zip(moments(low),moments(f),moments(high)),1):
        require(v<=w<=z,("power enclosure",k,w,v,z))
    def physical(xs):
        y = [l+(u-l)*x for x in xs]
        return 4*t*sum((z-1)**2/(z+3) for z in y)
    a,b = physical(low),physical(high)
    require(a<=right<=b and b-a<=4*t*(u-l)/2**45,("shock enclosure",a,right,b))
    counts["isolated rows"] += 1
    counts["isolated roots"] += len(f)


def pair(f,bands,a,d,l=F(2),u=F(10),t=F(1,128),isolate_row=False):
    n = len(f)
    data = [z for x,(L,H) in zip(f,bands) for z in (x,L,H)]
    row = "pair "+line([l,u,t,d,a]+data)
    p = coeffs(f)
    p[0] -= a
    valid = (list(f)==sorted(f) and all(0<=x<=1 for x in f)
             and all(0<=L<H<=1 and eval_poly(p,L)*eval_poly(p,H)<0 for L,H in bands)
             and all(H<=K for (_,H),(K,_) in zip(bands,bands[1:])))
    if not valid:
        append("invalid",row,"invalid")
        return None
    left,right = direct_pair(l,u,t,a,f)
    if isolate_row:
        stress(l,u,t,f,p,bands,right)
    letters,distances = [],[]
    for x,(L,H) in zip(f,bands):
        # Direct inclusion in, or disjointness from, the closed range.
        if x-2*d<=L and H<=x+2*d:
            c = "C"
        elif x+2*d<=L or H<=x-2*d:
            c = "S"
        else:
            c = "?"
        letters.append(c)
        distances += [-(H-L)/2+abs(x-(L+H)/2),(H-L)/2+abs(x-(L+H)/2)]
    scope = "raw" if set(letters[1:-1])=={"C"} else "subset"
    mask = "".join(letters)
    price = abs(left-right)/2
    append(scope,row,f"ok {n} {mask} {frac(price)} {scope} "+line(distances))
    return mask,price,distances


def cluster(n,i,s,sign):
    # Three nearby roots with a prescribed split. Trial bands are chosen
    # by a rational first-order model. Sign changes are checked separately.
    f = [F(j+1,n+1) for j in range(n)]
    h = F(1,10000*(n+1)**2)
    f[i-1] = f[i]-h*(1-s)
    f[i+1] = f[i]+h*s
    D = [prod(x-y for j,y in enumerate(f) if j!=k) for k,x in enumerate(f)]
    d = h/F(10**10)
    a = sign*3*d*abs(D[i])
    err = F(1,100000)
    bands = []
    for y,deriv in zip(f,D):
        guess = y+a/deriv
        slack = abs(a/deriv)*err
        bands.append((guess-slack,guess+slack))
    return f,bands,a,d


def certify():
    f = [F(x,8) for x in [1,2,3,7]]
    boxes = [(F(x,64),F(y,64)) for x,y in [(7,8),(17,18),(23,24),(56,57)]]
    for d,mask in [(F(1,128),"CSCC"),(F(1,64),"CCCC"),(F(3,256),"C?CC")]:
        ans = pair(f,boxes,F(1,6144),d,isolate_row=True)
        require(ans[:2]==(mask,F(29,1354528)),("example",d,ans))
    require(pair(f,boxes,F(1,6144),ZERO,t=ZERO)[1]==0,"time zero")
    require(pair(f,boxes,F(1,6144),HALF,t=F(1,112))[0]=="CCCC","last time")
    zero = [(x-F(1,16),x+F(1,16)) for x in f]
    z = pair(f,zero,ZERO,ZERO,isolate_row=True)
    require(z[:2]==("????",0),("identical",z))
    repeated = [ZERO,F(3,4),F(3,4)]
    split = [(ZERO,F(1,4)),(F(1,4),F(3,4)),(F(3,4),ONE)]
    require(pair(repeated,split,F(1,64),F(1,4),isolate_row=True)[0]=="CCC","repeated roots")
    for v,B,a in [(f,boxes,ZERO),(f,boxes,F(1,10)),(f[::-1],boxes,F(1,6144)),
                  (f,boxes[::-1],F(1,6144)),(f,[(F(-1),F(1,8))]+boxes[1:],F(1,6144)),
                  (f,[(F(1,8),F(1,8))]+boxes[1:],F(1,6144)),
                  (repeated,[(ZERO,HALF)]+split[1:],F(1,64))]:
        require(pair(v,B,a,HALF) is None,("invalid band",B))

    for n in [*range(3,13),16,20,24]:
        for i in range(1,n-1):
            sign = 1 if (n+i)%2 else -1
            v,b,a,d = cluster(n,i,HALF,sign)
            label = "C"*i+"S"+"C"*(n-i-1)
            result = pair(v,b,a,d,isolate_row=(i==1 and n<=12))
            require(result is not None and result[0]==label and result[1]>0,(n,i,result))
            counts["isolated omissions"] += 1
            result = pair(v,b,a,2*d,F(5,2),F(29,4),F(1,256))
            require(result is not None and result[0]=="C"*n and result[1]>0,("wider",n,i))
        for i,s,which in [(1,F(999,1000),0),(n-2,F(1,1000),n-1)]:
            v,b,a,d = cluster(n,i,s,1)
            result = pair(v,b,a,2*d)
            require(result is not None and result[0]=="C"*n,("endpoint marks",n,which))
            D = result[2]
            require(F(499,500)*max(D[1::2])<D[2*which],("ratio",n,i,which))
            require(D[2*which+1]<D[2*i],("strict",n,i,which))
            counts["near-unit ratios"] += 1


def generate():
    for n in range(3,7):
        for x in product([ZERO,HALF,ONE],repeat=n):
            for d in [ZERO,F(1,8),F(1023,4096),F(1,4),HALF,F(3,4)]:
                xs = sorted(x)
                if d==0:
                    idx = [0]
                elif 4*d>=1 and n==3 or 2*d>=1:
                    idx = []
                else:
                    idx = list(range(1,n-1))
                out = [f"ok {n} {len(idx)}"]+[f"{j+1}={frac(xs[j])}" for j in idx]
                append("read","read "+line([d,*x])," ".join(out))

    for k in range(129):
        d = F(k,256)
        q = min(4*d,HALF)
        x = [ZERO,HALF+q/2,ONE-q/2]
        y = [q/2,HALF-q/2,ONE]
        D = [abs(a-b) for a,b in zip(x,y)]
        require(moments(x)==moments(y) and D[0]==D[2]<=2*d and
                (D[1]>2*d)==(0<d<F(1,4)),(d,x,y))
        append("triple","triple "+frac(d),"ok "+line([q,*x,*y]))

    certify()
    for outcome,tests in {
        "malformed":["other","read","read .25 0 0 1","read 1/0 0 0 1","read 1 /2 0 1",
                     "read - 1 0 1","triple -/4","triple 1/4 1/4","pair 2 10 1/128 1/4",
                     "pair 2 10 1/128 1/4 1/8 1 0","pair 2 10 1/128 1/4 1/8 1 0 1 0"],
        "domain":["triple -1","read 0 0 1","read 0 0 1 2","read -1 1 1 1","read 1 -1 1 1",
                  "pair 2 10 1/128 1/4 1 0 0 1 1 0 1"]+
                 ["pair "+q+" 1 0 0 1 0 0 1 0 0 1" for q in
                  ["1 10 1/128 0","2 2 1/128 0","2 1 0 0","2 10 -1 0","2 10 1/111 0","2 10 0 -1"]]
    }.items():
        for row in tests:
            append("defensive",row,outcome)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean",nargs="+",default=[sys.executable,str(ROOT.parent/"run.py"),"interior-rank"],
                        help="command for the Lean example, last option")
    args = parser.parse_args()
    print("Integer grid",integer_sweep(),flush=True)
    print("Sorting contractions",sort_sweep(),flush=True)
    generate()
    print("Rational checks",dict(counts),flush=True)
    run = subprocess.run(args.lean,text=True,input="\n".join(requests)+"\n",
                         capture_output=True,check=False,timeout=420)
    require(run.returncode==0 and not run.stderr,
            ("Lean exit",run.returncode,run.stdout[:1800],run.stderr[:1800]))
    replies = run.stdout.splitlines()
    require(len(replies)==len(requests),("response count",len(replies),len(requests)))
    for i,(row,a,b) in enumerate(zip(requests,replies,answers)):
        require(a==b,(i,row,"observed",a,"expected",b))
    print(f"{len(requests)} exact Lean replies matched")


if __name__=="__main__":
    main()
