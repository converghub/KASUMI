#!/usr/bin/env python3
"""Independent rational checks for three-pressure heat design.

Build the residual polynomial directly from the six physical pressures.
Use exact Sturm root counts for each sign, including tangencies. The
production rule uses a different equality test and bisection. Also
enumerate sorted triples with the same first and second sums. No
third-party libraries are required.
"""
from __future__ import annotations

import argparse
import sys
import subprocess
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path

ROOT = Path(__file__).resolve().parent
HALF = F(1,2)
counter = Counter()


def require(test,evidence):
    if not test:
        raise AssertionError(evidence)


def frac(x):
    x = F(x)
    return f"{x.numerator}/{x.denominator}"


def values(xs):
    return " ".join(map(frac,xs))


def trim(p):
    while p and p[-1]==0:
        p.pop()
    return p


def add(a,b):
    s = [F()]*max(len(a),len(b))
    for p in (a,b):
        for j,x in enumerate(p):
            s[j] += x
    return trim(s)


def mul(a,b):
    s = [F()]*(len(a)+len(b))
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            s[i+j] += x*y
    return trim(s)


def remainder(a,b):
    r = list(a)
    while len(r)>=len(b):
        coef = r[-1]/b[-1]
        n = len(r)-len(b)
        for i,x in enumerate(b):
            r[n+i] -= coef*x
        trim(r)
    return r


def sturm_count(p):
    """Distinct open-interval roots, both endpoint values nonzero."""
    require(p[0]>0 and sum(p)>0,("endpoints",p))
    chain = [p]
    v = trim([i*x for i,x in enumerate(p) if i])
    while v:
        w = remainder(chain[-1],v)
        chain.append(v)
        v = [-x for x in w]

    def changes(terms):
        signs = [t>0 for t in terms if t]
        return sum(a!=b for a,b in zip(signs,signs[1:]))

    return changes(row[0] for row in chain)-changes(sum(row) for row in chain)


def pair(q,b):
    x = [F(0),q+b*(1-q),1-b*q]
    y = [(1-b)*q,b*(1-q),F(1)]
    require(sum(x)==sum(y) and sum(a*a for a in x)==sum(a*a for a in y),
            ("two sums",q,b))
    v = [(a+t)/2 for a,t in zip(x,y)]
    require(all(0<=a<=1 for a in x+y+v),("range",q,b,x,y,v))
    require(all(abs(a-u)<=q/2 and abs(t-u)<=q/2 for a,t,u in zip(x,y,v)),
            ("shared report",q,b))
    return x,y,v


def physical(I,X):
    l,h,_ = I
    return [l+(h-l)*t for t in X]


def heat(I,X):
    t = I[2]
    return 4*t*sum((p-1)**2/(p+3) for p in physical(I,X))


def work(I,X):
    return 4*I[2]*sum((p-1)-(p-1)**2/(p+3) for p in physical(I,X))


def half_gap(I,q,b):
    X,Y,_ = pair(q,b)
    gap = heat(I,X)-heat(I,Y)
    require(gap==work(I,Y)-work(I,X)>=0,("energy difference",I,q,b))
    return gap/2


def pressure_gap(I,q,E):
    """Numerator of 2E - Q(X) + Q(Y), assembled one pressure at a time."""
    u,v,_ = pair(q,F(0))
    w,z,_ = pair(q,F(1))
    N,D = [2*E],[F(1)]
    for sign,L,R in [(-1,u,w),(1,v,z)]:
        for x,y in zip(physical(I,L),physical(I,R)):
            p = [x,y-x]
            r = add(p,[F(-1)])
            d = add(p,[F(3)])
            factor = [sign*4*I[2]]
            N = add(mul(N,d),mul(D,mul(factor,mul(r,r))))
            D = mul(D,d)
    require(len(N)<=5,("polynomial degree",I,q,E,N))
    return N


@lru_cache(maxsize=None)
def relation(I,d,E):
    """Compare optimal radius with E by counting intersections."""
    q = min(2*d,HALF)
    if not q:
        return "eq" if not E else "lt"
    if not E:
        return "gt"
    counter["sturm"] += 1
    roots = sturm_count(pressure_gap(I,q,E))
    require(0<=roots<=2,("level crossings",I,d,E,roots))
    return ("lt","eq","gt")[roots]


def first(I,E):
    j = 0
    while relation(I,HALF**j,E)=="gt":
        j += 1
    return j


def target(I,xi):
    # Physical lower-band triples with matching first and second sums.
    X = [F(0),3*xi/4,3*xi/4]
    Y = [xi/4,xi/4,xi]
    return (heat(I,X)-heat(I,Y))/2


def slope(I,q,b):
    """Derivative of the physical half-gap, computed term by term."""
    l,h,t = I
    if not q:
        c = (l+3)/(h-l)
        return 2/(c+b)**3-1/c**2+1/(c+1)**2
    X,Y,_ = pair(q,b)
    def derivative(Z,dZ):
        return 4*t*(h-l)*sum(dx*(p-1)*(p+7)/(p+3)**2
                             for p,dx in zip(physical(I,Z),dZ))
    return (derivative(X,[0,1-q,-q])-derivative(Y,[-q,1-q,0]))/2


def bracket(I,d,n):
    q = min(2*d,HALF)
    a,b = F(),HALF
    if slope(I,q,b)>=0:
        a = b
    for _ in range(n):
        z = (a+b)/2
        if slope(I,q,z)>=0:
            a = z
        else:
            b = z
    L = half_gap(I,q,a)
    U = L+(b-a)*slope(I,q,a) if q else L
    require(relation(I,d,L)!="lt" and relation(I,d,U)!="gt",("bracket",I,d,n))
    return q,a,b,L,U


def width(I,E,n):
    a,b = F(),F(1,4)
    if relation(I,b,E)!="gt":
        return "ok all"
    for _ in range(n):
        z = (a+b)/2
        if relation(I,z,E)=="gt":
            b = z
        else:
            a = z
    require(relation(I,a,E)!="gt" and relation(I,b,E)=="gt",("width",I,E,n))
    return "ok "+values([a,b,b-a])


def collisions(grid=64):
    """All equal-moment pairs, grouped before the heat is evaluated."""
    groups = defaultdict(list)
    for x in combinations_with_replacement(range(grid+1),3):
        groups[sum(x),sum(t*t for t in x)].append(x)
    packets = [tuple(map(F,row)) for row in [(2,10,"1/128"),(2,130,"1/128"),
                                               ("7/4","15/8","1/256")]]
    worst = [[F()]*(grid+1) for _ in packets]
    count = 0
    synthetic = 0
    for group in groups.values():
        if len(group)<2:
            continue
        # Every contiguous median range defines a compatible family.
        group.sort(key=lambda x:x[1])
        for i,j in combinations(range(len(group)),2):
            X,Y = group[i],group[j]
            q = Y[1]-X[1]
            widths = [abs(a-b) for a,b in zip(X,Y)]
            require(q>0 and widths[0]+widths[2]==q and max(widths)==q,("movement",X,Y))
            subset = group[i:j+1]
            common = [F(min(col)+max(col),2) for col in zip(*subset)]
            require(all(2*abs(a-b)<=q for W in subset for a,b in zip(W,common)),
                    ("synthetic vector",X,Y,common))
            synthetic += len(subset)>2
            count += 1
            for row,I in enumerate(packets):
                a,b = [[F(x,grid) for x in V] for V in (X,Y)]
                R = (heat(I,b)-heat(I,a))/2
                require(2*R==work(I,a)-work(I,b)>0,("opposite changes",I,X,Y))
                worst[row][q] = max(worst[row][q],R)
    for row,I in enumerate(packets):
        for j in range(grid+1):
            if j:
                worst[row][j] = max(worst[row][j],worst[row][j-1])
            require(relation(I,F(j,2*grid),worst[row][j])!="lt",("grid lower",I,j))
        require(relation(I,HALF,worst[row][-1])=="eq",("saturation",I))
    return dict(triples=sum(map(len,groups.values())),groups=len(groups),
                pairs=count,multi=synthetic,pressure_bands=len(packets),tolerances=grid+1)


def direct_reports(grid=6):
    """No sorting reduction for vector reports on the complete small grid."""
    I = (F(2),F(10),F(1,128))
    data = list(product(range(grid+1),repeat=3))
    med = {x:sorted(x)[1] for x in data}
    costs = {x:heat(I,[F(t,grid) for t in x]) for x in data}
    fibers = narrower = 0
    for k in range(grid+1):
        full,one = {},{}
        for x in data:
            s = (sum(x),sum(t*t for t in x))
            e = costs[x]
            for z in range(max(0,med[x]-k),min(grid,med[x]+k)+1):
                a,b = one.get((s,z),(e,e))
                one[s,z] = min(a,e),max(b,e)
            for v in data:
                if max(abs(a-b) for a,b in zip(x,v))<=k:
                    a,b = full.get((s,v),(e,e))
                    full[s,v] = min(a,e),max(b,e)
        for (s,v),(a,b) in full.items():
            u,w = one[s,med[v]]
            require(u<=a<=b<=w,("conditional inclusion",s,k,v))
            narrower += (a,b)!=(u,w)
        fibers += len(full)
        full_gap = max(b-a for a,b in full.values())
        one_gap = max(b-a for a,b in one.values())
        require(full_gap==one_gap,("raw vs median",k,full_gap,one_gap))
    require(narrower>0,"missing conditional separation")
    return dict(triples=len(data),vectors=len(data),tolerances=grid+1,
                compatibility_tests=(grid+1)*len(data)**2,
                feasible_raw_cells=fibers,narrower_with_vector=narrower)

def collect():
    rows,expected = [],[]
    counts = Counter()

    def add(cmd,I,tail,reply):
        rows.append(cmd+" "+values(I)+" "+tail)
        expected.append(reply)
        counts[cmd] += 1

    def probe(I,d,E):
        rel = relation(I,d,E)
        add("probe",I,values([d,E]),f"ok {rel} {str(rel!='gt').lower()}")
        counts["decision_"+rel] += 1

    def design(I,E):
        j = first(I,E)
        return f"ok {frac(E)} {j} {frac(HALF**j)} minimum"

    for data in [(2,10,"1/128"),(2,130,"1/128"),(2,3,"1/112"),
                 ("7/4","15/8","1/256"),("9/2",9000,"1/1024")]:
        I = tuple(map(F,data))
        limit = target(I,F(1))
        for d in [F(0),F(1,10**15),F(1,1024),F(1,234),F(1,64),F(1,8),
                  F(1,4)-F(1,10**12),F(1,4),F(1,4)+F(1,10**12),F(2),F(10**15)]:
            q = min(2*d,HALF)
            for n in [0,5,17]:
                row = bracket(I,d,n)
                add("risk",I,frac(d)+" "+str(n),"ok "+values(row))
                if n==5:
                    for E in row[-2:]:
                        probe(I,d,E)
            for E in [F(0),limit,limit/2]:
                probe(I,d,E)
            for b in [F(0),F(1,8),F(1,3),HALF,F(7,8),F(1)]:
                X,Y,V = pair(q,b)
                add("pair",I,values([d,b]),"ok "+values([q,b,half_gap(I,q,b),*X,*Y,*V]))
        for xi in map(F,["1/100","1/16","1/6","1/2","11/12","99/100"]):
            E = target(I,xi)
            plan = design(I,E)
            add("fraction",I,frac(xi),plan)
            add("budget",I,frac(E),plan)
        for E in [limit,limit-F(1,10**16),limit+F(1,10**16),target(I,HALF),F(0)]:
            for n in [0,10]:
                add("width",I,frac(E)+" "+str(n),width(I,E,n))

    for h,d,b,e in [("23057/121","1/234","4/39","2317651/219211200"),
                    ("164367/281","5/362","20/181","9892300/272117391"),
                    ("198561/2258","4/197","36/197","15197644/930372885"),
                    ("647577/1586","16/359","72/359","386979648/9289467845")]:
        I = (F(2),F(h),F(1,128))
        d,b,E = map(F,(d,b,e))
        require(slope(I,2*d,b)==0 and half_gap(I,2*d,b)==E and relation(I,d,E)=="eq",
                ("tangent",I,d,b,E))
        counts["interior_tangencies"] += 1
        for sign in [-1,0,1]:
            probe(I,d,E+F(sign,10**36))
        add("budget",I,frac(E),design(I,E))
        add("width",I,frac(E)+" 15",width(I,E,15))

    for k in range(2,11):
        xi = HALF**k
        I = (F(2),2+40/xi,F(1,128))
        E = target(I,xi)
        d = xi/32
        require(relation(I,d,E)=="lt" and relation(I,xi/4,E)=="gt",("family bounds",k))
        probe(I,d,E)
        probe(I,xi/4,E)
        add("fraction",I,frac(xi),design(I,E))
        counts["broad_bands"] += 1

    for error,tests in [
        ("domain",[
            "budget 1 10 1/128 1","budget 2 2 1/128 1","budget 2 10 1/64 1",
            "budget 2 10 0 1","budget 2 10 1/128 0","budget 2 10 1/128 -1",
            "fraction 2 10 1/128 1","fraction 2 10 1/128 -1","fraction 2 10 1/128 0",
            "pair 2 10 1/128 1/8 -1","pair 2 10 1/128 -1/8 1/2",
            "pair 2 10 1/128 1/8 2","width 2 10 1/128 -1 0","risk 2 10 1/128 -1 0",
            "probe 2 10 1/128 -1 1","probe 2 10 1/128 0 -1"]),
        ("malformed",[
            "budget 2 10 1/128 1/0","budget 2 10 1/128 /2","budget 2 10 1/128 1/",
            "budget 2 10 1/128 0.001","budget 2 10 1/128 /","budget 2 10 1/128 -",
            "budget 2 10 1/128 1 2","width 2 10 1/128 1 3/1","width 2 10 1/128 1 -1",
            "risk 2 10 1/128 1 1.0","budget 2 10 1/128","other 2 10 1/128 1",
            "probe 2 10 0/0 0 1","bogus"])]:
        for row in tests:
            rows.append(row)
            expected.append(error)
            counts["defensive"] += 1
    return rows,expected,dict(counts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean",nargs="+",default=[sys.executable,str(ROOT.parent/"run.py"),"median-heat"],
                        help="command for the Lean example, last option")
    args = parser.parse_args()
    print("exact equal-moment collisions",collisions(),flush=True)
    print("all tiny-grid raw vectors",direct_reports(),flush=True)
    rows,expected,counts = collect()
    print("independent decisions",relation.cache_info().misses,
          "including Sturm counts",counter["sturm"],flush=True)
    run = subprocess.run(args.lean,text=True,input="\n".join(rows)+"\n",
                         capture_output=True,check=False,timeout=420)
    require(run.returncode==0 and not run.stderr,
            ("Lean exit",run.returncode,run.stdout[:1800],run.stderr[:1800]))
    replies = run.stdout.splitlines()
    require(len(replies)==len(rows),("response count",len(replies),len(rows)))
    for i,(row,a,b) in enumerate(zip(rows,replies,expected)):
        require(a==b,(i,row,"observed",a,"expected",b))
    print(f"{len(rows)} exact Lean replies matched",counts)


if __name__=="__main__":
    main()
