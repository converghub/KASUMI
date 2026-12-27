"""Exact independent checks for rank-conditioned pressure recovery.

No polynomial root solver or sign-count implementation is used. The two- and
three-tile tests use explicit inverse branches. For higher counts use disjoint
windows or a prescribed pressure vector. All passed CLI tokens are rational.
"""
import argparse
import csv
import json
from dataclasses import dataclass
from fractions import Fraction as F
from math import prod, ceil, factorial
from pathlib import Path
from random import Random
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
ZERO, ONE = F(0), F(1)


def require(b, *args):
    if not b:
        raise AssertionError(args)


def powers(points, a, sample):
    T = 1/(32*(1+(a+3)/(2*(a-1))))
    val = F(4*len(points))
    yield val
    for j in range(1, len(points)):
        val += (2*T+sample)*sum((x+3)*x**(j-1) for x in points)
        yield val


def center(points):
    return prod(x+3 for x in points)


def meet(intervals):
    left = max(l for l,r in intervals)
    right = min(r for l,r in intervals)
    return (left,right) if left<=right else None


def paired(a, b):
    # The ordered pair is (5-d, 5+d), 0 <= d <= 3.
    bounds = meet([(0,3),(5-a[1],5-a[0]),(b[0]-5,b[1]-5)])
    return (64-bounds[1]**2,64-bounds[0]**2) if bounds else None


def triple(B):
    # Write z=p-5. Each ordered root on its own branch of z^3-3z=c.
    bounds = []
    for I,J in zip(B, [(3,4),(4,6),(6,7)]):
        sub = meet([I,J])
        if not sub:
            return None
        xs = [488+(p-5)**3-3*(p-5) for p in sub]
        bounds.append((min(xs),max(xs)))
    return meet(bounds)


def separated(P,B):
    # At every lower and upper endpoint, the polynomial alternates in sign.
    # Strictly separated windows leave room for at most one root apiece
    # once all N have been accounted for, including boundary contact.
    require(len(P)==len(B) and all(s[1]<t[0] for s,t in zip(B,B[1:])),P,B)
    bounds = []
    C = center(P)
    for i,(x,y) in enumerate(B):
        cuts = [C-prod(p-q for p in P) for q in (x,y)]
        bounds.append(cuts if i%2==0 else cuts[::-1])
    return meet(bounds)


@dataclass
class Case:
    name: str
    pts: list
    B: list
    ends: object
    eta: F = F(1,256)
    s: F = ZERO
    steps: tuple = (F(1,112),)
    a: F = F(2)
    b: F = F(8)
    mode: str = "solve"
    query: bool = True

    @property
    def n(self):
        return len(self.pts)

    @property
    def t(self):
        return sum(self.steps,ZERO)

    def heat(self,C):
        const = center(self.pts)
        E = sum(const/(p+3) for p in self.pts)
        return 4*self.t*(sum(self.pts)-5*self.n)+64*self.t*E/C

    def risk(self):
        return (self.heat(self.ends[0])-self.heat(self.ends[1]))/2

    def questions(self):
        if self.query and self.mode in ("solve","full") and self.ends:
            r = self.risk()
            e = F(1,2**71)
            return [r-e,r,r+e]
        return []

    def request(self):
        v = [self.name,self.mode,self.n,self.a,self.b,self.s,self.t,self.eta,len(self.steps),
             *self.steps,*powers(self.pts,self.a,self.s)]
        for low,high in self.B:
            v += [low,high]
        z = self.questions()
        if z:
            v += ["?", *z]
        return " ".join(map(str,v))


def energies(case,degree):
    # Compute coefficients from the alternating Taylor series times (1+x)/(1-x).
    clock = [F(256)*dt/(17*(4+3*case.b)) for dt in case.steps]
    coeff = [F((-2)**j,factorial(j)) for j in range(degree+1)]
    poly = [z+2*sum(coeff[:i], ZERO) for i,z in enumerate(coeff)]
    lo = hi = ONE
    for x in clock:
        p = sum(z*x**i for i,z in enumerate(poly))
        lo *= (1-x)*p/(1+x)
        hi *= ((1-x)*p+x**(degree+1))/(1+x)
    u = -2*sum(clock,ZERO)
    v = sum(u**j/factorial(j) for j in range(2*degree+14))
    require(lo<=v<=v-u**(2*degree+13)/factorial(2*degree+13)<=hi,case.name)
    pot = F(2)*case.n/(4+3*case.b)
    A = prod((1+x)**(-2) for x in clock)
    B = prod((1-x)**2 for x in clock)
    return tuple(pot*(1-x) for x in (hi,lo,A,B))


def evaluate(o,row):
    fields = row.split()
    require(fields[0]==o.name, o.name,row)
    result = {"name":o.name,"n":o.n,"branch":fields[1]}
    if o.mode=="record":
        require(fields[1]=="record" and len(fields)==8,row)
        selectors = [(fields[i], F(fields[i+1]),int(fields[i+2])) for i in (2,5)]
        # For pairs, check independently that the selected ranked tests retain all d.
        constraints = []
        for side,w,k in selectors:
            require(k in (0,1) and side in ("above","below"),row)
            if side=="below":
                require(w==o.B[k][0],row)
                constraints.append((0,5-w) if k==0 else (w-5,3))
            else:
                require(w==o.B[1-k][1],row)
                constraints.append((0,w-5) if k==0 else (5-w,3))
        bounds = meet([(0,3),*constraints])
        whole = (64-bounds[1]**2,64-bounds[0]**2) if bounds else None
        require(whole==o.ends,o.name,o.B,selectors,whole,o.ends)
        return result
    if o.mode=="span":
        require(fields[1]=="span" and len(fields)==4,row)
        C = center(o.pts)
        a, b = map(F,fields[2:])
        pool = {(o.a+3)**o.n, (o.b+3)**o.n, ZERO, ONE}
        pool.update(C-prod(z-u for z in o.pts) for I in o.B for u in I)
        require(a in pool and b in pool,row)
        if o.ends:
            require(a<=o.ends[0]<=o.ends[1]<=b,row,o.ends)
        return result
    if not o.ends:
        require(fields==[o.name,"absent"],row,o.B)
        return result
    require(fields[1] in ("direct","full"),row)
    require(len(fields)==17+len(o.questions()),row)
    count,degree = map(int,fields[2:4])
    l,u,low,high,r,s,j,P,S,Fric,X,Y,Z = map(F,fields[4:17])
    wanted = o.risk()
    require(fields[17:]==["EQ" if q==wanted else "GT" if q<wanted else "LT"
                          for q in o.questions()],row,wanted)
    require(l<=o.ends[0]<=o.ends[1]<=u and (low,high)==(o.heat(u),o.heat(l)),o.name,row,o.ends)
    require(2*S==low+high and 2*r==high-low and j==max(r,s),row)
    require(wanted<=j<wanted+o.eta and 0<=s<o.eta/2,o.name,wanted,j)
    if fields[1]=="direct":
        require(o.mode=="solve" and count==0 and (l,u)==o.ends and r==wanted,
                o.name,o.ends,r,wanted)
        require(r==0 or j==r,row)
        eps = min(o.eta,2*r) if r else o.eta
    else:
        require(count>0 and 0<=o.heat(o.ends[1])-low<o.eta and
                0<=high-o.heat(o.ends[0])<o.eta,row)
        eps = o.eta
    m = ceil(2*(o.n+1)/((3*o.b+4)*eps))
    require(14**degree<=m<14**(degree+1),o.name,m,degree,eps)
    fl,fh,B,V = energies(o,degree)
    G = 4*o.t*(sum(o.pts)+3*o.n)
    require(P+S+Fric==G and Fric==16*o.t*o.n and 2*s==fh-fl,row)
    require(2*(X+G)==fl+fh and X+G+Y==B and Z==V-B and P+S+Fric+X+Y+Z==V,row)
    result.update(count=count,degree=degree,risk=wanted,reported=j,queries=len(o.questions()))
    return result


def suite():
    R = Random(423019)
    pair = [F(2),F(8)]
    groups = [[(2,4),(5,7)],[(2,8),(2,8)],[(2,2),(8,8)],[(5,5),(5,5)],
              [(2,4),(4,5)],[(3,4),(6,8)],[(1,3),(4,9)],[(3,7),(3,7)]]
    for j in range(44):
        lo = sorted(R.sample(range(2,18),2))
        hi = sorted([R.randrange(x,20) for x in lo])
        groups.append([(F(x,2),F(y,2)) for x,y in zip(lo,hi)])
    for i,B in enumerate(groups):
        ends = paired(*B)
        for mode in ("record","span","solve"):
            yield Case(f"pair{i}_{mode}",pair,B,ends,mode=mode,query=i<10 or i%7==0)
        if i in (0,2,3,5,7):
            yield Case(f"base{i}",pair,B,ends,mode="full")
    tri = [F(3),F(6),F(6)]
    ranges = [[(3,4),(F(9,2),F(11,2)),(6,7)],[(3,3),(6,6),(6,6)],
              [(4,4),(4,4),(7,7)],[(3,4),(5,6),(6,7)],[(3,4),(4,6),(6,7)],
              [(2,8)]*3,[(3,4),(3,4),(6,6)],[(4,5),(5,6),(6,7)]]
    for i in range(14):
        x,y = sorted(R.sample(range(33,48),2))
        ranges.append([(F(3),F(4)),(F(x,8),F(y,8)),(F(6),F(7))])
    for i,B in enumerate(ranges):
        ends = triple(B)
        yield Case(f"third{i}",tri,B,ends,query=i<7 or i%3==0)
        if i in (0,1):
            yield Case(f"third_full{i}",tri,B,ends,mode="full")
    for n in (2,3,4,5,6,7,8,10,12,16):
        P = [F(5,2)+F(5*i,n-1) for i in range(n)]
        for j in range(2):
            d = F(1,n+2)
            B = [(p-d*F(R.randint(1,5),6),p+d*F(R.randint(1,5),6)) for p in P]
            if j==1:
                B[n//2]=(P[n//2],P[n//2])
            yield Case(f"split{n}_{j}",P,B,separated(P,B),F(1,2**(7+n)),F(j,224),
                       steps=(F(1,448),ZERO,F(3,448)))
    for n in (2,3,5,6,8):
        P = sorted(F(2+(i%3)*3) for i in range(n))
        yield Case(f"multiple{n}",P,[(p,p) for p in P],(center(P),center(P)),
                   F(1,8192),F(1,448))
    yield Case("no_time",pair,groups[0],paired(*groups[0]),steps=())
    yield Case("zero_grid",pair,groups[0],paired(*groups[0]),steps=(ZERO,ZERO))


def invalid():
    core = "solve 2 2 8 0 1/112 1/100 1 1/112 8 58/7 2 4 5 7"
    for i,params in enumerate(["",core+" ?",core+" ? /9",core+" ? 4/0",core+" ? 2 ? 3",
                               core.replace("solve","rank"),core[:-2],core.replace(" 5 "," - "),
                               core.replace(" 58/7 "," 1.0 "),core.replace(" 2 "," -2 ",1),
                               core.replace("solve","record")+" ? 1"]):
        yield f"bad{i} {params}".strip(), f"bad{i} malformed"
    for i,params in enumerate([core.replace("2 4 5 7","2 8 3 7"),
                               core.replace("2 4 5 7","5 7 2 4"),
                               core.replace("1/100","0"),core.replace("1/112","1/111",1),
                               core.replace("8 58/7","9 58/7"),
                               core.replace("8 0 1/112","8 -1 1/112"),
                               core.replace("2 2 8","2 1 8")]):
        yield f"domain{i} {params}",f"domain{i} domain"
    yield "data " + core.replace("8 58/7","8 12"),"data absent"
    yield "reverse " + core.replace("2 4 5 7","2 4 6 5"),"reverse absent"


def run(dest,cmd):
    cases = list(suite())
    extra = list(invalid())
    inputs = [o.request() for o in cases]+[p for p,_ in extra]
    require(len(inputs)==len({r.split()[0] for r in inputs}))
    dest.mkdir(parents=True,exist_ok=True)
    req = dest/"requests.txt"
    res = dest/"results.txt"
    req.write_text("\n".join(inputs)+"\n")
    with req.open() as inp, res.open("w") as out:
        subprocess.run(cmd,stdin=inp,stdout=out,timeout=1800,check=True)
    replies = res.read_text().splitlines()
    require(len(replies)==len(inputs),len(replies),len(inputs))
    rows = [evaluate(o,s) for o,s in zip(cases,replies)]
    for (_,want),got in zip(extra,replies[len(cases):]):
        require(want==got,want,got)
    with (dest/"audit.csv").open("w",newline="") as f:
        w = csv.DictWriter(f,fieldnames="name n branch count degree risk reported queries".split(),
                           lineterminator="\n")
        w.writeheader()
        w.writerows(rows)
    reports = [x for x in rows if x["branch"] in ("direct","full")]
    stats = dict(inputs=len(inputs),invalid_or_empty_controls=len(extra),
                 sizes=sorted({o.n for o in cases}),queries=sum(x["queries"] for x in reports),
                 branches={t:sum(s.split()[1]==t for s in replies) for t in
                           ("direct","full","span","record","absent","domain","malformed")},
                 positive_direct=sum(x["risk"]>0 and x["branch"]=="direct" for x in reports),
                 max_order=max(x["degree"] for x in reports),
                 max_depth=max(x["count"] for x in reports))
    (dest/"summary.json").write_text(json.dumps(stats,indent=2)+"\n")
    print(json.dumps(stats,sort_keys=True))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("dest",type=Path,nargs="?",default=ROOT.parent/"build"/"raw-rank-cases")
    parser.add_argument("--lean",type=Path,help="optional path to a standalone driver")
    opts = parser.parse_args()
    run(opts.dest,[str(opts.lean.resolve())] if opts.lean else
        [sys.executable,"-B",str(ROOT.parent/"run.py"),"raw-rank"])
