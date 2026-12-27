"""Independent exact checks of the pressure-interval example and the six-entry reports."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import factorial
from pathlib import Path
import csv
import json
import random
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
ONE = Q(1)


def f(x):
    return (x-1)**2/(x+3)


def row(pairs, g, upper=False):
    """At the upper endpoint of the response, enumerate every slice vertex for n<=8.
    For larger n this test only generates identical boxes, whose vertices are permutations.
    For the minimum enumerate the two clipping ranks, independently of the event sweep."""
    n = len(pairs)
    lo, hi = zip(*pairs)
    assert sum(lo) <= g <= sum(hi)
    if upper:
        if n>8:
            assert len(set(pairs))==1
            d = hi[0]-lo[0]
            if d==0:
                return sum(map(f,lo))
            k, z = divmod(g-sum(lo),d)
            return k*f(hi[0])+(n-k)*f(lo[0])+(f(lo[0]+z)-f(lo[0]))
        best = None
        for i in range(n):
            for other in product(*(pairs[:i]+pairs[i+1:])):
                p = g-sum(other)
                if lo[i] <= p <= hi[i]:
                    s = sum(map(f,other))+f(p)
                    best = s if best is None else max(best,s)
        assert best is not None
        return best
    if n>8:
        return n*f(g/n)
    for k in range(n+1):
        for r in range(k,n+1):
            gap = g-sum(hi[:k])-sum(lo[r:])
            if k==r:
                if gap!=0 or (k and k<n and hi[k-1]>lo[k]):
                    continue
                return sum(map(f,hi[:k]+lo[r:]))
            level = gap/(r-k)
            candidate = hi[:k]+(level,)*(r-k)+lo[r:]
            if all(p==min(v,max(l,level)) for p,(l,v) in zip(candidate,pairs)):
                return sum(map(f,candidate))
    raise AssertionError((pairs,g))


def centers(bounds, rad):
    intervals = [(u-rad,l+rad) for l,u in bounds]
    if any(a>b for a,b in intervals):
        return None
    ((a,b),(c,d),(e,f0)) = intervals
    x = max(a,c+e,bounds[0][0])
    if x>min(b,d+f0,bounds[0][1]):
        return None
    return x,max(c,x-f0),min(d,x-e)


def extrema(pairs,a,b):
    a = max(a,sum(l for l,u in pairs))
    b = min(b,sum(u for l,u in pairs))
    la,ha = row(pairs,a),row(pairs,a,True)
    lb,hb = row(pairs,b),row(pairs,b,True)
    bounds = [(a,b),(la,hb),(a-ha,b-lb)]
    free = max(u-l for l,u in bounds)/2
    charge = max(free,(b-a+max(ha-la,hb-lb))/3)
    x,ymin,ymax = centers(bounds,charge)
    y = max(row(pairs,x),ymin)
    assert y<=min(row(pairs,x,True),ymax)
    # Meet the limiting independent or joint facet exactly.
    assert centers(bounds,charge-ONE/(10**80)) is None
    return bounds,free,charge,(x,y,x-y)


@lru_cache(None)
def coefficient(n):
    # Expand (1+x)/(1-x) * exp(-2x), without a three-term recurrence.
    return sum(Q((-2)**j,factorial(j))*(1 if j==n else 2) for j in range(n+1))


def expo_bounds(x,n):
    # Exact independent alternating series for exp(-x), x in [0,1].
    assert 0<=x<=1
    m = max(16,2*n+4)
    z = sum((-x)**j/factorial(j) for j in range(m+1))
    return z-x**(m+1)/factorial(m+1),z


def evolution(v,steps,n):
    density = (3*(1+v)+1)/2
    clocks = [Q(128,17)*h/density for h in steps]
    scale = ONE/density
    low = high = imp = pred = ONE
    for x in clocks:
        poly = sum(coefficient(j)*x**j for j in range(n+1))
        left = poly*(1-x)/(1+x)
        low *= left
        high *= left+x**(n+1)/(1+x)
        imp /= 1+x
        pred *= 1-x
    lo,hi = expo_bounds(2*sum(clocks,Q(0)),n)
    assert low<=lo<=hi<=high
    return scale*(1-high),scale*(1-low),scale*(1-imp**2),scale*(1-pred**2)


def verify(index,record,answer):
    mode,low,high,aa,bb,arg,steps,pairs = record
    head,*fields = answer.split()
    assert head==index and int(fields[-1])>=0
    status = fields[0]
    bounds,r0,r,(x,y,z) = extrema(pairs,aa,bb)
    a,b = bounds[0]
    assert list(map(Q,fields[1:12]))==[a,b,*bounds[1],*bounds[2],r0,r,x,y,z],(record,answer)
    t = 4*sum(steps,Q(0))
    n = len(pairs)
    goal = t*r
    unavoidable = t*(b-a)/2
    assert r0<=r<=Q(4,3)*r0
    m0 = 1-16/(low+3)**2
    m1 = 1-16/(high+3)**2
    k = max(1,2*(1+min(m1,1-m0))/3)
    assert r<=k*r0
    if mode=='box':
        assert status=='exact' and len(fields)==13
        return [head,n,status,r0,r,r>r0,'','','','','']
    if status=='symbolic':
        assert mode=='auto' and not arg and goal==unavoidable and t>0 and len(fields)==13
        return [head,n,status,r0,r,r>r0,'',goal,'','','']
    order = int(fields[12])
    e0,e1,be,fe = evolution(high,steps,order)
    h = n*(e1-e0)/2
    shift = max(-h,min(h,t*(x-(a+b)/2)))
    cost = max(goal,h+unavoidable)
    if mode=='auto':
        assert cost<=goal+arg
        for j in range(order):
            lo,hi,_,_ = evolution(high,steps,j)
            assert unavoidable+n*(hi-lo)/2>goal+arg
    else:
        assert order==arg
    assert status==('optimal' if cost==goal else 'bounded')
    e = n*(e1+e0)/2+shift
    terms = [t*(z-n),t*y,4*t*n,e-t*(x+3*n),n*be-e,n*(fe-be)]
    combined = [n*fe-t*(s+3*n) for s in [b,a]]
    assert sum(terms)==n*fe
    assert list(map(Q,fields[13:-1]))==[goal,unavoidable,h,shift,cost,*terms,*combined,e0,e1,be,fe],answer
    exact_ranges = [(t*(w-n),) for w in bounds[2]]
    # Worst individual error is attained at a pressure or solver endpoint.
    tests = [tuple(w[0] for w in exact_ranges),tuple(t*w for w in bounds[1]),(4*t*n,)*2,
             (n*e0-t*(b+3*n),n*e1-t*(a+3*n)),(n*(be-e1),n*(be-e0)),(n*(fe-be),)*2]
    actual = max(abs(u-v) for term,pair in zip(terms,tests) for u,v in [(term,pair[0]),(term,pair[1])])
    assert actual==cost
    return [head,n,status,r0,r,r>r0,order,goal,cost,h,shift]

def suite():
    inputs,valid,rejects = [],{},{}
    def add(tag,mode,lo,hi,a,b,arg,H,P):
        P=tuple(tuple(map(Q,p)) for p in P)
        lo,hi,a,b,arg=map(Q,[lo,hi,a,b,arg])
        tag=f'{tag}-{len(inputs)}'
        valid[tag]=(mode,lo,hi,a,b,arg,list(map(Q,H)),P)
        data=[a,b] if mode=='box' else [lo,hi,a,b,arg,len(H),*H]
        inputs.append(' '.join(map(str,[tag,mode,*data,*(v for p in P for v in p)])))
    def bad(status,s):
        tag=f'bad-{len(rejects)}'
        rejects[tag]=status
        inputs.append(tag+' '+s)
    t=Q(1,128)
    pair=((2,Q(5,2)),(Q(13,2),7))
    for mode,arg in [('box',0),('auto',0),('order',0),('order',1),('auto',Q(1,1000))]:
        add('paper',mode,2,7,Q(69,8),9,arg,[t],pair)
    for n in (1,2,4,16,64,256,1024):
        for delta in (0,Q(1,2),Q(5,2)):
            c=Q(9*n,2)
            add('flat','auto',2,7,c-n*delta,c+n*delta,0,[t],[(2,7)]*n)
    for lo,hi in [(Q(2),Q(7)),(Q(4,3),Q(37,5)),(Q(2),Q(5,2)),(Q(3),Q(99)),(1+Q(1,2**20),Q(10000))]:
        m,M = 1-16/(lo+3)**2,1-16/(hi+3)**2
        for j in (2,5,8,12,20,32,64,128):
            w=(hi-lo)/(2**j)
            d=(M-m)*w/min(M,1-m)
            add('sharp','box',lo,hi,lo+hi-d,lo+hi,0,[],[(lo,lo+w),(hi-w,hi)])
    rng=random.Random(4112607)
    for j in range(216):
        n=1+j%7
        lo,hi=[(Q(2),Q(7)),(Q(11,10),Q(2)),(Q(3),Q(99)),(Q(7,6),Q(7)),(Q(3),Q(3))][j%5]
        grids=sorted([lo+(hi-lo)*rng.randrange(33)/32 for _ in range(2*n)])
        left=grids[:n]
        right=grids[n:]
        if j%6==0:
            left=grids[0::2]
            right=grids[1::2]
        if j%7==1:
            left=[lo]*n
        if j%8==2:
            right=[hi]*n
        P=list(zip(left,right))
        l,h=sum(left),sum(right)
        u,v=sorted([Q(rng.randrange(-2,19),16),Q(rng.randrange(-2,19),16)])
        a=l+(h-l)*min(u,1)
        b=l+(h-l)*max(v,0)
        if j%9==0:
            a=b=(h+l)/2
        T=ONE/(32*(1+(lo+3)/(2*(lo-1))))
        steps=[[],[T],[T/8,T/4,T/2], [T/4,Q(0),T/4],[T/3]*3,[T/10]*10][j%6]
        mode,arg=[('auto',0),('order',0),('auto',Q(1,10**6)),('order',7),('box',0),
                  ('auto',Q(1,10**14)),('auto',Q(1,10**34)),('order',2)][j%8]
        add('sample',mode,lo,hi,a,b,arg,steps,P)
    for mode,arg in [('auto',Q(1,10**40)),('auto',Q(1,10**80)),('order',37)]:
        add('precision',mode,2,7,4,14,arg,[t],[(2,7),(2,7)])
    for n in [8,10,128]:
        add('auto-zero','auto',2,7,2*n,7*n,0,[t],[(2,7)]*n)
    for s in ['box 8 8 2 5 3 4','box 7 9 4 5 2 4','auto 2 7 4 11 0 1 1/128 2 7 3 4']:
        bad('unordered',s)
    for s in ['box 0 1 2 3','box 4 6 2 3','auto 2 7 99 100 0 1 1/128 2 7']:
        bad('empty',s)
    for s in ['box 7 1 2 7','box 7 8 8 7','box 4 6 1 9','box 0 0',
              'auto 2 7 3 5 -1 1 0 2 7','order 2 7 3 5 0 1 -1/8 2 7','order 2 7 3 5 0 1 1/111 2 7',
              'order 2 7 3 5 0 1 1/128 2 8','auto 2 7 3 5 0 0 3/2 3','auto 1 8 3 5 1 0 2 7']:
        bad('domain',s)
    for s in ['box 2 5 2','box 2 5 - 6','box 1/2/3 4 2 5','box 2 5 2 7/0','abc','auto 2 7 4 8 -/7 0 2 7',
              'auto 2 7 4 9 1 9 2 6','order 2 7 4 6 -1 0 2 7','order 2 7 4 6 0 1 /5 2 7']:
        bad('malformed',s)
    return inputs,valid,rejects


def main(dest):
    if not __debug__:
        raise RuntimeError('Testing requires assertions')
    dest.mkdir(exist_ok=True,parents=True)
    inputs,valid,rejects=suite()
    raw='\n'.join(inputs)+'\n'
    (dest/'cases.in').write_text(raw)
    cmd=[str(ROOT/'cascade-box.sh')] if (ROOT/'cascade-box.sh').is_file() else [
        sys.executable,str(ROOT.parent/'run.py'),'ledger']
    run=subprocess.run(cmd,input=raw,capture_output=True,text=True)
    (dest/'cases.out').write_text(run.stdout)
    (dest/'stderr.log').write_text(run.stderr)
    run.check_returncode()
    answers=run.stdout.splitlines()
    assert len(inputs)==len(answers)
    reports=[]
    for src,ans in zip(inputs,answers):
        name=src.split()[0]
        if name in rejects:
            assert ans.split()[:-1]==[name,rejects[name]],ans
        else:
            reports.append(verify(name,valid[name],ans))
    with (dest/'reports.csv').open('w',newline='') as f:
        w=csv.writer(f)
        w.writerow(['id','tiles','status','free','coherent','strict_penalty','order','R','bound','halfwidth','shift'])
        w.writerows(reports)
    detail=dict(total=len(inputs),accepted=len(reports),rejected=dict(Counter(rejects.values())),
                statuses=dict(Counter(r[2] for r in reports)),penalties=sum(r[5] for r in reports),
                shifts=sum(r[-1] not in ('',0) for r in reports),max_tiles=max(r[1] for r in reports),
                max_order=max(r[6] or 0 for r in reports),largest_ratio=str(max(r[4]/r[3] for r in reports if r[3])))
    (dest/'summary.json').write_text(json.dumps(detail,sort_keys=True,indent=2)+'\n')
    print(detail)


if __name__=='__main__':
    main(Path(sys.argv[1]))
