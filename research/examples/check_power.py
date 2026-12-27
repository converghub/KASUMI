"""Check the two-order theorem at exact boundaries and compare both search paths."""
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial
from pathlib import Path
from statistics import median
import csv
import json
import subprocess
import sys


HERE = Path(__file__).resolve().parent
if hasattr(sys, 'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)


@lru_cache(None)
def coeff(n):
    return sum(Q((-2)**j, factorial(j))*(1 if j==n else 2) for j in range(n+1))


def widths(H, k):
    # rho = 25/2, N=2, T=1/128. The total pressure observation allows the entire box.
    scale = Q(2,25)
    X = [128*h*scale/17 for h in H]
    S = scale*sum(x**(k+1) for x in X)
    low = high = 1
    for x in X:
        if not x:
            continue
        polynomial = sum(coeff(i)*x**i for i in range(k+1))
        a = (1-x)*polynomial/(1+x)
        low *= a
        high *= a+x**(k+1)/(1+x)
    h = scale*(high-low)
    assert Q(6,7)*S <= h <= S/(1+sum(X))
    return h,S


def data():
    k0 = 0
    for j,w in enumerate([[1],[1,4,1,0],[5,4,3,2,1,0,0,1],[1]*16]):
        H = [Q(v,128*sum(w)) for v in w]
        for k in [0,1,2,4,8,16,32,48]:
            h,S = widths(H,k)
            assert h>0
            for label,y in [('lower',Q(6,7)*S),('near',h-Q(1,2**120)*h),('equal',h),('upper',S)]:
                # At y=6S/7 equality is a candidate, not necessarily acceptance.
                first = k if h<=y else k+1
                z,s = widths(H, first)
                assert z<=y and (first==0 or widths(H,first-1)[0]>y)
                assert widths(H,k+1)[0]*12<=y
                if k:
                    assert Q(6,7)*widths(H,k-1)[1]>y
                line = ' '.join(map(str,[2,7,4,14,y,len(H),*H,2,7,2,7]))
                yield f'b{k0}',line,j,label,k,first,z
                k0+=1


def main(folder, repeats):
    if not __debug__ or repeats<1:
        raise ValueError("Expect assertions enabled and a positive repeat count")
    folder.mkdir(exist_ok=True,parents=True)
    cases=list(data())
    lines=[]
    for r in range(repeats):
        for i,(key,line,*_) in enumerate(cases):
            order=('auto','scan') if (r+i)%2==0 else ('scan','auto')
            lines.extend(f'{key}-{r}-{mode} {mode} {line}' for mode in order)
    text='\n'.join(lines)+'\n'
    (folder/'cases.in').write_text(text)
    cmd=[str(HERE/'cascade-box.sh')] if (HERE/'cascade-box.sh').is_file() else [
        sys.executable,str(HERE.parent/'run.py'),'ledger']
    with (folder/'cases.in').open() as f, (folder/'cases.out').open('w') as g:
        subprocess.run(cmd,stdin=f,stdout=g,check=True)
    answers=(folder/'cases.out').read_text().splitlines()
    assert len(answers)==len(lines)
    values={}
    for question,row in zip(lines,answers):
        name,*a,elapsed=row.split()
        assert question.startswith(name+' ') and name not in values and int(elapsed)>0
        values[name]=(a,int(elapsed))
    results=[]
    timings=[]
    for key,line,j,label,k,first,z in cases:
        ref=None
        ta,tb=[],[]
        for r in range(repeats):
            a,t=values[f'{key}-{r}-auto']
            b,u=values[f'{key}-{r}-scan']
            assert a==b and (ref is None or ref==a)
            assert len(a)==30 and a[0]=='bounded' and int(a[12])==first
            assert Q(a[15])==z and Q(a[13])==Q(a[14])==Q(5,32)
            assert Q(a[17])==Q(5,32)+z
            ref=a
            ta.append(t)
            tb.append(u)
        results.append([key,j,label,k,first])
        timings.append([key,j,label,k,first,int(median(ta)),int(median(tb)),median(tb)/median(ta)])
    head=['id','partition','boundary','candidate','order']
    for name,title,rows in [('orders', head,results),
                           ('timings',head+['auto_ns','scan_ns','scan_over_auto'],timings)]:
        with (folder/(name+'.csv')).open('w',newline='') as f:
            w=csv.writer(f)
            w.writerow(title)
            w.writerows(rows)
    summary=dict(inputs=len(results), accepted_first=sum(k==n for _,_,_,k,n in results),
                 accepted_next=sum(k!=n for _,_,_,k,n in results),
                 max_order=max(n for *_,n in results))
    (folder/'summary.json').write_text(json.dumps(summary,sort_keys=True,indent=2)+'\n')
    print(summary)
    for k in sorted(set(t[3] for t in timings)):
        block=[t for t in timings if t[3]==k]
        print(k, 'median of pointwise ratios',round(median(t[-1] for t in block),3),
              'ratio of sums',round(sum(t[-2] for t in block)/sum(t[-3] for t in block),3))


if __name__=='__main__':
    main(Path(sys.argv[1]),int(sys.argv[2]) if len(sys.argv)>2 else 3)
