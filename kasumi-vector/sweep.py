# /// script
# requires-python = ">=3.12"
# dependencies = ["numpy==2.2.6"]
# ///
import csv
from pathlib import Path
import numpy as np
import compare as c

def luma(p):
    a=np.memmap(p,mode='r',dtype='uint8').reshape(10,540,960,4)
    return (a[...,0]*.0722+a[...,1]*.7152+a[...,2]*.2126)/255.

def block(a):
    return a.reshape(10,270,2,480,2).mean((2,4))

def score(a,b):
    ma,mb=block(a),block(b)
    mask=c.CENTRE & (ma>c.THRESHOLD)
    ssim=(2*ma*mb+.0001)*(2*(block(a*b)-ma*mb)+.0009)/((ma*ma+mb*mb+.0001)*(block(a*a+b*b)-ma*ma-mb*mb+.0009))
    w=np.maximum(ma[:,c.CENTRE]-.42,0)
    v=np.maximum(mb[:,c.CENTRE]-.42,0)
    mass=np.abs(v.sum(1)/w.sum(1)-1)
    x,y=np.where(c.CENTRE)
    dist=[]
    for theta in np.arange(32)*np.pi/32:
        proj=8*(x*np.cos(theta)+y*np.sin(theta))
        idx=np.argsort(proj)
        delta=w/w.sum(1,keepdims=True)-v/v.sum(1,keepdims=True)
        dist.append((np.abs(np.cumsum(delta[:,idx],axis=1)[:,:-1])*np.diff(proj[idx])).sum(1))
    return dict(full=ssim.mean(),smoke=np.mean([s[m].mean() for s,m in zip(ssim,mask)]),mass=mass.mean(),sw1=np.mean(dist))

if __name__=='__main__':
    path=Path('build/sweep')
    a=luma(path/'ref.raw')
    with open('measurements/sweep/results.csv','w') as f:
        out=csv.DictWriter(f,fieldnames=('config','full','smoke','mass','sw1'))
        out.writeheader()
        for p in sorted(path.glob('*-*.raw')):
            d=score(a,luma(p))
            out.writerow(dict(config=p.stem,**d))
            print(p.stem,*(f'{k}:{v:.5f}' for k,v in d.items()))
