"""Recheck the two trajectory summaries, the negative controls and the timer defect."""
import csv
import math
from pathlib import Path
import struct

root = Path(__file__).resolve().parent


def require(ok, why):
    if not ok:
        raise ValueError(why)


def read(name):
    with (root / (name+'.csv')).open() as stream:
        rows = list(csv.DictReader(stream))
    require(all(math.isfinite(float(n)) for row in rows for n in row.values()), name)
    return rows, (root / (name+'.log')).read_text()


def verify(name, steps, hits, seconds, median, p95, cfl, penetration, w1, w2, d1, d2):
    rows, log = read(name)
    require([int(r['step']) for r in rows] == [1, *range(25,4001,25)], name+' ticks')
    require(all(int(r['flags']) == 0 for r in rows), name+' flags')
    require(sum(int(r['substeps']) for r in rows) == steps, name+' substeps')
    require(max(float(r['max_input_cfl']) for r in rows) == cfl < .88, name+' outflow')
    require(max(float(r['overlap_m']) for r in rows) == penetration, name+' overlap')
    require([float(r['water_m3']) for r in (rows[0], rows[-1])] == [w1,w2], name+' liquid')
    require([float(r['relative_div']) for r in (rows[0], rows[-1])] == [d1,d2], name+' div')
    require(f'{hits} contacts sampled over all rigid substeps' in log.splitlines(), name+' contacts')
    require(f'{seconds}s elapsed, GPU step median {median} ms p95 {p95} ms (3990 samples)'
            in log.splitlines(), name+' timing')
    print(name, 'records',len(rows),'fluid',steps,'rigid',6*steps,'change m3',round(w2-w1,6))


def f32(value):
    return struct.unpack('f', struct.pack('f', value))[0]


def controller():
    left, steps = f32(.003), []
    for rate in (625, 416, 416):
        if left <= 1.e-12:
            break
        dt = f32(left/max(1, math.ceil(left*rate/.88)))
        steps.append(dt)
        left -= dt
    require(len(steps)==3 and steps[2]==2.**-33, 'archived clock')
    print('archived control only, accepted lengths',steps)


if __name__=='__main__':
    verify('safe1',5136,3210771156,332.883,62.6453,125.0405,.87958384,.00227976,
           1062.499949,1062.497476,.00784794,.000150265)
    verify('safe2',6365,7705482074,975.253,285.9323,439.5132,.87996653,.00220881,
           1062.5,1062.496004,.215419,.000196029)
    r, _ = read('first-million')
    require(int(r[-1]['step'])==150 and max(float(x['overlap_m']) for x in r)>.022,'first trial')
    r, log = read('long-million')
    require('failed a numerical check' in log and int(r[-1]['step'])==852 and
            r[-1]['flags']=='2' and float(r[-1]['cfl'])==1.08442, 'failed trial')
    controller()
