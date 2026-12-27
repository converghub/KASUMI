#!/usr/bin/env python3
"""Independent analytic checks on genuinely 3-D storage graphs, using only stdlib."""
import hashlib
import itertools
import json
import math
from fractions import Fraction as Q

from cascade_pressure_exact_test import BUILD, invoke
from cascade_pressure_exact_verify import Problem, require, verify_packet


def grid(n, torus):
    cells = list(itertools.product(range(n), repeat=3))
    index = {x: i for i, x in enumerate(cells)}
    edges = []
    for x in cells:
        for d in range(3):
            y = list(x)
            y[d] += 1
            if y[d] == n and not torus:
                continue
            y[d] %= n
            edges.append((index[x], index[tuple(y)], d))
    return cells, edges


def periodic(n, a):
    """One alternating mode of the 3-D periodic Laplacian, eigenvalue 12."""
    require(n % 2 == 0, 'periodic checkerboard')
    v, e = grid(n, True)
    h = [(-1)**sum(x) for x in v]
    vs = tuple((0, 12, x/(1+a)) for x in h)
    es = tuple((i, j, 1, h[j]-h[i], 0) for i, j, _ in e)
    return Problem(f'torus_{n}', 6*n**3*a*a/(1+a)**2, vs, es)


def box(n, a):
    """A nonspectral family. Choose a flux, then build p, u at a single t."""
    v, e = grid(n, False)
    weights = [Q(1+(i+2*j+3*d) % 7, 2+d) for i, j, d in e]
    f = [Q((3*i-j+4*d) % 11-5, 1+d) for i, j, d in e]
    net = [Q(0)]*len(v)
    for (i, j, _), flux in zip(e, f):
        net[i] -= flux
        net[j] += flux
    s = [(0, 1+i % 4) if sum(x) % 2 else (2+i % 3, 0) for i, x in enumerate(v)]
    p = [r/((1-a)*x+a*y) for (x, y), r in zip(s, net)]
    require(any((y-x)*z != 0 for (x, y), z in zip(s, p)), 'nonunique peak')
    vs = tuple((x, y, z) for (x, y), z in zip(s, p))
    es = tuple((i, j, w, flux+w*(p[j]-p[i]), flux)
               for (i, j, _), w, flux in zip(e, weights, f))
    return Problem(f'box_{n}', 0, vs, es)


def experiments():
    for generator, n, a in [(periodic, 2, Q(1, 3)), (periodic, 4, Q(2, 7)),
                             (periodic, 6, Q(1, 2)), (box, 2, Q(2, 5)), (box, 3, Q(1, 3))]:
        data = generator(n, a)
        for tag, diff in (('lt', 1), ('eq', 0), ('gt', -1)):
            q = data.q + Q(diff, 2**70)
            yield Problem(data.name+'_'+tag, q, data.vertices, data.faces), tag, data.q, a


def main():
    BUILD.mkdir(exist_ok=True, parents=True)
    tests = list(experiments())
    data = ''.join(problem.encode()+'\n' for problem, *_ in tests)
    (BUILD/'volume.in').write_text(data)
    cost, raw = invoke('volume', data, '--scheduled')
    generation, packets = invoke('volume-packets', data, '--scheduled-certificate')
    check, replay = invoke('volume-check', packets, '--check')
    rows = raw.splitlines()
    certs = packets.splitlines()
    require(len(rows) == len(tests) == len(certs), 'incomplete volume run')
    require(replay.splitlines() == [problem.name+' accepted '+tag
                                    for problem, tag, _, _ in tests], 'packet replay')
    results = []
    for (problem, tag, value, a), row, packet in zip(tests, rows, certs):
        report, count = row.rsplit(' ', 1)
        i, answer, depth, low, high, sample, lower, upper, slope = report.split()
        require((i, answer) == (problem.name, tag), 'wrong volume decision')
        l, r, t, L, U, d = map(Q, (low, high, sample, lower, upper, slope))
        require(0 <= l <= a <= r <= 1 and r-l == Q(1, 2**int(depth)), 'window')
        require(l <= t <= r and U == L+max((l-t)*d, (r-t)*d), 'tangent')
        require(L <= value <= U, 'analytic maximum')
        require(tag != 'eq' or (L == U == value and t == a), 'exact location')
        if i.startswith('torus'):
            scale = 6*len(problem.vertices)
            require(L == scale*(t/(1+t)-t/(1+a)**2), 'periodic value')
            require(d == scale*(1/(1+t)**2-1/(1+a)**2), 'periodic slope')
        verify_packet(problem, packet, report)
        k = ((a.numerator+a.denominator)**2).bit_length()
        require(int(count) <= k + 3*math.isqrt(k) + 2, 'volume budget')
        results.append(dict(name=i, vertices=len(problem.vertices), faces=len(problem.faces),
                            peak=str(a), value=str(value), sample=str(t), calls=int(count)))
    summary = dict(cases=len(tests), seconds=round(cost, 3), certificate=round(generation, 3),
                   replay=round(check, 3), input_sha256=hashlib.sha256(data.encode()).hexdigest(),
                   report_sha256=hashlib.sha256(raw.encode()).hexdigest(), results=results)
    (BUILD/'volume.json').write_text(json.dumps(summary, indent=2)+'\n')
    print(json.dumps({k: v for k, v in summary.items() if k != 'results'}, indent=2))


if __name__ == '__main__':
    main()
