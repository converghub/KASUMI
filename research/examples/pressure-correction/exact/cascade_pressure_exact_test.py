#!/usr/bin/env python3
"""Run exact Lean decisions against a second algorithm and adversarial contacts."""
import argparse
import collections
import hashlib
import json
import math
import os
import random
import subprocess
import sys
import time
from fractions import Fraction as Q
from pathlib import Path

from cascade_pressure_exact_verify import (Problem, count_roots, exact_sample, independent_sign,
                                           require, verify, verify_packet)

ROOT = Path(__file__).resolve().parent
TOP = ROOT.parents[2]
BUILD = TOP / "build" / "pressure-correction" / "exact"
EDGE = ((0, 1, 1, 1, 0),)
SEED = 20261227


def family(t, name, delta=0):
    p = 1/(2+t)
    q = t*t/(2*(2+t)**2)
    return Problem(name, q+delta, ((0, 1, p), (0, 1, p)), EDGE)


def named():
    yield Problem("empty", 0, (), ())
    yield Problem("isolated", -2, ((1, 2, 2), (0, 0, 9)), ())
    yield Problem("loops", 1, ((0, 0, 3),), ((0, 0, 2, 2, 0),))
    yield Problem("left", 0, ((0, 1, Q(1, 4)), (0, 0, 0)), EDGE)
    yield Problem("right", 0, ((1, 0, Q(1, 4)), (0, 0, 0)), EDGE)
    yield Problem("flat", 0, ((0, 1, 0), (0, 0, 0)), EDGE)
    yield Problem("no_storage", 0, ((0, 0, 2), (0, 0, 3)), EDGE)
    yield Problem("mixed", Q(1, 10), ((0, 1, 0), (1, 0, 0)), EDGE)
    yield Problem("left_flat_derivative", 0, ((0, 1, Q(1, 2)), (0, 1, Q(1, 2))), EDGE)
    yield Problem("right_flat_derivative", Q(1, 18), ((0, 1, Q(1, 3)), (0, 1, Q(1, 3))), EDGE)
    yield Problem("four_blocks", 0, ((0, 0, 1), (0, 0, 1), (0, 2, 1), (0, 0, 1),
                                   (3, 0, 0), (0, 0, 0), (0, 0, 1)),
                  ((0, 1, 1, 1, 1), (1, 0, 2, -2, 1), (2, 3, 1, 1, 0), (4, 5, 1, 1, 0),
                   (5, 5, 1, 3, 0)))
    for r in (Q(1, 2), Q(1, 3), Q(35, 97), Q(1, 1009), Q(1008, 1009), Q(1, 2**32+15),
              Q(2**63+12345, 2**64+13), Q(10**39+1, 3*10**39+7)):
        yield family(r, f"contact_{r.numerator}_{r.denominator}")
    for exponent in (3, 18, 45, 90):
        ten = 10**exponent
        floor = math.isqrt(2*ten**2)
        for step in (0, 1):
            q = Q(3, 4)-Q(floor+step, 2*ten)
            yield Problem(f"irrational_{exponent}_{step}", q,
                          ((0, 1, Q(1, 2)), (0, 1, 0)), EDGE)
            yield family(Q(1, 3), f"near_{exponent}_{step}", Q((-1)**step, ten))


def random_cases():
    rng = random.Random(SEED)

    def value():
        return Q(rng.randrange(-7, 8), rng.randrange(1, 9))

    def storage():
        return abs(value()) if rng.randrange(3) else Q(0)

    for j in range(72):
        n = rng.randrange(1, 8)
        m = rng.randrange(2*n + 1)
        vs = tuple((storage() if j % 4 else 0, storage() if j % 5 else 0, value())
                   for _ in range(n))
        es = tuple((rng.randrange(n), rng.randrange(n), abs(value()) or Q(1), value(), value())
                   for _ in range(m))
        a = Problem(f"random_{j}_base", value(), vs, es)
        yield a
        for k, t in enumerate((Q(0), Q(1), Q(1, 2))):
            yield Problem(f"random_{j}_{k}", exact_sample(a, t)[0], vs, es)


def altered(row, position, value):
    parts = row.split()
    parts[position] = value
    return ' '.join(parts)


def negative_tests(a, row, expected):
    depth = int(row.split()[2])
    candidates = [(0, "unrelated"), (1, "gt"), (2, str(depth+1)), (3, "-1"), (4, "2"),
                  (5, "-1"), (6, "7"), (7, "11"), (8, "12")]
    for index, val in candidates:
        try:
            verify(a, altered(row, index, val), expected)
        except ValueError:
            continue
        raise RuntimeError(f"undetected mutation of field {index}")
    return len(candidates)


def selfcheck_sturm():
    require(count_roots([Q(1)]) == (0, 0), "constant")
    poly = [Q(1)]
    for root, power in [(Q(1, 3), 2), (Q(1, 2), 3), (Q(3, 4), 4), (Q(11), 5)]:
        for _ in range(power):
            tmp = [Q(0)]*(len(poly)+1)
            for j, c in enumerate(poly):
                tmp[j] -= c*root
                tmp[j+1] += c
            poly = tmp
    require(count_roots(poly) == (3, 1), "multiple roots")


def invoke(name, data, *args):
    start = time.monotonic()
    require(len(args) <= 1, "invalid mode list")
    if args:
        data = "@mode " + args[0] + "\n" + data
    proc = subprocess.run([sys.executable, "-B", "run.py", "pressure-correction"], cwd=TOP, input=data,
                          capture_output=True, text=True, check=False, env=os.environ.copy())
    elapsed = time.monotonic()-start
    (BUILD / (name+'.out')).write_text(proc.stdout)
    (BUILD / (name+'.stderr')).write_text(proc.stderr)
    require(proc.returncode == 0 and not proc.stderr, f'Lean CLI {name} failed: {proc.stderr}')
    return elapsed, proc.stdout


def check_packets(cases, rows, mode='--certificate', prefix=''):
    data = '\n'.join(a.encode() for a in cases)+'\n'
    packet_time, raw = invoke(prefix+'packets', data, mode)
    packets = raw.splitlines()
    require(len(packets) == len(cases), 'packet count')
    start = time.monotonic()
    tighter = sum(verify_packet(a, p, r) for a, p, r in zip(cases, packets, rows))
    independent_time = time.monotonic()-start
    i = next(i for i, a in enumerate(cases) if a.name == 'contact_1_3')
    a = cases[i]
    offset = len(a.encode().split())
    p = packets[i]
    bad = [altered(p, offset+j, v) for j, v in enumerate(('lt', '2', '10', '-6', '7', '-8'))]
    for changed in bad:
        try:
            verify_packet(a, changed, rows[i])
        except ValueError:
            continue
        raise RuntimeError(f'undetected packet change {changed}')
    malformed = [p+' 0', p.rsplit(' ', 1)[0], altered(p, offset, 'wrong'),
                 altered(p, offset+1, '1/0')]
    replay_input = raw+'\n'.join(bad+malformed)+'\n'
    (BUILD/(prefix+'replay.in')).write_text(replay_input)
    check_time, replay = invoke(prefix+'replay', replay_input, '--check')
    valid = [a.name+' accepted '+r.split()[1] for a, r in zip(cases, rows)]
    require(replay.splitlines() == valid + [a.name+' rejected']*len(bad) +
            [a.name+' malformed']*len(malformed), 'replay results')
    return dict(count=len(cases), tighter=tighter, mutations=len(bad), malformed=len(malformed),
                generator_seconds=round(packet_time, 3), checker_seconds=round(check_time, 3),
                python_seconds=round(independent_time, 3),
                sha256=hashlib.sha256(raw.encode()).hexdigest())


def check_schedule(cases, rows):
    data = '\n'.join(a.encode() for a in cases)+'\n'
    elapsed, raw = invoke('scheduled', data, '--scheduled')
    lines = raw.splitlines()
    require(len(lines) == len(cases), 'scheduled report count')
    reports, costs, baseline, contacts = [], [], [], {}
    for a, row, previous in zip(cases, lines, rows):
        report, count = row.rsplit(' ', 1)
        tag, depth, param = verify(a, report, previous.split()[1])
        reports.append(report)
        left, right = map(Q, report.split()[3:5])
        candidate = param != (left+right)/2
        if candidate:
            require(math.isqrt(depth+1) > math.isqrt(depth), 'off-schedule probe')
        calls = int(count)
        require(calls == depth+1 + math.isqrt(depth) + int(candidate), 'call count')
        costs.append(calls)
        fields = previous.split()
        l, r, t = map(Q, fields[3:6])
        baseline.append(2*int(fields[2])+1 + int(t != (l+r)/2))
        if a.name.startswith('contact_'):
            _, num, den = a.name.split('_')
            b = Q(int(num), int(den))
            n = ((b.numerator+b.denominator)**2).bit_length()
            cap = n + 3*math.isqrt(n) + 2
            require(tag == 'eq' and param == b, 'scheduled rational recovery')
            require(calls <= cap, 'scheduled budget')
            contacts[a.name] = dict(depth=depth, calls=calls, cap=cap, baseline=baseline[-1])
    packets = check_packets(cases, reports, '--scheduled-certificate', 'scheduled-')
    return dict(contacts=contacts, seconds=round(elapsed, 3), max_calls=max(costs),
                calls=sum(costs), baseline_calls=sum(baseline), packets=packets,
                sha256=hashlib.sha256(raw.encode()).hexdigest())


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--compare-block', action='store_true',
                        help='also run the exact doubled-system gauge implementation')
    opts = parser.parse_args()
    BUILD.mkdir(exist_ok=True, parents=True)
    selfcheck_sturm()
    cases = list(named()) + list(random_cases())
    require(len({a.name for a in cases}) == len(cases), "duplicate name")
    invalid = {"negative_storage 1 0 0 0 -1 0": "domain",
               "bad_weight 1 1 0 0 0 0 0 0 0 1 0": "domain",
               "bad_index 1 1 0 0 0 0 0 1 1 1 0": "malformed",
               "empty_edge 0 1 0 0 0 1 0 0": "malformed",
               "short 1 0 0 2 3": "malformed",
               "zero_denom 0 0 1/0": "malformed",
               "extra 0 0 0 1": "malformed"}
    data = '\n'.join([a.encode() for a in cases]+list(invalid))+'\n'
    (BUILD / "cases.in").write_text(data)
    lean_seconds, output = invoke('cases', data)
    rows = output.splitlines()
    require(len(rows) == len(cases)+len(invalid), 'output count')
    for row, (source, label) in zip(rows[len(cases):], invalid.items()):
        require(row == source.split()[0]+' '+label, 'CLI validation')
    start = time.monotonic()
    summary, total, depths, changes = {}, collections.Counter(), [], 0
    for a, row in zip(cases, rows):
        try:
            expected = independent_sign(a)
            tag, depth, t = verify(a, row, expected)
            total[tag] += 1
            depths.append(depth)
            if a.name == 'left':
                changes = negative_tests(a, row, expected)
                require(row.endswith('-1/32'), 'adapted slope')
            if a.name.startswith('irrational_'):
                require(tag == ('lt' if a.name.endswith('_0') else 'gt'), 'analytic irrational')
            if a.name.startswith('contact_'):
                _, num, den = a.name.split('_')
                b = Q(int(num), int(den))
                require(tag == 'eq' and t == b, 'analytic contact')
                require(depth <= ((b.numerator+b.denominator)**2).bit_length(), 'depth bound')
            if not a.name.startswith('random_'):
                summary[a.name] = {'tag': tag, 'depth': depth, 'sample': str(t)}
        except Exception as exc:
            raise RuntimeError(f"{a.encode()}\n{row}") from exc
    check_seconds = time.monotonic()-start
    packets = check_packets(cases, rows)
    scheduled = check_schedule(cases, rows)
    report = dict(scheduled=scheduled, seed=SEED, cases=len(cases), rejected=len(invalid), mutations=changes,
                  packets=packets,
                  answers=dict(total), max_depth=max(depths),
                  lean_seconds=round(lean_seconds, 3), verifier_seconds=round(check_seconds, 3),
                  input_sha256=hashlib.sha256(data.encode()).hexdigest(),
                  output_sha256=hashlib.sha256(output.encode()).hexdigest(),
                  named=summary)
    if opts.compare_block:
        block, second = invoke('block', data, '--block')
        require(second == output, 'block and component reports differ')
        report['block_seconds'] = round(block, 3)
        report['runtime_ratio'] = round(block / lean_seconds, 3)
    (BUILD / 'test.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({k: v for k, v in report.items() if k != "named"}, indent=2))


if __name__ == "__main__":
    main()
