"""Independent replay of a KASWALL1 ledger using Python integers.

No native code, solver, field reductions by exponent or calls into the
production checker. The optional order manifest is verified independently.
This is an additional implementation test, not a proof about Python or I/O.
"""
from __future__ import annotations

import argparse
from array import array
import hashlib
import json
import math
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
import struct
import sys
import time


def check(condition, note):
    if not condition:
        raise ValueError(note)


def file_hash(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 19), b""):
            h.update(chunk)
    return h.hexdigest()


def read_vector(f, typ, n):
    x = array(typ)
    x.fromfile(f, n)
    return x


def read_pair(snapshot, witness, dual):
    check(sys.byteorder == "little", "need little endian typed arrays")
    with snapshot.open("rb") as f:
        magic, w, h, d, tick, version, flags = struct.unpack("<8s6I", f.read(32))
        n = w*h*d
        check(magic == b"KASWALL1" and (version, flags) == (1, 0), "snapshot format")
        check(1 <= n <= 2**24 and max(w,h,d) <= 4096, "grid size")
        mask = read_vector(f, "b", n*4)
        pred, saved = (read_vector(f, "H", n*4) for _ in range(2))
        raw = read_vector(f, "f", n*2)
        check(f.read(1) == b"", "extra snapshot bytes")
    with witness.open("rb") as f:
        check(struct.unpack("<8s6I", f.read(32)) == (b"KASPROJ1", w,h,d,tick,48,2 if dual else 1),
              "witness format")
        trial = read_vector(f, "q", n*2 if dual else n)
        check(f.read(1) == b"", "extra trial bytes")
    check(all(math.isfinite(t) for t in raw), "nonfinite pressure")
    check(all(abs(x) < 1<<57 for x in trial), "trial out of range")
    return (w,h,d,tick), mask, pred, saved, raw, trial


def forest(n, strides, mask):
    ancestors = array("i", [-2])*n
    order, roots = array("i"), 0
    for r in range(n):
        if mask[4*r+3] < 0 or ancestors[r] != -2:
            continue
        head = len(order)
        roots += 1
        ancestors[r] = -1
        order.append(r)
        while head < len(order):
            i = order[head]
            head += 1
            for axis, s in enumerate(strides):
                if mask[4*i+axis] > 0 and ancestors[i+s] == -2:
                    ancestors[i+s] = i
                    order.append(i+s)
                if i >= s and mask[4*(i-s)+axis] > 0 and ancestors[i-s] == -2:
                    ancestors[i-s] = i
                    order.append(i-s)
    return ancestors, order, roots


def interval(x, y):
    check(x <= y, "empty interval")
    return [str(x), str(y)]


def sign(bounds):
    l, r = map(F, bounds)
    if l > 0:
        return "positive"
    if r < 0:
        return "negative"
    return "zero" if l == r == 0 else "unresolved"


def validate_radius(radius, a, b):
    t = radius*(1<<97)
    check(t.denominator == 1 and t >= 0 and t*t >= a*b and (t == 0 or (t-1)**2 < a*b),
          "outward rounding")


@lru_cache(maxsize=1)
def half_tables():
    # Use standard-library conversion for every half bit pattern.
    dec16 = tuple(struct.unpack("<e", struct.pack("<H", t))[0] for t in range(65536))
    dec48 = tuple(int(t*(1<<48)) if math.isfinite(t) else None for t in dec16)
    return dec16, dec48


def replay(snapshot: Path, directory: Path, audit=None):
    witness, claim = directory / "trial.q48", directory / "report.json"
    result = json.loads(claim.read_text())
    files = {"snapshot": file_hash(snapshot), "witness": file_hash(witness)}
    check(result["sha256"] == files and result["mode"] in ("single", "dual"), "trial identity")
    dual = result["mode"] == "dual"
    check(result["schema"] == "KASUMI wall ledger 1", "schema")
    sizes, mask, pred, saved, raw, trial = read_pair(snapshot, witness, dual)
    w, h, d, tick = sizes
    n, strides = w*h*d, (1,w,w*h)
    dec16, dec48 = half_tables()
    s149 = float(1<<149)
    bin32, bin16 = struct.Struct("<f"), struct.Struct("<e")

    def cast32(x):
        return bin32.unpack(bin32.pack(x))[0]

    def cast16(x):
        return bin16.unpack(bin16.pack(x))[0]

    pres = raw[::2]
    # Use the polar velocity z and its potential directly. Unlike the
    # native implementation, the second lifting does not use the v load.
    if dual:
        q = trial[::2]
        ztrial = [2*b-a for a,b in zip(q,trial[1::2])]
    else:
        q = trial
        ztrial = [-a for a in q]
    del trial
    div_u, div_v = [0]*n, [0]*n
    tree_c, tree_z = [0]*n, [0]*n
    cu = cv = cc = cz = cu_raw = cv_raw = gap_sq = 0
    e0 = e1 = e2 = e01 = e12 = e23 = e03 = 0
    ambiguous = low = high = faces = 0
    mismatch = [[0]*3 for _ in range(2)]
    for axis, (size, s) in enumerate(zip((w,h,d), strides)):
        for i in range(n):
            k, j = 4*i+axis, i+s
            active = mask[4*i+3] >= 0 and i//s % size != size-1 and mask[4*j+3] >= 0
            check((mask[k] > 0) == active, "open-face topology")
            iu, iv = dec48[pred[k]], dec48[saved[k]]
            check(iu is not None and iv is not None and max(abs(iu),abs(iv)) < 1<<57,
                  "velocity envelope")
            if not active:
                check(iu == iv == 0, "closed-face value")
                continue
            faces += 1
            div_u[i] -= iu
            div_u[j] += iu
            div_v[i] -= iv
            div_v[j] += iv
            cu += iu*iu
            cv += iv*iv
            c = iu + q[i] - q[j]
            z = 2*iv-iu + ztrial[i]-ztrial[j]
            tree_c[i] -= c
            tree_c[j] += c
            tree_z[i] -= z
            tree_z[j] += z
            cc += c*c
            cz += c*z
            if not dual:
                gap_sq += (iv-c)**2

            # Binary64 can represent sums of two binary32 operands exactly
            # whenever the exponent gap is at most 29. With larger gaps the
            # smaller operand lies strictly inside the binary32 rounding cell.
            u, v = dec16[pred[k]], dec16[saved[k]]
            pi, pj = pres[i], pres[j]
            dp = cast32(pi-pj)
            added = cast32(u+dp)
            check(cast16(added) == v, "projection replay")
            y0 = (iu<<101) + int(pi*s149) - int(pj*s149)
            y1 = (iu<<101) + int(dp*s149)
            y2 = int(added*s149)
            y3 = iv<<101
            e0 += y0*y0
            e1 += y1*y1
            e2 += y2*y2
            e01 += (y1-y0)**2
            e12 += (y2-y1)**2
            e23 += (y3-y2)**2
            e03 += (y3-y0)**2
            if audit is not None:
                choices = [added]
                for o, alt in enumerate((cast32(cast32(u+pi)-pj), cast32(cast32(u-pj)+pi))):
                    if abs(alt) < 1024 and cast16(alt) == v:
                        choices.append(alt)
                    else:
                        mismatch[o][axis] += 1
                ambiguous += min(choices) != max(choices)
                low += int(min(map(abs, choices))*s149)**2
                high += int(max(map(abs, choices))*s149)**2
    del ztrial,pres
    rounded = rhs_error = 0
    for i in range(n):
        check(dec48[pred[4*i+3]] is not None and dec48[saved[4*i+3]] is not None, "fourth channel")
        exp, observed = div_u[i]<<101, int(raw[2*i+1]*s149)
        cu_raw += div_u[i]**2
        cv_raw += div_v[i]**2
        if observed != exp:
            rounded += 1
            rhs_error += (observed-exp)**2
            parts = []
            for j, s in enumerate(strides):
                inc = dec16[pred[4*(i-s)+j]] if i >= s else 0.
                parts.append(cast32(inc-dec16[pred[4*i+j]]))
            check(any(cast32(x+cast32(y+z)) == raw[2*i+1] for x,y,z in
                      [(parts[a], parts[a-2], parts[a-1]) for a in range(3)]), "rounded RHS")
    del div_u,div_v,raw
    parents, order, roots = forest(n, strides, mask)
    a = b = corr = 0
    for i in reversed(order):
        p = parents[i]
        x, y = tree_c[i], tree_z[i]
        if p == -1:
            check(x == y == 0, "root imbalance")
            continue
        tree_c[p] += x
        tree_z[p] += y
        a += x*x
        if dual:
            # Orientation cancels in the Gram entries.
            b += y*y
            corr += x*y
        else:
            # k=h+2*(v-c). Only tree values of h contribute to the
            # cross term. The gap square above includes every open face.
            low_i, high_i = sorted((p,i))
            axis = next(j for j,s in enumerate(strides)
                        if high_i-low_i == s and mask[4*low_i+j] > 0)
            idx = 4*low_i+axis
            gap = dec48[saved[idx]] - dec48[pred[idx]] - q[low_i] + q[high_i]
            corr += (x if p<i else -x)*gap
    if not dual:
        b, corr = a+4*corr+4*gap_sq, a+2*corr
    check(result["grid"] == dict(width=w, height=h, depth=d, tick=tick, faces=faces,
                                 fluid=len(order), components=roots, rounded_rhs=rounded), "grid")
    scale, fine = F(1,1<<96), F(1,1<<298)
    fixed = {
        "predicted_energy": scale*cu/2, "saved_energy": scale*cv/2,
        "saved_loss": scale*(cu-cv)/2, "rhs_discrepancy_sq": fine*rhs_error,
        "predicted_divergence_sq": scale*cu_raw, "saved_divergence_sq": scale*cv_raw,
        "unrounded_energy": fine*e0/2, "storage_distance_sq": fine*e03,
        "storage_energy_shift": (scale*cv-fine*e0)/2,
    }
    check({k:str(v) for k,v in fixed.items()} == result["fixed"], "exact fixed data")
    radius = F(result["ellipse"]["distance_radius_up"])
    validate_radius(radius, a, b)
    check(result["ellipse"] == dict(gram=[str(scale*i) for i in (a,b,corr)],
                                     twice_kinetic_origin=str(scale*(cv-cc)),
                                     distance_sq_origin=str(scale*(cv-cz)),
                                     distance_radius_up=str(radius)), "Gram reconstruction")
    # Marginals using the integer center of the squared-distance bracket.
    rl, rh = max(0,cc-a)*scale/2, min(cu,cc)*scale/2
    center = scale*(2*cv-2*cz+corr)/2
    regions = {
        "projected_energy": interval(rl,rh),
        "projected_loss": interval(scale*cu/2-rh,scale*cu/2-rl),
        "kinetic_excess": interval(scale*cv/2-rh,scale*cv/2-rl),
        "pressure_error_sq": interval(max(0,fine*e0-2*rh),fine*e0-2*rl),
        "stored_error_sq": interval(max(0,center-radius),center+radius),
    }
    check(result["regions"] == regions and result["sign"] == sign(regions["kinetic_excess"]),
          "scalar intervals or sign")
    before = fine*e0/2
    for key, after, err in [("sub32",fine*e1/2,e01), ("add32",fine*e2/2,e12),
                            ("save16",scale*cv/2,e23)]:
        bounds = interval(after-rh,after-rl)
        check(result["stages"][key] == dict(energy=str(after), work=str(after-before),
                                            step_norm_sq=str(fine*err), kinetic_excess=bounds,
                                            sign=sign(bounds)), "step "+key)
        before = after
    if audit is not None:
        lo, hi = fine*low/2, fine*high/2
        bounds = interval(lo-rh,hi-rl)
        expect = {
            "schema": "KASUMI wall order 1", "sha256": files, "faces": faces,
            "mismatches_u_plus_pi_first": mismatch[0],
            "mismatches_u_minus_pj_first": mismatch[1],
            "uniform_axis_order_forced": all(min(row) > 0 for row in mismatch),
            "ambiguous_before_save": ambiguous, "per_face_energy": interval(lo,hi),
            "per_face_half_work": interval(before-hi,before-lo),
            "per_face_kinetic_excess": bounds, "per_face_sign": sign(bounds),
            "per_face_reversal": {sign(bounds), result["sign"]} == {"positive","negative"},
        }
        check(audit == expect, "order report")
    return faces


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("snapshot", type=Path, help="one .wall or a directory")
    parser.add_argument("directory", type=Path, help="certificate or sweep result")
    parser.add_argument("--all-trials", action="store_true", help="verify all pairs from --keep")
    parser.add_argument("--orders", type=Path, help="optional single order report")
    args = parser.parse_args()
    source, out = args.snapshot, args.directory
    if args.all_trials and not source.is_dir():
        parser.error("--all-trials expects a directory of snapshots")
    if source.is_dir():
        entries = json.loads((out / "orders.json").read_text())
        observed = {v["name"]: v["audit"] for v in entries}
        snapshots = sorted(source.glob("*.wall"))
        check(snapshots and len(observed) == len(entries) and
              set(observed) == {p.stem for p in snapshots}, "snapshot set")
        if args.all_trials:
            claims = json.loads((out / "claims.json").read_text())
            groups = {}
            for row in claims:
                groups.setdefault(row["name"], []).append(row)
            check(set(groups) == set(observed), "claim set")
            paths = []
            for p in snapshots:
                for row in groups[p.stem]:
                    r = row["certificate"]
                    cap, mode = row["steps"], r["mode"]
                    check(mode in ("single", "dual") and type(cap) is int, "trial type")
                    folder = out / f"{p.stem}-{mode}-{cap}"
                    check(json.loads((folder/"report.json").read_text()) == r, "sweep claim")
                    order = observed[p.stem] if row == groups[p.stem][-1] else None
                    paths.append((p,folder,order))
        else:
            paths = [(p, out / (p.stem+"-dual-16"), observed[p.stem]) for p in snapshots]
    else:
        paths = [(source, out, json.loads(args.orders.read_text()) if args.orders else None)]
    total = 0
    for snapshot, folder, audit in paths:
        start = time.perf_counter()
        faces = replay(snapshot, folder, audit)
        total += faces
        print(snapshot.stem, faces, "faces verified", "%.3f s" % (time.perf_counter()-start),
              flush=True)
    print(len(paths), "reports,", total, "faces checked independently")


if __name__ == "__main__":
    main()
