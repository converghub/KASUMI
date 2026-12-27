"""Independent rational graph tests, binary format and tamper checks."""
from __future__ import annotations

import argparse
import math
import random
import struct
import tempfile
from collections import Counter, deque
from fractions import Fraction as F
from pathlib import Path

import cascade_wall_ledger as ledger


def check(ok, what):
    if not ok:
        raise ValueError(what)


def rounding(x, code):
    fmt = "<" + code
    return F(struct.unpack(fmt, struct.pack(fmt, float(x)))[0])


class Grid:
    def __init__(self, dims, walls, rng):
        self.dims, self.walls = dims, set(walls)
        w, h, d = dims
        self.n = w*h*d
        self.vertices = [i for i in range(self.n) if i not in self.walls]
        self.edges = {}
        self.neighbors = [[] for _ in range(self.n)]
        self.index = {}
        for i in self.vertices:
            for axis, (a, maximum, delta) in enumerate(zip((i%w, i//w%h, i//(w*h)),
                                                         dims, (1, w, w*h))):
                j = i + delta
                if a+1 < maximum and j not in self.walls:
                    self.edges[(i, axis)] = j
                    self.index[i, j] = (i, axis)
                    self.neighbors[i].append(j)
                    self.neighbors[j].append(i)
        self.u = {e: F(rng.randint(-27, 27), 128) for e in self.edges}
        self.p = [rounding(F(rng.randint(-310, 310), 999), "f") for _ in range(self.n)]

    def signed_sum(self, u):
        result = [F() for _ in range(self.n)]
        for e, j in self.edges.items():
            i, _ = e
            result[j] += u[e]
            result[i] -= u[e]
        return result

    def corrected(self, u, p):
        return {e: u[e] + p[e[0]] - p[j] for e, j in self.edges.items()}

    def simulate(self):
        self.v = {e: rounding(rounding(x + rounding(self.p[e[0]] - self.p[j], "f"), "f"), "e")
                  for e, j in self.edges.items() for x in (self.u[e],)}

    def write(self, path):
        self.simulate()
        data = bytearray(struct.pack("<8s6I", b"KASWALL1", *self.dims, 1, 1, 0))
        for i in range(self.n):
            data.extend(struct.pack("<4b", *(127*((i, j) in self.edges) for j in range(3)),
                                    -127 if i in self.walls else 0))
        for layer in (self.u, self.v):
            for i in range(self.n):
                data.extend(struct.pack("<4e", *(float(layer.get((i, j), 0)) for j in range(4))))
        for i, rhs in enumerate(self.signed_sum(self.u)):
            if not hasattr(self, "rounded_rhs"):
                check(rounding(rhs, "f") == rhs, "unexpected rounded test data")
            data.extend(struct.pack("<2f", float(self.p[i]), float(rhs)))
        path.write_bytes(data)

    def reference(self):
        """Dense rational row reduction. Free gauge variables are set to zero."""
        a = [[F() for _ in range(self.n+1)] for _ in range(self.n)]
        for i, x in enumerate(self.signed_sum(self.u)):
            a[i][-1] = x
        for (i, _), j in self.edges.items():
            a[i][i] += 1
            a[j][j] += 1
            a[i][j] -= 1
            a[j][i] -= 1
        pivots = []
        for col in range(self.n):
            k = len(pivots)
            r = next((r for r in range(k, self.n) if a[r][col]), None)
            if r is None:
                continue
            a[k], a[r] = a[r], a[k]
            a[k] = [t/a[k][col] for t in a[k]]
            for i in range(self.n):
                if i != k and a[i][col]:
                    a[i] = [x - a[i][col]*y for x, y in zip(a[i], a[k])]
            pivots.append(col)
        check(all(not any(row) for row in a[len(pivots):]), "incompatible input")
        p = [F() for _ in range(self.n)]
        for i, j in enumerate(pivots):
            p[j] = a[i][-1]
        self.components = len(self.vertices) - len(pivots)
        self.star = self.corrected(self.u, p)
        check(not any(self.signed_sum(self.star)), "reference is not solenoidal")

    def lift(self, flow):
        """Use a cut sum of the original face values for each edge of the BFS tree."""
        seen, parent = set(), {}
        strides = 1, self.dims[0], self.dims[0]*self.dims[1]
        for root in self.vertices:
            if root in seen:
                continue
            seen.add(root)
            queue = deque([root])
            while queue:
                i = queue.popleft()
                for j in dict.fromkeys(i+sign*s for s in strides for sign in (1, -1)):
                    if j not in seen and j in self.neighbors[i]:
                        seen.add(j)
                        parent[j] = i
                        queue.append(j)
        result = {e: F() for e in self.edges}
        for child, p in parent.items():
            below = {child}
            for i in parent:
                if parent[i] in below:
                    below.add(i)
            sign = 1 if child > p else -1
            e = self.index[min(child, p), max(child, p)]
            result[e] = sign*sum((flow[f]*((j in below)-(f[0] in below))
                                  for f, j in self.edges.items()), F())
        check(self.signed_sum(result) == self.signed_sum(flow), "invalid test lift")
        return result


def plus(a, b, k=1):
    return {e: a[e] + k*b[e] for e in a}


def dot(a, b):
    return sum((a[e]*b[e] for e in a), F())


def norm(a):
    return dot(a, a)


def verify_bounds(g, folder, r):
    head = r["grid"]
    check(head["components"] == g.components and head["faces"] == len(g.edges), "topology")
    c0 = g.corrected(g.u, g.p)
    kinetic = (norm(g.v) - norm(g.star))/2
    distance = norm(plus(g.v, g.star, -1))
    exact = dict(
        projected_energy=norm(g.star)/2,
        projected_loss=(norm(g.u)-norm(g.star))/2,
        kinetic_excess=kinetic,
        stored_error_sq=distance,
        pressure_error_sq=norm(plus(c0, g.star, -1)),
    )
    rhs = g.signed_sum(g.u)
    check(head["rounded_rhs"] == sum(rounding(x, "f") != x for x in rhs), "rounded RHS")
    fixed = dict(
        rhs_discrepancy_sq=sum(((rounding(x, "f")-x)**2 for x in rhs), F()),
        predicted_energy=norm(g.u)/2, saved_energy=norm(g.v)/2,
        saved_loss=(norm(g.u)-norm(g.v))/2,
        predicted_divergence_sq=sum((x*x for x in g.signed_sum(g.u)), F()),
        saved_divergence_sq=sum((x*x for x in g.signed_sum(g.v)), F()),
        unrounded_energy=norm(c0)/2, storage_energy_shift=(norm(g.v)-norm(c0))/2,
        storage_distance_sq=norm(plus(g.v, c0, -1)),
    )
    check({k:F(v) for k, v in r["fixed"].items()} == fixed, "input data changed")
    for key, target in exact.items():
        lo, hi = map(F, r["regions"][key])
        check(lo <= target <= hi, f"missed {key}")
    caps = ledger.velocity_caps(r)
    check(F(caps["l2"])**2 >= distance, "speed bound")
    if g.edges:
        check(F(caps["rms_per_face"])**2*len(g.edges) >= distance, "face RMS bound")
    else:
        check(caps["rms_per_face"] is None, "empty face set")
    if caps["relative_l2"] is not None:
        check(norm(g.star) > 0 and F(caps["relative_l2"])**2*norm(g.star) >= distance,
              "relative speed bound")
    check(kinetic == fixed["storage_energy_shift"]+exact["pressure_error_sq"]/2, "split")
    c1 = {e: g.u[e] + rounding(g.p[e[0]]-g.p[j], "f") for e, j in g.edges.items()}
    c2 = {e: rounding(x, "f") for e, x in c1.items()}
    prior = c0
    for key, current in (("sub32", c1), ("add32", c2), ("save16", g.v)):
        stage = r["stages"][key]
        check(F(stage["energy"]) == norm(current)/2, "stage energy")
        check(F(stage["work"]) == (norm(current)-norm(prior))/2, "stage work")
        check(F(stage["step_norm_sq"]) == norm(plus(current, prior, -1)), "stage squared error")
        lo, hi = map(F, stage["kinetic_excess"])
        check(lo <= (norm(current)-norm(g.star))/2 <= hi, "stage kinetic excess")
        prior = current
    check(sum((F(x["work"]) for x in r["stages"].values()), F()) ==
          fixed["storage_energy_shift"], "work telescope")
    q = (folder/"trial.q48").read_bytes()
    count = 2 if r["mode"] == "dual" else 1
    vals = [F(v,1 << 48) for v in struct.unpack("<"+"q"*count*g.n, q[32:])]
    p = vals[::count]
    t = vals[1::2] if count == 2 else [F()]*g.n
    c = g.corrected(g.u, p)
    s = g.corrected(g.v, t)
    z = plus(plus(s, s), c, -1)
    h = g.lift(c)
    t = g.lift(s) if count == 2 else plus(plus(g.v, c, -1), h)
    k = plus(plus(t, t), h, -1)
    e = r["ellipse"]
    a, b, corr = map(F, e["gram"])
    check([a, b, corr] == [norm(h), norm(k), dot(h, k)], "Gram entries")
    origin_x = norm(g.v) - norm(c)
    origin_y = norm(g.v) - dot(c, z)
    check(origin_x == F(e["twice_kinetic_origin"]) and origin_y == F(e["distance_sq_origin"]),
          "offsets")
    x = 2*kinetic-origin_x
    y = distance-origin_y
    check(0 <= x <= a and (2*y-corr)**2 <= a*b and
          (a*y-corr*x)**2 <= x*(a-x)*(a*b-corr**2), "simultaneous ellipse")
    for alpha, beta in [(F(0), F(0)), (F(-3), F(2)), (F(1,3), F(-1,7)),
                        (-corr/a if a else F(), F(1))]:
        support = ledger.contrast(r, alpha, beta)
        target = 2*alpha*kinetic + beta*distance
        for key in ("gram_interval", "separate_interval", "intersection"):
            lo, hi = map(F, support[key])
            check(lo <= target <= hi, "missed joint contrast")
        check(norm({e: alpha*h[e] + beta*k[e] for e in h})*a ==
              F(support["gram_width_squared"]), "incorrect support width")
    return "positive" if kinetic > 0 else "negative" if kinetic < 0 else "zero"

def verify_order_choices(g, result):
    """Direct rational enumeration of the possible values on each face."""
    low = high = F()
    bad = [[0]*3 for _ in range(2)]
    ambiguous = 0
    for (i, axis), j in g.edges.items():
        u, pi, pj = g.u[i, axis], g.p[i], g.p[j]
        standard = rounding(u + rounding(pi-pj, "f"), "f")
        vals = {standard}
        for k, x in enumerate([rounding(rounding(u+pi, "f")-pj, "f"),
                               rounding(rounding(u-pj, "f")+pi, "f")]):
            if rounding(x, "e") == g.v[i,axis]:
                vals.add(x)
            else:
                bad[k][axis] += 1
        ambiguous += len(vals) > 1
        low += min(x*x for x in vals)/2
        high += max(x*x for x in vals)/2
    check(result["mismatches_u_plus_pi_first"] == bad[0], "left order")
    check(result["mismatches_u_minus_pj_first"] == bad[1], "right order")
    check(result["ambiguous_before_save"] == ambiguous, "order ambiguity")
    check(list(map(F, result["per_face_energy"])) == [low, high], "order support")
    check(list(map(F, result["per_face_half_work"])) ==
          [norm(g.v)/2-high, norm(g.v)/2-low], "half update support")
    lo, hi = map(F, result["per_face_kinetic_excess"])
    check(lo <= low-norm(g.star)/2 <= high-norm(g.star)/2 <= hi, "order excess")


def expect_failure(fn, label):
    try:
        fn()
    except (ValueError, OSError):
        return
    raise ValueError(f"accepted malformed or mismatched {label}")


def mutations(exe, work):
    snap = work / "mutation.wall"
    folder = work / "mutations"
    g = Grid((4, 2, 2), {3, 6}, random.Random(11))
    g.write(snap)
    ledger.create(exe, snap, folder, 2)
    claim, proof = folder / "report.json", folder / "trial.q48"
    raw = snap.read_bytes()
    original, trial = claim.read_bytes(), proof.read_bytes()
    n = g.n
    rejected = 0
    verifier = lambda: ledger.verify(exe, snap, folder)

    def reject(data, i, replacement, name):
        nonlocal rejected
        data.write_bytes(raw[:i] + replacement + raw[i+len(replacement):])
        expect_failure(lambda: ledger.native(exe, snap, proof), name)
        rejected += 1
        data.write_bytes(raw)

    reject(snap, 0, b"X", "tag")
    reject(snap, 24, b"\x02", "version")
    reject(snap, 8, bytes(4), "dimension")
    reject(snap, 32, b"\x00", "open face flag")
    reject(snap, 35, b"\x81", "solid label")
    reject(snap, 32+4*n+3*8, struct.pack("<e", 0.25), "closed source face")
    reject(snap, 32+12*n+3*8, struct.pack("<e", 0.25), "closed saved face")
    reject(snap, 32+12*n, struct.pack("<e", 1.0), "projection mismatch")
    reject(snap, 32+20*n, struct.pack("<f", math.nan), "pressure NaN")
    reject(snap, 32+20*n+4, struct.pack("<f", 5.0), "RHS change")
    reject(snap, 32+4*n, struct.pack("<e", 512.0), "envelope")
    for data, baseline in ((snap, raw), (proof, trial)):
        for bad in (baseline[:-1], baseline+b"x"):
            data.write_bytes(bad)
            expect_failure(verifier, "wrong length")
            rejected += 1
        data.write_bytes(baseline)
    for bad in (trial[:20]+b"\x02"+trial[21:], trial[:32]+struct.pack("<q", 1<<60)+trial[40:]):
        proof.write_bytes(bad)
        expect_failure(lambda: ledger.native(exe, snap, proof), "invalid witness")
        rejected += 1
    proof.write_bytes(trial)
    # A uniform gauge shift is mathematically valid but no longer the
    # particular file identified by the published claim.
    vals = struct.unpack("<"+"q"*(2*n), trial[32:])
    proof.write_bytes(trial[:32] + struct.pack("<"+"q"*(2*n), *(v+1 for v in vals)))
    ledger.native(exe, snap, proof)
    expect_failure(verifier, "changed gauge under the old manifest")
    rejected += 1
    proof.write_bytes(trial)
    claim.write_bytes(original.replace(b'"dual"', b'"single"'))
    expect_failure(verifier, "changed report")
    rejected += 1
    claim.write_bytes(original)
    verifier()

    # All witness potentials fit their local envelope, but their sum of
    # squared differences overflows signed 128-bit arithmetic.
    box = Grid((16, 16, 16), set(), random.Random(19))
    box.write(snap)
    trial = [((1<<57)-1)*(-1)**i for i in range(box.n)]
    proof.write_bytes(struct.pack("<8s6I", b"KASPROJ1", *box.dims, 1, 48, 1) +
                      struct.pack("<"+"q"*box.n, *trial))
    try:
        ledger.native(exe, snap, proof)
    except ValueError as err:
        check("exceeded its exact envelope" in str(err), "wrong overflow reason")
        rejected += 1
    else:
        raise ValueError("silently accepted overflowing quadratic sum")
    return rejected


def cases(rng, count, all_cubes=False):
    yield Grid((1, 1, 1), [], rng)
    yield Grid((1, 2, 3), range(6), rng)
    yield Grid((6, 3, 2), [i for i in range(36) if i%6 == 2], rng)
    yield Grid((3, 3, 2), [4, 13], rng)
    yield Grid((3, 3, 3), [i for i in range(27) if i%2 == 1], rng)
    for p0, p1, u in ((F(1,2**149), F(-1,2**149), F(1,2**24)),
                      (F(1,2**126), F(1,2**149), F(3,2**24)),
                      (F(1,2048), F(0), F(1)),
                      (F(3,2048), F(0), F(1)),
                      (F(1,2**25), F(0), F(-1,2**24)),
                      (F(0), F(0), F(0))):
        g = Grid((2, 1, 1), [], rng)
        g.p = [p0,p1]
        g.u = {(0,0):u}
        yield g
    for _ in range(count):
        dims = tuple(rng.randint(1, max_axis) for max_axis in (5, 4, 3))
        probability = rng.random()*.8
        g = Grid(dims, [i for i in range(math.prod(dims)) if rng.random() < probability], rng)
        # Vary the pressure trial. Include instances near a true projection,
        # with a small storage-induced kinetic excess of either sign.
        if rng.randrange(2):
            for _ in range(160):
                b = g.signed_sum(g.corrected(g.u, g.p))
                g.p = [rounding(p + F(2,3)*r/max(1,len(nb)), "f")
                       for p,r,nb in zip(g.p,b,g.neighbors)]
        yield g
    # Four instances of WallLedgerCycle. Coordinate iteration uses
    # +x,+y,−x,−y around the square, so two oriented entries are negated.
    for row in (1, 3):
        for bump in (0, 1):
            w, e = F(row, 4096), F(bump, 16384)
            g = Grid((2, 2, 1), [], rng)
            g.u = {(0,0): 1+4*w, (1,1): F(1), (2,0): F(-1), (0,1): F(-1)}
            g.p = [e, 3*w, w, 2*w]
            g.cycle = (row, bump)
            yield g
    # One cell whose outgoing sum is exactly halfway between adjacent
    # binary32 values, while both binary16 faces and all boundary data fit.
    g = Grid((2, 2, 1), [], rng)
    g.p = [F()]*g.n
    g.u = {(0,0): F(1), (0,1): F(1,1<<24), (2,0): F(), (1,1): F()}
    g.rounded_rhs = True
    yield g
    if all_cubes:
        # All three-dimensional wall topologies on the smallest 3D cube.
        # Keep this stream independent of the number of random test runs.
        masks_rng = random.Random(1441)
        for mask in range(256):
            g = Grid((2, 2, 2), [i for i in range(8) if mask >> i & 1], masks_rng)
            g.cube_mask = mask
            yield g


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--exe", type=Path, default=ledger.EXE)
    p.add_argument("--count", type=int, default=42)
    p.add_argument("--all-cubes", action="store_true", help="also enumerate all 256 masks of 2³")
    p.add_argument("--independent", action="store_true", help="also verify every proof in pure Python")
    p.add_argument("--emit", type=Path, help="optional new directory for independent input examples")
    args = p.parse_args()
    if args.independent:
        import cascade_wall_ledger_replay as reference
    exe = ledger.ensure_native(args.exe)
    if args.emit:
        args.emit.mkdir(parents=True, exist_ok=False)
    rows = Counter()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        for i, g in enumerate(cases(random.Random(1847), args.count, args.all_cubes)):
            snapshot = work / "tiny.wall"
            g.write(snapshot)
            if args.emit and i in (2,3,5):
                (args.emit/f"case-{i}.wall").write_bytes(snapshot.read_bytes())
            g.reference()
            if hasattr(g, "cube_mask"):
                rows["cube_masks"] += 1
            if hasattr(g, "rounded_rhs") and args.emit:
                (args.emit/"rounded-rhs.wall").write_bytes(snapshot.read_bytes())
            if hasattr(g, "cycle"):
                row, bump = g.cycle
                if args.emit:
                    (args.emit/f"cycle-{row}-{bump}.wall").write_bytes(snapshot.read_bytes())
                w, e = F(row,4096), F(bump,16384)
                y = F(1) if row == 1 else F(1025,1024)
                check(not any(g.signed_sum(g.v)), "cycle leaks")
                check(norm(g.star) == 4*(1+w)**2 and norm(g.v) == 4*y**2, "cycle energy")
                check(norm(plus(g.corrected(g.u, g.p), g.star, -1)) == 2*e**2, "cycle pressure")
                check(norm(plus(g.v, g.star, -1)) == 4*(y-(1+w))**2, "cycle error")
                rows["cycles"] += 1
            rows["grids"] += 1
            for steps, mode in [(0, "single"), (2, "single"), (2, "dual"), (16, "dual")]:
                folder = work / f"{i}-{mode}-{steps}"
                r, _, _ = ledger.create(exe, snapshot, folder, steps, mode)
                checked, _ = ledger.verify(exe, snapshot, folder)
                check(checked == r, "replay")
                signs = verify_bounds(g, folder, r)
                if hasattr(g, "cycle"):
                    expected = "positive" if g.cycle[0] == 3 else "negative"
                    check(signs == r["sign"] == expected, "uncertified cycle sign")
                rows["trials"] += 1
                rows["intervals"] += 5
                rows["stage_checks"] += 3
                rows["contrasts"] += 4
                observed = None
                if steps == 16:
                    observed, _ = ledger.verify_orders(exe, snapshot, folder)
                    verify_order_choices(g, observed)
                    rows["order_checks"] += 1
                    rows[signs] += 1
                if args.independent:
                    nf = reference.replay(snapshot, folder, observed)
                    check(nf == len(g.edges), "independent replay")
                    rows["independent"] += 1
                check(r["sign"] in (signs, "unresolved"), "incorrect certified sign")
        rows["rejected"] = mutations(exe, work)
    print(dict(rows))


if __name__ == "__main__":
    main()
