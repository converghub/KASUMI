"""High order Taylor inclusion for the eight-cell gas, two continuous layers
and their four nontrivial accumulated losses. Run with python-flint 0.8.0.
"""

import argparse
import json
import sys
from fractions import Fraction
from hashlib import sha256
from pathlib import Path

from flint import arb as R
from flint import ctx

from .driven import encode
from .feedback import HEATS
from .feedback_certificate import _reading, certify

TICKS = 10**20
FIELDS = ("Q", "H", "K", "p", "P")
SCALARS = (
    "radius",
    "internal",
    "shell",
    "mechanical",
    "energy",
    "compression",
    "outerWork",
    "sleeveWork",
    "work",
    *HEATS,
)


N = 8
ZERO = R(0)
ONE = R(1)


def conv(u, v, k, start=0):
    return sum((u[j] * v[k - j] for j in range(start, k + 1)), ZERO)


def square(u, k):
    n = (k + 1) // 2
    twice = 2 * sum((u[j] * u[k - j] for j in range(n)), ZERO)
    return twice if k % 2 else twice + u[n] * u[n]


def divided(y, v, out, k):
    out.append((y - conv(v, out, k, 1)) / v[0])


def log_step(y, dy, k):
    if k == 0:
        dy.append(y[0].log())
    else:
        dy.append(
            (k * y[k] - sum((j * dy[j] * y[k - j] for j in range(1, k)), ZERO))
            / (k * y[0])
        )


def shell(q, H, P, pe, order):
    y = [[], [], []]
    inv = [[], [], []]
    logs = [[], [], []]
    diff1, diff2, log1, log2, mass, hh, air, body, acc = (
        [],
        [],
        [],
        [],
        [],
        [],
        [],
        [],
        [],
    )
    a = R(1) / 4
    b = R(3) / 4
    base = (R(7) / 5).log()
    for k in range(order):
        for j, shift in enumerate((0, a, b)):
            y[j].append(q[k] + shift if k == 0 else q[k])
            divided(ONE if k == 0 else ZERO, y[j], inv[j], k)
            log_step(y[j], logs[j], k)
        log1.append(logs[1][k] - logs[0][k])
        log2.append(logs[2][k] - logs[1][k])
        diff1.append(inv[0][k] - inv[1][k])
        diff2.append(inv[1][k] - inv[2][k])
        mass.append((log1[k] + 3 * log2[k]) / 2)
        if not k and not mass[0] > 0:
            raise ArithmeticError("壁の有効質量を正と保証できません")
        hh.append(square(H, k))
        air.append((hh[k] - H[k] / 8) / 2)
        body.append((3 * hh[k] - H[k] / 4) / 2)
        drag_force = conv(H, log1, k) / 8
        drag_power = conv(hh, log1, k) / 8
        spring = (base if k == 0 else ZERO) - log2[k] + conv(q, diff2, k) - diff2[k]
        J = drag_force - conv(air, diff1, k) - conv(body, diff2, k) + spring
        divided(P[k] - pe[k] - J, mass, acc, k)
        yield acc[k], drag_power, conv(hh, diff1, k) / 16, conv(hh, diff2, k) / 8


def jets(state, amplitude, origin, dt, active, order):
    """Coefficients of x(origin + dt*theta), recursively using x' = dt*f."""
    admissible(state)
    kap = R(3) / 200
    z = [[x] for x in state]
    q, H, K = z[:N], z[N : 2 * N], z[2 * N : 3 * N]
    V, D, U, P, acc, gas = ([[] for _ in range(N)] for j in range(6))
    ext = [ONE] + [ZERO] * (order - 1)
    if active:
        # sin^2(pi*t)=(1-cos(2*pi*t))/2
        sine, cosine = (origin * 2).sin_cos_pi()
        for k in range(order):
            ext[k] = ext[k] + amplitude * ((ONE if k == 0 else ZERO) - cosine) / 2
            r = 2 * R.pi() * dt / (k + 1)
            sine, cosine = r * cosine, -r * sine
    wall = shell(q[-1], H[-1], P[-1], ext, order)
    for k in range(order):
        scale = dt / (k + 1)
        g = ZERO
        for i in range(N):
            V[i].append((q[i][k] - (q[i - 1][k] if i else ZERO)) / 2)
            D[i].append(H[i][k] - (H[i - 1][k] if i else ZERO))
            divided(K[i][k], V[i], U[i], k)
            divided(U[i][k] - kap * D[i][k], V[i], P[i], k)
            r = kap * square(D[i], k)
            K[i].append(scale * r)
            q[i].append(2 * scale * H[i][k])
            divided(r, V[i], gas[i], k)
            g = g + gas[i][k]
        for i in range(N - 1):
            divided(square(H[i], k), q[i], acc[i], k)
            force = conv(q[i], P[i], k) - conv(q[i], P[i + 1], k)
            H[i].append(scale * (acc[i][k] + 16 * force))
        A, drag, liquid, solid = next(wall)
        H[-1].append(scale * A)
        for f, r in zip(z[3 * N :], (g, drag, liquid, solid), strict=True):
            f.append(scale * r)
    return z


def seed():
    return [R(i + 1) / N for i in range(N)] + [ZERO] * N + [R(1) / 256] * N + [ZERO] * 4


def admissible(state):
    if (
        len(state) != 3 * N + 4
        or not all(x.is_finite() for x in state)
        or not all(
            x > y for x, y in zip(state[:N], [ZERO] + state[: N - 1], strict=True)
        )
        or not all(k > 0 for k in state[2 * N : 3 * N])
    ):
        raise ArithmeticError("有限性、正体積または内部エネルギーを保証できません")


def step(z, i, A, steps, order):
    """Strict Picard tube, then an endpoint formula with interval remainder.

    Every slab lies on one analytic branch, including the slabs meeting
    t=1. Never take a higher derivative across that junction.
    """
    t, dt = R(2 * i) / steps, R(2) / steps
    active = 2 * i < steps
    unit = ZERO.union(ONE)
    window = t + dt * unit
    current = z
    for j in range(16):
        first = jets(current, A, window, dt, active, 1)
        image = [a + unit * f[1] for a, f in zip(z, first, strict=True)]
        if not all(y.is_finite() for y in image):
            raise ArithmeticError("導関数の包囲が非有限です")
        if j and all(
            b.contains_interior(y) for b, y in zip(current, image, strict=True)
        ):
            break
        current = [y + R(0, y.rad() / 4 + R(1) / 10**16) for y in image]
    else:
        raise ArithmeticError("事前包囲の内部包含に失敗しました")
    init = jets(z, A, t, dt, active, order - 1)
    tail = jets(current, A, window, dt, active, order)
    out = [sum(f, ZERO) + g[-1] for f, g in zip(init, tail, strict=True)]
    admissible(out)
    return out, init, tail


def derived(jets_at_point, count=3):
    """Normalized pressure and square-root coefficients for dense output."""
    Q, H, K = jets_at_point[:N], jets_at_point[N : 2 * N], jets_at_point[2 * N : 3 * N]
    p, P = [], []
    for i in range(N):
        v = [(Q[i][k] - (Q[i - 1][k] if i else ZERO)) / 2 for k in range(count)]
        d = [H[i][k] - (H[i - 1][k] if i else ZERO) for k in range(count)]
        u, therm, eff = [], [], []
        for k in range(count):
            divided(K[i][k], v, u, k)
            divided(u[k], v, therm, k)
            divided(u[k] - R(3) * d[k] / 200, v, eff, k)
        p.append(therm)
        P.append(eff)
    q = Q[-1]
    r = q[0].sqrt()
    radius = [r]
    for k in range(1, count):
        residual = sum((radius[j] * radius[k - j] for j in range(1, k)), ZERO)
        radius.append((q[k] - residual) / (2 * r))
    return {"p": p, "P": P, "radius": [radius]}


def polynomial(f, tail):
    """Integer coefficients on [0,1] and a uniform absolute error in ticks."""
    coeffs = []
    err = abs(tail)
    for c in f:
        k = int((c.mid() * TICKS + ONE / 2).mid().floor().unique_fmpz())
        coeffs.append(k)
        err += abs(c - R(k) / TICKS)
    while len(coeffs) > 1 and coeffs[-1] == 0:
        coeffs.pop()
    return coeffs, ticks(err)[1]


def polynomials(init, tail, i, steps):
    """One table for 8 x 5 fields, radius and five heats on a single slab."""
    order = min(19, len(init[0]))
    initial = derived(init, order)
    tube = derived(tail, order + 1)
    bound = {}
    block = {}
    for j, name in enumerate(FIELDS):
        if j < 3:
            first = init[N * j : N * (j + 1)]
            last = tail[N * j : N * (j + 1)]
        else:
            first, last = initial[name], tube[name]
        pairs = [
            polynomial(x[:order], y[order]) for x, y in zip(first, last, strict=True)
        ]
        block[name] = [p for p, _ in pairs]
        bound[name] = max(err for _, err in pairs)
    for j, name in enumerate(HEATS[:-1], 3 * N):
        block[name], bound[name] = polynomial(init[j][:order], tail[j][order])
    block["radius"], bound["radius"] = polynomial(
        initial["radius"][0], tube["radius"][0][order]
    )
    block["slip"], bound["slip"] = polynomial(
        [R(3) * i / (8 * steps), R(3) / (8 * steps)], ZERO
    )
    bound["heatL1"] = sum(bound[k] for k in HEATS)
    return block, bound


def diagnostics(z):
    """Endpoint excess over reversible compression, its bias and rate."""
    Q, H, K = z[:N], z[N : 2 * N], z[2 * N : 3 * N]
    excess = rate = ZERO
    for i in range(N):
        V = (Q[i] - (Q[i - 1] if i else ZERO)) / 2
        D = H[i] - (H[i - 1] if i else ZERO)
        change = (K[i] - ONE / 256) / V
        excess += change
        rate -= change * D / V
    return {"excess": excess, "bias": excess - z[3 * N], "biasRate": rate}


def at(init, tail, theta):
    def evaluate(f, g):
        y = g[-1]
        for c in reversed(f):
            y = c + theta * y
        return y

    z = [evaluate(f, g) for f, g in zip(init, tail, strict=True)]
    admissible(z)
    return z


def crossing(init, tail, z, step_index, steps):
    """Exclude or isolate every bias zero on one post-pulse slab."""

    def sign(value):
        if value > 0:
            return 1
        if value < 0:
            return -1
        raise ArithmeticError("零点の端点符号を確定できません")

    box = diagnostics(at(init, tail, ZERO.union(ONE)))
    if not box["bias"].contains(0):
        return None
    # Strict monotonicity makes an endpoint test decisive.
    direction = sign(box["biasRate"])
    left = sign(diagnostics([f[0] for f in init])["bias"])
    right = sign(diagnostics(z)["bias"])
    if left == right:
        return None
    if right != direction:
        raise ArithmeticError("誤差の変化率と端点が矛盾します")
    lo, hi = ZERO, ONE
    for _ in range(38):
        mid = (lo + hi) / 2
        if sign(diagnostics(at(init, tail, mid))["bias"]) == right:
            hi = mid
        else:
            lo = mid
    return {
        "time": [
            ticks(2 * (step_index + lo) / steps)[0],
            ticks(2 * (step_index + hi) / steps)[1],
        ],
        "direction": direction,
        "rate": ticks(box["biasRate"]),
        "slab": step_index,
    }


def pressure_witness(z, a, b, index, stride):
    """A lower bound at a substep node, for the same linear interpolant."""
    best = (-1, 0)
    for j, x in enumerate(z[:N]):
        v = (x - (z[j - 1] if j else ZERO)) / 2
        approx = a[j] + (b[j] - a[j]) * index / stride
        residual = z[2 * N + j] / v**2 - ball(approx)
        best = max(best, (max(0, ticks(abs(residual))[0]), j + 1))
    return best


def snapshot(z, t):
    Q, H, K = z[:N], z[N : 2 * N], z[2 * N : 3 * N]
    V = [(Q[i] - (Q[i - 1] if i else ZERO)) / 2 for i in range(N)]
    D = [H[i] - (H[i - 1] if i else ZERO) for i in range(N)]
    p = [K[i] / V[i] ** 2 for i in range(N)]
    P = [p[i] - R(3) * D[i] / (200 * V[i]) for i in range(N)]
    internal = sum(K[i] / V[i] for i in range(N))
    kinetic = sum(H[i] ** 2 / (32 * Q[i]) for i in range(N - 1))
    q = Q[-1]
    left = ((q + R(1) / 4) / q).log()
    right = ((q + R(3) / 4) / (q + R(1) / 4)).log()
    shell = (left + 3 * right) * H[-1] ** 2 / 4 + (q - 1) * (
        (R(7) / 5).log() - right
    ) / 2
    axial = 3 * (t / 2) ** 2 / 8
    mech = kinetic + shell + axial
    energy = internal + mech
    bulk, drag, liquid, solid = z[3 * N :]
    slip = 3 * t / 16
    # Integrate compression and boundary work by the two exact ledgers.
    work = energy - ONE / 2 + drag + liquid + solid + slip
    sleeve = axial + slip
    return {
        "Q": Q,
        "H": H,
        "K": K,
        "p": p,
        "P": P,
        "radius": q.sqrt(),
        "internal": internal,
        "shell": shell,
        "mechanical": mech,
        "energy": energy,
        **diagnostics(z),
        "compression": internal - ONE / 2 - bulk,
        "outerWork": work - sleeve,
        "sleeveWork": sleeve,
        "work": work,
        "bulk": bulk,
        "drag": drag,
        "liquid": liquid,
        "solid": solid,
        "slip": slip,
    }


def dyadic(point):
    if not point.is_finite() or not point.is_exact():
        raise ArithmeticError("有限の二進端点が必要です")
    mantissa, exp = point.man_exp()
    return int(mantissa) * Fraction(2) ** int(exp)


def ticks(ball):
    return [
        int(dyadic(ball.lower()) * TICKS // 1),
        int(-(-dyadic(ball.upper()) * TICKS // 1)),
    ]


def deviation(pair, reading):
    lo, hi = pair
    if type(lo) is not int or type(hi) is not int or lo > hi:
        raise ValueError("不正な包囲端点です")
    y = reading * TICKS
    return int(-(-max(y - lo, hi - y) // 1))


def readings(row, radius):
    result = {}
    for k in FIELDS:
        if len(row[k]) != N:
            raise ValueError("気体セル数が異なります")
        result[k] = list(map(_reading, row[k]))
    for k in SCALARS:
        result[k] = _reading(
            radius if k == "radius" else (row["heat"][k] if k in HEATS else row[k])
        )
    return result


def compare(box, obs):
    err = {
        k: max(deviation(x, y) for x, y in zip(box[k], obs[k], strict=True))
        for k in FIELDS
    }
    err.update({k: deviation(box[k], obs[k]) for k in SCALARS})
    err["heatL1"] = sum(err[k] for k in HEATS)
    return err


def save(z, t, obs):
    admissible(z)
    box = {
        k: ([ticks(v) for v in x] if k in FIELDS else ticks(x))
        for k, x in snapshot(z, t).items()
    }
    return {"interval": box, "error": compare(box, obs)}


def ball(q):
    return R(q.numerator) / q.denominator


def linear_error(f, rem, a, b, index, stride):
    """Subtract the saved linear interpolant before interval Horner evaluation."""
    slope = ball((b - a) / stride)
    y = rem
    unit = ZERO.union(ONE)
    for c in reversed(f[2:]):
        y = c + unit * y
    y = (f[0] - ball(a) - index * slope) + unit * ((f[1] - slope) + unit * y)
    return max(map(abs, ticks(y)))


def dense(init, tail, a, b, index, stride):
    result = {}

    def error(f, r, lo, hi):
        return linear_error(f, r, lo, hi, index, stride)

    for j, k in enumerate(FIELDS[:3]):
        result[k] = max(
            error(init[i], tail[i][-1], a[k][i % N], b[k][i % N])
            for i in range(N * j, N * (j + 1))
        )
    for j, k in enumerate(HEATS[:-1], 3 * N):
        result[k] = error(init[j], tail[j][-1], a[k], b[k])
    start, tube = derived(init), derived(tail)
    for k in ("p", "P"):
        result[k] = max(
            error(start[k][j][:2], tube[k][j][2], a[k][j], b[k][j]) for j in range(N)
        )
    result["radius"] = error(
        start["radius"][0][:2], tube["radius"][0][2], a["radius"], b["radius"]
    )
    # Slip is exactly affine. The absolute error peaks at a saved endpoint.
    return result


def aggregate(rows):
    return {k: max(row[k] for row in rows) for k in rows[0]}


def enclose(case, coarse, steps, order, curves):
    polys = []
    errors = []
    amplitude = ball(Fraction(coarse["amplitude"]))
    obs = [
        readings(row, b["radius"])
        for row, b in zip(case["rows"], coarse["rows"], strict=True)
    ]
    z = seed()
    stride = steps // 32
    samples = [save(z, ZERO, obs[0])]
    slabs = []
    zeros = []
    peak = (-1, 0, 0)
    for i in range(steps):
        j, index = divmod(i, stride)
        z, init, tail = step(z, i, amplitude, steps, order)
        error = dense(init, tail, obs[j], obs[j + 1], index, stride)
        error["slip"] = max(
            deviation(ticks(R(3) * k / 256), obs[k]["slip"]) for k in (j, j + 1)
        )
        error["heatL1"] = sum(error[k] for k in HEATS)
        slabs.append(error)
        block, bound = polynomials(init, tail, i, steps)
        polys.append(block)
        errors.append(bound)
        value, cell = pressure_witness(
            z, obs[j]["p"], obs[j + 1]["p"], index + 1, stride
        )
        peak = max(peak, (value, cell, i + 1))
        if 2 * i >= steps:
            event = crossing(init, tail, z, i, steps)
            if event is not None:
                zeros.append(event)
        if index + 1 == stride:
            samples.append(save(z, R(j + 1) / 16, obs[j + 1]))
    windows = [aggregate(slabs[j : j + stride]) for j in range(0, steps, stride)]
    if curves is not None:
        curves.append(polys)
    worst = aggregate(errors)
    return {
        "polynomialDigest": curve_digest(coarse["amplitude"], worst, polys),
        "polynomialMax": worst,
        "amplitude": coarse["amplitude"],
        "rows": samples,
        "windows": windows,
        "postPulseZeros": zeros,
        "pressureWitness": {
            "lower": peak[0],
            "cell": peak[1],
            "time": str(Fraction(2 * peak[2], steps)),
        },
        "sampleMax": aggregate([s["error"] for s in samples]),
        "linearMax": aggregate(windows),
    }


def digest(record):
    return sha256(encode(record).encode()).hexdigest()


def curve_digest(amplitude, bounds, blocks):
    return digest(
        {"amplitude": amplitude, "bounds": bounds, "ticks": TICKS, "blocks": blocks}
    )


def verify(record, steps=512, order=42, *, curves=None):
    if (
        type(steps) is not int
        or steps < 32
        or steps % 32
        or type(order) is not int
        or order < 3
    ):
        raise ValueError("32 の正の倍数の刻みと3次以上の次数が必要です")
    bounds = certify(record)
    with ctx.workprec(512):
        return {
            "record": digest(record),
            "bits": ctx.prec,
            "steps": steps,
            "order": order,
            "ticks": TICKS,
            "cases": [
                enclose(c, b, steps, order, curves)
                for c, b in zip(record["cases"], bounds, strict=True)
            ],
        }


def query(case, blocks, time):
    """Enclose a point of the same ODE, using only rational arithmetic."""
    if type(time) not in (Fraction, int) or not 0 <= time <= 2:
        raise ValueError("時刻は0以上2以下の有理数で指定してください")
    if (
        curve_digest(case["amplitude"], case["polynomialMax"], blocks)
        != case["polynomialDigest"]
    ):
        raise ValueError("係数と区間記録が一致しません")
    position = Fraction(time) * len(blocks) / 2
    j = min(int(position), len(blocks) - 1)
    theta = position - j

    def evaluate(coeffs, key):
        x = Fraction(0)
        for k in reversed(coeffs):
            x = x * theta + k
        r = case["polynomialMax"][key]
        return [int(x // 1) - r, int(-(-x // 1)) + r]

    return {
        k: ([evaluate(p, k) for p in v] if k in FIELDS else evaluate(v, k))
        for k, v in blocks[j].items()
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, help="係数・区間記録を出力するディレクトリ")
    parser.add_argument("--at", type=Fraction, help="出力済みの係数で照合する時刻")
    args = parser.parse_args()
    if args.at is not None:
        if args.out is None:
            parser.error("--at には --out が必要です")
        report = json.loads((args.out / "feedback_verified.json").read_bytes())
        curves = json.loads((args.out / "feedback_polynomials.json").read_bytes())
        if (
            report["ticks"] != TICKS
            or [c["amplitude"] for c in report["cases"]] != ["3/5", "-3/10"]
            or any(len(curve) != report["steps"] for curve in curves)
        ):
            raise ValueError("保存単位が異なります")
        values = [
            {"amplitude": c["amplitude"], "interval": query(c, curve, args.at)}
            for c, curve in zip(report["cases"], curves, strict=True)
        ]
        sys.stdout.write(
            encode({"time": str(args.at), "ticks": TICKS, "cases": values})
        )
    else:
        curves = []
        report = verify(json.load(sys.stdin), curves=curves)
        if args.out is None:
            sys.stdout.write(encode(report))
        else:
            write_result(args.out, report, curves)


def write_result(folder, report, curves):
    folder.mkdir(parents=True, exist_ok=True)
    (folder / "feedback_polynomials.json").write_text(encode(curves), encoding="utf-8")
    (folder / "feedback_verified.json").write_text(encode(report), encoding="utf-8")


if __name__ == "__main__":
    main()
