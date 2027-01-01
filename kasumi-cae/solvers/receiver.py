"""Nonlinear reference-grid FSI with a shock inlet driven by receiver velocity.

Run from kasumi-cae with python -m solvers.receiver OUTPUT. The integer
checker uses the accepted step, independently of the Newton-CG iteration.
"""

import argparse
import json
from fractions import Fraction as Q
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np
from scipy.sparse.linalg import LinearOperator, cg

from . import coupled_grid as grid
from .coupled_bounds import outward
from .coupled_fields import curl
from .reaction_cert import enclose, supply_cap
from .reaction_grid import CHANNELS, SCALE, assemble
from .rectilinear import write_vtk


def maximum(a):
    return float(np.max(np.abs(a), initial=0.0))


def quantize(w):
    if not np.isfinite(w).all() or maximum(w) >= 2**12:
        raise ArithmeticError("midpoint outside fixed-point range")
    return np.rint(w * SCALE).astype(np.int64)


def inlet(r):
    r = np.maximum(0.0, r)
    root = np.sqrt(9 * r * r + 16)
    m = (3 * r + root) / 4
    load = m * r
    tangent = np.where(r > 0, m + r * (3 + 9 * r / root) / 4, 0.0)
    return load, tangent, load * r * (m * m - 1) / (2 * (m * m + 2)), m


class Stepper:
    def __init__(self, a, iterations):
        self.a = a
        self.iters = iterations
        self.B = a.B.astype(float)
        self.BT = self.B.T
        self.B2T = self.B.power(2).T
        self.h = 1 / a.grid.tick
        self.k = a.k16 / 16
        self.q = (2 / 3) * self.k * (a.grid.n**2) * a.cubic
        self.pad = slice(-a.ports.size, None)
        self.U = a.wind[self.pad] / SCALE
        self.n = a.grid.n
        self.mass2 = a.mass2.astype(float)
        self.volume = 1 / self.n**3

    def evaluate(self, s, v, d, w):
        z = self.B @ w
        t = s + self.h * z
        f = (s + t) * (0.5 * self.k + 0.25 * self.q * (s * s + t * t)) + d * z
        tangent = d + self.h * (
            0.5 * self.k + 0.25 * self.q * (s * s + 2 * s * t + 3 * t * t)
        )
        push, slope, shock, mach = inlet(self.U - z[self.pad])
        f[self.pad] -= self.n * push
        tangent[self.pad] += self.n * slope
        res = self.mass2 * (w - v) + self.h * (self.BT @ f)
        return res, tangent, z, push, shock, mach

    def direction(self, res, tangent, atol):
        count = 0

        def times(b):
            return self.mass2 * b + self.h * (self.BT @ (tangent * (self.B @ b)))

        diag = self.mass2 + self.h * (self.B2T @ tangent)
        shape = (res.size, res.size)
        A = LinearOperator(shape, matvec=times, dtype=float)
        M = LinearOperator(shape, matvec=lambda b: b / diag, dtype=float)

        def record(_):
            nonlocal count
            count += 1

        direction, code = cg(
            A, -res, rtol=1e-9, atol=atol, maxiter=self.iters, M=M, callback=record
        )
        if code:
            raise ArithmeticError(f"CG failed (info={code})")
        return direction, count

    def solve(self, s, v, d):
        w = v.copy()
        count = 0
        for step in range(17):
            res, tangent, *_ = self.evaluate(s, v, d, w)
            if maximum(res) <= 2e-13:
                return quantize(w), step, count

            direction, used = self.direction(res, tangent, 1e-16)
            count += used
            old = np.sum(res * res)
            for back in range(24):
                alpha = 0.5**back
                trial = w + alpha * direction
                rr = self.evaluate(s, v, d, trial)[0]
                if np.sum(rr * rr) < (1 - 0.0001 * alpha) * old:
                    w = trial
                    break
            else:
                raise ArithmeticError("Newton line search failed")
        raise ArithmeticError("Newton iteration limit")

    def energy(self, s, v):
        return self.volume * (
            np.sum(self.mass2 * v * v) / 4
            + np.sum(s * s * (self.k / 2 + self.q * s * s / 4))
        )

    def sources(self, d, z, push, shock, mach):
        a, g = self.a, self.a.grid
        visc = self.h * d * z * z
        heat = np.zeros((5, g.cells))
        heat[0, a.ports] = self.h * self.n * shock
        for i in range(4):
            heat[i + 1] = (a.share @ (visc * (a.kind == i))) / 4
        r = np.maximum(0.0, self.U - z[self.pad])
        factor = self.h * self.n * self.volume
        power = factor * np.sum(push * z[self.pad] + r * (1 + push) / 2)
        comp = factor * np.sum(mach * (3 * mach * mach / (mach * mach + 2) - 1) / 2)
        return heat, float(power), float(comp)


def mechanical(a, x, v):
    # Each possible six-term row sum is exact under the storage guards.
    L = SCALE * a.grid.tick
    kinetic = sum(int(m) * int(u) ** 2 for m, u in zip(a.mass2, v, strict=True))
    strain = a.B @ x
    linear = sum(int(k) * int(s) ** 2 for k, s in zip(a.k16, strain, strict=True))
    fourth = sum(
        int(k) * int(s) ** 4
        for k, s in zip(a.k16[a.cubic], strain[a.cubic], strict=True)
    )
    return (
        Q(kinetic, 4 * SCALE**2)
        + Q(linear, 32 * L**2)
        + Q(fourth * a.grid.n**2, 96 * L**4)
    ) * a.grid.volume


class Monitor:
    """Bounds are conditional on each recorded step start and damping array."""

    def __init__(self, a):
        self.a = a
        self.worst = self.total_lo = self.total_hi = Q(0)
        self.prod_lo = self.prod_hi = Q(0)
        self.lower = [Q(0)] * 5
        self.upper = [Q(0)] * 5

    def check(self, d, x, v, w):
        a, g = self.a, self.a.grid
        bounds = enclose(
            a.B,
            a.mass2,
            a.k16,
            a.cubic,
            d,
            a.dscale,
            a.area,
            a.wind,
            g.n,
            g.tick,
            SCALE,
            x,
            v,
            w,
            kind=a.kind,
        )
        radius = bounds["radius"]
        self.worst = max(radius, self.worst)
        self.total_lo += bounds["work_lo"] * g.volume
        self.total_hi += bounds["work_hi"] * g.volume
        self.prod_lo += bounds["production_lo"] * g.volume / g.tick
        self.prod_hi += bounds["production_hi"] * g.volume / g.tick
        for i in range(5):
            self.lower[i] += bounds["heat_lo"][i] * g.volume / g.tick
            self.upper[i] += bounds["heat_hi"][i] * g.volume / g.tick
        return outward(radius)

    def energy_budget(self, steps, x, v, thermal):
        a, g = self.a, self.a.grid
        initial = mechanical(a, np.zeros_like(x), a.initial)
        final_heat = sum(Q(float(q)) for q in thermal) * g.volume
        supplied = supply_cap(a.area, a.wind, SCALE) * steps * g.volume / g.tick
        final = mechanical(a, x, v) + final_heat
        missing = (final_heat - self.prod_hi, final_heat - self.prod_lo)
        upper = initial + supplied + self.total_hi + missing[1]
        if final > upper:
            raise ArithmeticError("recorded energy exceeds the computed bound")
        return {
            "initial_upper": outward(initial),
            "supply_upper": outward(supplied),
            "heat_update_defect": [outward(missing[0], False), outward(missing[1])],
            "recorded_energy": [outward(final, False), outward(final)],
            "energy_upper": outward(upper),
        }

    def result(self):
        return {
            "scope": "sum of one-step solves restarted at each recorded state and damping",
            "midpoint_l2_max_upper": outward(self.worst),
            "work": [outward(self.total_lo, False), outward(self.total_hi)],
            "heat": {
                k: [outward(self.lower[i], False), outward(self.upper[i])]
                for i, k in enumerate(CHANNELS)
            },
        }


def solve(
    p,
    *,
    periods=3,
    gain=8,
    certify=True,
    witness=None,
    base_damping=None,
    recorder=None,
):
    """Advance periods/2 time units. Keep the three-dimensional final state."""
    if type(periods) is not int or not 1 <= periods <= 32:
        raise ValueError("invalid number of half time units")
    a = assemble(p, gain=gain)
    g = a.grid
    if base_damping is not None:
        # For the half-step control the row denominators double. Reusing
        # the coarse rational coefficients isolates the time step change.
        a.damping0 = base_damping * 2
    method = Stepper(a, p["iterations"])
    mon = Monitor(a) if certify else None
    v = a.initial.copy()
    x = np.zeros_like(v)
    heat = np.zeros((5, g.cells))
    shape = g.material.shape
    mask = g.material.ravel()
    initial = method.energy(method.B @ x, v / SCALE)
    input_total, compression, error = 0.0, 0.0, 0.0
    steps = p["steps"] * periods
    history = []
    for index in range(1, steps + 1):
        dnum = a.damping(heat.sum(axis=0))
        d = dnum / a.dscale
        s, v0 = (method.B @ x) / (g.tick * SCALE), v / SCALE
        mid, count, krylov = method.solve(s, v0, d)
        if witness is not None and index == (steps * 2) // 3 + 1:
            b = assemble(p | {"modulus": 0}, gain=gain)
            w0, _, _ = Stepper(b, p["iterations"]).solve(s, v0, d)
            witness.update(
                x=x.copy(), v=v.copy(), thermal=heat.sum(axis=0), w=mid.copy(), w0=w0
            )
        bound = mon.check(dnum, x, v, mid) if mon else None
        w = mid / SCALE
        res, _, z, push, shock, mach = method.evaluate(s, v0, d, w)
        delta, power, rev = method.sources(d, z, push, shock, mach)
        heat += delta
        input_total += power
        compression += rev
        error += float(np.sum(w * res)) * method.volume
        x = x + mid
        v = 2 * mid - v
        if maximum(x) >= 2**52 or maximum(v) >= 2**52:
            raise ArithmeticError("position or velocity outside exact storage range")
        u, displacement = v / SCALE, x / (g.tick * SCALE)
        strain = method.B @ displacement
        volume_strain = g.n * strain[: g.cells]
        # At most six incident face terms, |x_i| < 2^52 and n <= 48.
        # Test positivity on integers even just below the collapse threshold.
        div_min = int((a.B[: g.cells] @ x).min())
        smallest = (g.tick * SCALE + g.n * div_min) / (g.tick * SCALE)
        if not np.isfinite(smallest) or smallest <= 0:
            raise ArithmeticError(f"linearized volume ratio {smallest} at step {index}")
        if recorder is not None:
            recorder(mid, heat.sum(axis=0))
        body = g.n * strain[a.cubic]
        e = method.energy(strain, u)
        fields = a.centered(u)
        accel = a.centered((u - v0) * g.tick)
        ang = curl(g, fields).ravel()
        channels = heat.sum(axis=1) * method.volume
        history.append(
            {
                "t": index / g.tick,
                "energy": e,
                "heat": channels.tolist(),
                "input": input_total,
                "reversible": compression,
                "work": error,
                "discrepancy": float(
                    e - initial + sum(channels) + compression - input_total - error
                ),
                "newton": count,
                "cg": krylov,
                "radius": bound,
                "inlet_speed": maximum(z[method.pad]),
                "jump": maximum(push),
                "mach_min": float(mach.min()),
                "mach_max": float(mach.max()),
                "surface": maximum(displacement[g.surface]),
                "shear": maximum(body),
                "acceleration": maximum(np.linalg.norm(accel[:, g.solids], axis=0)),
                "gas_curl": maximum(ang[mask == grid.GAS]),
                "volume_min": smallest,
            }
        )
    summary = {
        "cells": g.cells,
        "faces": int(v.size),
        "rows": a.B.shape[0],
        "ports": int(a.ports.size),
        "solid": int(g.solids.sum()),
        "surface_faces": int(g.surface.size),
        "h": method.h,
        "steps": steps,
        "initial": initial,
        "final": e,
        "heating": dict(zip(CHANNELS, channels.tolist(), strict=True)),
        "input": input_total,
        "reversible": compression,
        "work_float": error,
        "max_balance_discrepancy": max(abs(b["discrepancy"]) for b in history),
        "max": {
            key: max(b[key] for b in history)
            for key in (
                "inlet_speed",
                "jump",
                "mach_max",
                "surface",
                "shear",
                "acceleration",
                "gas_curl",
                "newton",
                "cg",
            )
        },
        "min": {
            key: min(b[key] for b in history) for key in ("mach_min", "volume_min")
        },
        "restart_bounds": mon.result() if mon else None,
        "budget": mon.energy_budget(steps, x, v, heat.sum(axis=0)) if mon else None,
    }
    lam = a.k16[: g.cells] / (16 * g.n**2)
    jump = np.zeros(g.cells)
    jump[a.ports] = push
    surface = np.zeros(g.cells)
    surface[g.left[g.surface]] = displacement[g.surface]
    data = {
        "material": mask,
        "pressure": -lam * volume_strain,
        "midpoint_jump": jump,
        "surface": surface,
        "vorticity": ang,
        "acceleration": np.linalg.norm(accel, axis=0),
        "volume_strain": volume_strain,
        "thermal": heat.sum(axis=0),
    }
    data.update({"heat_" + name: heat[i] for i, name in enumerate(CHANNELS)})
    for i, axis in enumerate("xyz"):
        data["u" + axis] = fields[i]
        data["d" + axis] = a.centered(displacement)[i]
    if mon:
        data["step_velocity_error_upper"] = np.full(g.cells, 2 * bound)
    return summary, history, {k: v.reshape(shape) for k, v in data.items()}


def compare(base, changed):
    """Endpoint comparisons. Pressure jump comes from the final midpoint."""
    fields = ("midpoint_jump", "surface", "pressure", "vorticity", "thermal")
    result = {k: maximum(base[k] - changed[k]) for k in fields}
    for i, material in enumerate(("gas", "water", "solid"), 1):
        mask = base["material"] == i
        result[material] = max(
            maximum((base["u" + k] - changed["u" + k])[mask]) for k in "xyz"
        )
    return result


def vtk(path, data):
    n = data["pressure"].shape[0]
    ranges = {
        k: (np.arange(size) + 0.5) / n
        for k, size in zip("xyz", (2 * n, n, n), strict=True)
    }
    schema = [(k,) for k in data if k not in ("ux", "uy", "uz")]
    with path.open("wb") as stream:
        write_vtk(
            stream,
            data | ranges,
            schema,
            "KASUMI moving receiver",
            vector_name="velocity",
        )


def study(p, periods, gain, comparisons, witness=None, recorder=None):
    shifts = {} if witness is None else witness
    summary, history, data = solve(
        p,
        periods=periods,
        gain=gain,
        witness=shifts if comparisons else None,
        recorder=recorder,
    )
    doc = {
        "parameters": {k: v for k, v in p.items() if not k.startswith("_")},
        "gain": gain,
        "periods": periods,
        "primary": summary,
    }
    if comparisons:
        from .reaction_pair import assess

        a = assemble(p, gain=gain)
        b = assemble(p | {"modulus": 0}, gain=gain)
        doc["common_start"] = {
            "step_index": (summary["steps"] * 2) // 3,
            "comparison": assess(
                a,
                b,
                shifts["x"],
                shifts["v"],
                a.damping(shifts["thermal"]),
                shifts["w"],
                shifts["w0"],
            ),
        }
        doc["comparisons"] = {}
        for name, params, factor in (
            ("zero_mu", p | {"modulus": 0}, gain),
            ("no_swirl", p | {"swirl": 0}, gain),
            ("no_feedback", p, 0),
            ("half_dt", p | {"steps": 2 * p["steps"]}, gain),
        ):
            check, _, alt = solve(
                params,
                gain=factor,
                periods=periods,
                certify=False,
                base_damping=a.damping0 if name == "half_dt" else None,
            )
            doc["comparisons"][name] = {
                "endpoint_difference": compare(data, alt),
                "heating": check["heating"],
                "balance": check["max_balance_discrepancy"],
            }
    return doc, history, data


def main():
    import project

    from .reaction_history import Recorder

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="new directory for VTK and records")
    parser.add_argument("--case", type=Path, default=Path("examples/receiver"))
    parser.add_argument(
        "--periods", type=int, default=3, help="number of half time units"
    )
    parser.add_argument("--gain", type=int, default=8)
    parser.add_argument(
        "--compare", action="store_true", help="also run four diagnostic controls"
    )
    args = parser.parse_args()
    case = json.loads((args.case / "case.json").read_text(encoding="utf-8"))
    if case["model"] != "coupled" or case["version"] != 1:
        parser.error("expected a coupled case v1")
    p = project.checked("coupled", case["parameters"])
    name = project.geometry(p, *project.read_geometry(args.case, case))
    if name:
        p["_geometry"] = str(args.case / name)
    if args.output.exists():
        parser.error("output directory already exists")
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=args.output.parent) as stage:
        result = Path(stage) / "result"
        result.mkdir()
        witness = {}
        with Recorder(result / "trajectory.gz") as record:
            doc, history, data = study(
                p, args.periods, args.gain, args.compare, witness, record
            )
        doc["trajectory_sha256"] = record.hexdigest()
        if name:
            doc["geometry_sha256"] = case["geometry_sha256"]
        for filename, obj in (("summary.json", doc), ("history.json", history)):
            (result / filename).write_text(
                json.dumps(obj, indent=2, allow_nan=False) + "\n", encoding="utf-8"
            )
        if witness:
            np.savez_compressed(result / "witness.npz", **witness)
        vtk(result / "fields.vtk", data)
        if args.output.exists():
            parser.error("output directory already exists")
        result.rename(args.output)
    print(json.dumps(doc["primary"], indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
