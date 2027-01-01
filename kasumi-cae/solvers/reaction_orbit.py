"""Enclose the exact discrete receiver trajectory from its original initial data.

The trial midpoints and cell temperatures come from reaction_history.  Only
the trial damping is rounded to WARM.  The comparison trajectory uses the
real-valued thermal feedback law and the *fixed* assembled grid coefficients.
None of the bounds estimates a space or time discretization error.
"""

import argparse
import json
import zipfile
import zlib
from fractions import Fraction as Q
from hashlib import sha256
from itertools import pairwise
from math import isqrt
from pathlib import Path

import numpy as np

from . import reaction_history as archive
from .coupled_bounds import outward
from .coupled_grid import GAS, SOLID
from .reaction_cert import _ceil_root, _shock_endpoint, enclose
from .reaction_grid import CHANNELS, SCALE, WARM, assemble

# The bounds, unlike the recorded state, use Python integers.  U is a multiple
# of both SCALE (velocity) and WARM (rounded temperature for trial damping).
_U = 1 << 80
_STRIDE = _U // SCALE


def _ceil(p, q):
    return -(-p // q)


def _sqrt_up(p, q):
    """Smallest integer r >= 0 with r² >= p/q, including exact squares."""
    return _ceil_root(_ceil(p, q))


def _cubic_error(n, tick, k16, s, z, e):
    """Enclose the nonlinear secant change at fixed trial row velocity.

    The two strain arguments move by the same amount, at most e/sqrt(k).
    A bound on the derivative in that direction is 3 q max(|s|,|t|)^2
    over the enlarged box.  Here e and the result are in units 1/U,
    s and s+z in units 1/(tick*SCALE), and 3q = k16*n²/8.
    """
    delta = _sqrt_up(16 * e**2, k16)
    bound = _ceil(max(abs(s), abs(s + z)) * _STRIDE, tick) + delta
    return _ceil(k16 * n**2 * delta * bound**2, 8 * _U**2)


def _cell_error(lo, hi, recorded):
    """Distance to the exact binary64 value, rounded up to 1/U."""
    p, q = float(recorded).as_integer_ratio()
    return max(hi - (p * _U // q), _ceil(p * _U, q) - lo)


def _check_size(value):
    # A coarse enclosure can grow superlinearly long before the simulation
    # ends.  Fail rather than allowing unbounded integer or JSON growth.
    if value.bit_length() > 256:
        raise ArithmeticError("trajectory enclosure exceeded 256 bits")


class _Orbit:
    def __init__(self, a):
        self.a = a
        g = a.grid
        self.x = np.zeros_like(a.initial)
        self.v = a.initial.copy()
        archive._vector(self.v, np.int64)
        self.thermal = np.zeros(g.cells)
        self.low, self.high = [0] * g.cells, [0] * g.cells
        self.e = self.displacement = 0
        self.cold, self.hot = [0] * 5, [0] * 5
        self.mass2 = int(a.mass2.min())
        self.denom = 4 * _U * g.Rscale
        self.rate_unit = self.denom * _U**2
        self.d0 = a.damping0.tolist()
        self.k16 = a.k16.tolist()
        self.kind = a.kind.tolist()
        self.area = a.area.tolist()
        self.wind = a.wind.tolist()
        self.cubic = a.cubic.tolist()

        # A checked stencil has at most six coefficients ±1 per row.
        # Together with the archive's strict 2^52 bounds this also protects
        # the int64 B@x, B@mid, x+mid, 2*mid-v products and sums below.
        if np.any(np.diff(a.B.indptr) > 6):
            raise ValueError("unexpected receiver stencil width")
        cols = a.B.indices.tolist()
        ptr = a.B.indptr.tolist()
        self.columns = [cols[l:r] for l, r in pairwise(ptr)]
        share = a.share.tocsc()
        owners = list(zip(share.indices.tolist(), share.data.tolist(), strict=True))
        ptr = share.indptr.tolist()
        self.owners = [owners[l:r] for l, r in pairwise(ptr)]
        if any(
            sum(w for _, w in row) != 4 or any(w < 0 for _, w in row)
            for row in self.owners
        ):
            raise ValueError("invalid thermal partition")

    def _transport(self, s, z, damping, radius):
        """Transport mechanical error, preserving the linear spring energy."""
        a, g = self.a, self.a.grid
        dlow, dhigh = [0] * len(z), [0] * len(z)
        pull = [0] * self.v.size
        for j, speed in enumerate(z):
            row = 0
            if self.d0[j]:
                lo = hi = 0
                for c, weight in self.owners[j]:
                    lo += weight * self.low[c]
                    hi += weight * self.high[c]
                dlow[j] = self.d0[j] * (4 * _U + a.gain * lo)
                dhigh[j] = self.d0[j] * (4 * _U + a.gain * hi)
                # Include both feedback propagation and trial WARM rounding.
                center = damping[j] * (_U // WARM)
                width = max(abs(center - dlow[j]), abs(dhigh[j] - center))
                row += _ceil(abs(speed) * _STRIDE * width, self.denom)
            if self.cubic[j]:
                row += _cubic_error(g.n, g.tick, self.k16[j], s[j], speed, self.e)
            if row:
                for i in self.columns[j]:
                    pull[i] += row

        # e² = Σ m Δv² + Σ k (B Δx)².  Polarization and monotonicity
        # leave only the residual and the pullback of the two row errors.
        # enclose.radius = residual norm upper / (2*m_min).
        force = _ceil_root(sum(v * v for v in pull))
        miss = self.mass2 * radius * _U + Q(force, g.tick)
        increase = _sqrt_up(2 * miss.numerator**2, self.mass2 * miss.denominator**2)
        old = self.e
        self.e += increase
        _check_size(self.e)
        endpoint = _sqrt_up(2 * self.e**2, self.mass2)
        midpoint = _sqrt_up((old + self.e) ** 2, 2 * self.mass2)
        self.midpoint, self.endpoint = midpoint, endpoint
        self.displacement += midpoint  # units 1/(U*tick)
        return dlow, dhigh, midpoint, endpoint

    def _heating(self, z, dlow, dhigh, midpoint):
        g = self.a.grid
        lower, upper = [0] * g.cells, [0] * g.cells
        for j, speed in enumerate(z):
            if not (self.d0[j] or self.area[j]):
                continue
            width = len(self.columns[j]) * midpoint
            center = abs(speed) * _STRIDE
            lo = dlow[j] * max(0, center - width) ** 2
            hi = dhigh[j] * (center + width) ** 2
            index = self.kind[j] + 1
            self.cold[index] += lo
            self.hot[index] += hi
            if self.area[j]:
                relative = (self.wind[j] - speed) * _STRIDE
                args = (_U, self.area[j], self.denom)
                left = _shock_endpoint(relative - width, *args, upper=False)
                right = _shock_endpoint(relative + width, *args, upper=True)
                self.cold[0] += left
                self.hot[0] += right
                lo += left
                hi += right
            for c, weight in self.owners[j]:
                lower[c] += weight * lo
                upper[c] += weight * hi

        # Sum before outward rounding. Heat-share integers have denominator 4.
        unit = 4 * g.tick * self.denom * _U
        for c in range(g.cells):
            self.low[c] += lower[c] // unit
            self.high[c] += _ceil(upper[c], unit)
        _check_size(max(self.high))

    def step(self, mid, after):
        a, g = self.a, self.a.grid
        archive._vector(mid, np.int64)
        archive._vector(after, np.float64)
        if mid.shape != self.v.shape or after.shape != self.thermal.shape:
            raise ValueError("unexpected trajectory dimensions")
        if np.any(after < self.thermal):
            raise ValueError("heating decreased")
        damping = a.damping(self.thermal)
        radius = enclose(
            a.B,
            a.mass2,
            a.k16,
            a.cubic,
            damping,
            a.dscale,
            a.area,
            a.wind,
            g.n,
            g.tick,
            SCALE,
            self.x,
            self.v,
            mid,
        )["radius"]
        s, z = (a.B @ self.x).tolist(), (a.B @ mid).tolist()
        dlow, dhigh, midpoint, endpoint = self._transport(
            s, z, damping.tolist(), radius
        )
        self._heating(z, dlow, dhigh, midpoint)
        self.x, self.v = self.x + mid, 2 * mid - self.v
        archive._vector(self.x, np.int64)
        archive._vector(self.v, np.int64)
        self.thermal = after
        err = max(
            _cell_error(lo, hi, t)
            for lo, hi, t in zip(self.low, self.high, after, strict=True)
        )
        return {
            "mechanical_norm_upper": outward(Q(self.e, _U)),
            "endpoint_velocity_upper": outward(Q(endpoint, _U)),
            "midpoint_velocity_upper": outward(Q(midpoint, _U)),
            "displacement_upper": outward(Q(self.displacement, _U * g.tick)),
            "cell_heat_error_upper": outward(Q(err, _U)),
        }

    def heat(self):
        g = self.a.grid
        factor = g.volume / (g.tick * self.rate_unit)
        return {
            key: [outward(lo * factor, False), outward(hi * factor)]
            for key, lo, hi in zip(CHANNELS, self.cold, self.hot, strict=True)
        }


def _pressure(r, upper):
    """Enclose push(r/U) per unit area in units 1/(4 U²), including cutoff."""
    r = max(0, r)
    root = _ceil_root if upper else isqrt
    return r * (3 * r + root(9 * r * r + 16 * _U**2))


def _jump(a, mid, midpoint):
    """Use monotonicity at both ends of every port's midpoint interval."""
    lows, highs, errors = [], [], []
    count = a.ports.size
    # The port rows are -I, so the relative velocities are wind + mid.
    for wind, w in zip(a.wind[-count:].tolist(), mid[-count:].tolist(), strict=True):
        r = (wind + w) * _STRIDE
        lo, hi = _pressure(r - midpoint, False), _pressure(r + midpoint, True)
        lows.append(lo)
        highs.append(hi)
        errors.append(max(_pressure(r, True) - lo, hi - _pressure(r, False)))
    unit = 4 * _U**2
    return Q(max(lows), unit), Q(max(highs), unit), Q(max(errors), unit)


def _curl_square(a, v):
    """Maximum gas |curl|² of the stored velocity, unit n²/(16 SCALE²).

    Reconstruct receiver.centered and coupled_fields._gradient in integers.
    A center numerator is a pairwise sum. Each directional difference takes
    both neighbors for a centered stencil, twice a one-sided difference if
    only one exists, and zero if neither neighbor is gas. Unavailable faces
    have zero velocity except for the explicitly restored right inlet.
    """
    g = a.grid
    gas = g.material == GAS
    padded = np.append(v[: g.mass2.size], np.int64(0))
    centers = padded[g.ids].sum(axis=1)
    centers[0, a.ports] += v[g.mass2.size :]

    # With |v| < 2^52 a two-face sum is < 2^53, a doubled difference
    # < 2^55, and each signed curl numerator < 2^56. Square in Python.
    def difference(component, direction):
        axis = 2 - direction
        u = centers[component].reshape(gas.shape)
        front = np.roll(gas, -1, axis)
        back = np.roll(gas, 1, axis)
        front.swapaxes(0, axis)[-1] = False
        back.swapaxes(0, axis)[0] = False
        right = np.where(front, np.roll(u, -1, axis), u)
        left = np.where(back, np.roll(u, 1, axis), u)
        return ((right - left) * np.where(front & back, 1, 2))[gas]

    terms = [
        (difference(j, i) - difference(i, j)).tolist()
        for i, j in ((1, 2), (2, 0), (0, 1))
    ]
    return max(x * x + y * y + z * z for x, y, z in zip(*terms, strict=True))


def _surface_radius(run, dx):
    """A gravity spring row has Bx equal to a single surface displacement."""
    a, g = run.a, run.a.grid
    end = g.B.shape[0]
    start = end - g.surface.size
    block = a.B[start:end]
    if (
        np.any(np.diff(block.indptr) != 1)
        or not np.array_equal(block.indices, g.surface)
        or np.any(block.data != 1)
    ):
        raise ValueError("unexpected surface rows")
    k16 = min(run.k16[start:end])
    if k16 <= 0:
        raise ValueError("nonpositive surface stiffness")
    return min(dx, Q(_sqrt_up(16 * run.e**2, k16), _U))


def _bulk(run, dx):
    """Max |fluid pressure| and min linearized volume, grouped by stiffness.

    The first block gives V=1+n Bx.  Pressure is -lambda n Bx with
    lambda=k16/(16 n²), excluding the separate inlet jump.  Each row
    has at most six signed faces.  The strain bound from k(B dx)² ≤ e²
    can be much smaller than the sum of individual face bounds.
    """
    a, g = run.a, run.a.grid
    div = a.B[: g.cells] @ run.x
    x_unit = SCALE * g.tick
    fluid = g.material.ravel() != SOLID
    keys = a.k16[: g.cells]
    volumes, pressures = [], []
    for k16 in np.unique(keys).tolist():
        if k16 <= 0:
            raise ValueError("nonpositive bulk stiffness")
        cells = keys == k16
        width = g.n * min(6 * dx, Q(_sqrt_up(16 * run.e**2, k16), _U))
        ratio = 1 + Q(g.n * int(div[cells].min()), x_unit)
        volumes.append((ratio - width, ratio + width, width))
        if (cells & fluid).any():
            lam = Q(k16, 16 * g.n**2)
            peak = lam * Q(g.n * int(abs(div[cells & fluid]).max()), x_unit)
            error = lam * width
            pressures.append((max(0, peak - error), peak + error, error))
    lo, hi, error = zip(*volumes, strict=True)
    return {
        "volume_min": (min(lo), min(hi), max(error)),
        "fluid_pressure": tuple(max(column) for column in zip(*pressures, strict=True)),
    }


def _fields(run, mid):
    """Bound discrete extrema, with a separate uniform error at every site.

    All use the receiver's normalized units. The reference for errors is
    exact real arithmetic on the stored x, v, mid, not a rounded VTK file.
    Fields other than the inlet jump are measured at the step endpoint.
    """
    a, g = run.a, run.a.grid
    dx = Q(run.displacement, _U * g.tick)
    x_unit = SCALE * g.tick
    surface = Q(int(abs(run.x[g.surface]).max()), x_unit)
    surface_error = _surface_radius(run, dx)

    # Cell averaging preserves the uniform face error. Each derivative
    # costs at most 2*n times that error. Two derivatives per component
    # and Euclidean length give a factor 4*sqrt(3)*n for curl.
    radicand = _curl_square(a, run.v) * (g.n * (_STRIDE // 4)) ** 2
    curl_error = Q(_ceil_root(3 * (4 * g.n * run.endpoint) ** 2), _U)
    jump_lo, jump_hi, jump_error = _jump(a, mid, run.midpoint)
    limits = {
        "surface": (
            max(0, surface - surface_error),
            surface + surface_error,
            surface_error,
        ),
        **_bulk(run, dx),
        "gas_curl": (
            max(0, Q(isqrt(radicand), _U) - curl_error),
            Q(_ceil_root(radicand), _U) + curl_error,
            curl_error,
        ),
        "jump": (jump_lo, jump_hi, jump_error),
    }
    intervals = {
        key: [outward(lo, False), outward(hi)] for key, (lo, hi, _) in limits.items()
    }
    errors = {key: outward(err) for key, (_, _, err) in limits.items()}
    return intervals, errors


def verify(folder, case=None):
    """Validate the archive and enclose every step without calling the solver."""
    folder = Path(folder)
    doc = archive._json(folder / "summary.json")
    checked = archive.verify(folder, case)
    archive._match(doc, archive._json(folder / "summary.json"), "summary during replay")
    a = assemble(archive._parameters(doc, case), gain=doc["gain"])
    run = _Orbit(a)
    steps = checked["steps"]
    digest = sha256()
    records = archive._records(
        folder / "trajectory.gz", a.initial.size, a.grid.cells, steps, digest
    )
    history, maxima = [], {}
    for i, (mid, after) in enumerate(records, 1):
        bounds = run.step(mid, after)
        for key, value in bounds.items():
            maxima[key] = max(maxima.get(key, 0.0), value)
        fields, errors = _fields(run, mid)
        history.append(
            {
                "step": i,
                **bounds,
                "heat": run.heat(),
                "fields": fields,
                "field_errors": errors,
            }
        )
    archive._match(
        digest.hexdigest(), checked["trajectory_sha256"], "trajectory digest"
    )
    # Taking the same extremum on both endpoints preserves enclosure.
    summary = {}
    for key in history[0]["fields"]:
        extreme = min if key == "volume_min" else max
        summary[key] = [
            extreme(row["fields"][key][i] for row in history) for i in (0, 1)
        ]
    return {
        "scope": "exact discrete orbit from fixed grid initial data, real thermal feedback, excludes space and time discretization errors",
        "trajectory_sha256": digest.hexdigest(),
        "steps": steps,
        "gain": a.gain,
        "tick": a.grid.tick,
        "maxima": maxima,
        "heat": history[-1]["heat"],
        "history": history,
        "fields": summary,
        "field_errors": {
            key: max(row["field_errors"][key] for row in history) for key in summary
        },
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    parser.add_argument("--case", type=Path, help="original receiver case directory")
    args = parser.parse_args()
    try:
        report = verify(args.folder, args.case)
    except (
        OSError,
        ValueError,
        ArithmeticError,
        KeyError,
        TypeError,
        EOFError,
        zipfile.BadZipFile,
        zlib.error,
    ) as error:
        parser.error(str(error))
    print(json.dumps(report, indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
