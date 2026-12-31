"""Independent numerical check of a KASUMI-GRID 4 run with an arrival.

Run on a verified case directory, its coupled-grid.txt, or a gzip copy.
Use the recorded model (sparse rows, rays, initial data), without any
production imports. Rebuild pressure differences, solve both continuous
paths by tolerance refinement and the exact-midpoint equations by sparse
LU. These are numerical cross-checks for the fixed mesh. They confer no
additional proof, in particular no bound for a continuum PDE.
"""

import argparse
import gzip
import hashlib
import json
from fractions import Fraction as Q
from pathlib import Path

import numpy as np
from scipy import sparse
from scipy.integrate import solve_ivp
from scipy.sparse.linalg import factorized

V, RAY, C = 2**32, 2**12, 16
TOLERANCES = ((1e-13, 1e-19), (1e-11, 1e-17))
CHANNELS = ("shock", "drag", "fluid", "solid", "slip", "area", "time", "iteration")
SIGNALS = ("elevation", "vertical", "strain", "curl", "velocity", "power")


def require(condition, message):
    if not condition:
        raise AssertionError(message)


class Model:
    def __init__(self, source):
        path = source / "coupled-grid.txt" if source.is_dir() else source
        raw = path.read_bytes()
        if path.suffix == ".gz":
            raw = gzip.decompress(raw)
        self.digest = hashlib.sha256(raw).hexdigest()
        lines = iter(raw.decode("ascii").splitlines())
        require(next(lines) == "KASUMI-GRID 4", "wrong archive version")

        def ints():
            return list(map(int, next(lines).split()))

        def vector():
            row = np.fromstring(next(lines), dtype=np.int64, sep=" ")
            require(row.shape == (faces,), "face count")
            return row

        n, steps, faces, rows, gas, degree, amp, _, four = ints()
        self.n, self.steps, self.faces, self.T = n, steps, faces, 2 * steps
        self.degree, self.amp, self.four = degree, amp, bool(four)
        require(
            degree in (10, 14, 18) and amp == 128,
            "expected the polynomial reconstruction",
        )
        require(
            8 <= steps <= 512 and 6 <= n <= 24 and n**3 * steps <= 2_600_000,
            "outside the CAE grid range",
        )
        require(faces == n * n * (6 * n - 5), "staggered face dimensions")
        self.m2 = vector()
        k, r, kind = np.empty((3, rows), dtype=np.int64)
        data, cols, ptr = [], [], [0]
        for i in range(rows):
            k[i], r[i], kind[i], *pairs = ints()
            require(
                len(pairs) % 2 == 0 and all(0 <= j < faces for j in pairs[::2]),
                "invalid sparse row",
            )
            cols.extend(pairs[::2])
            data.extend(pairs[1::2])
            ptr.append(len(cols))
        self.B = sparse.csr_matrix((data, cols, ptr), shape=(rows, faces))
        self.k, self.r, self.kind = k, r, kind
        self.width = int(abs(self.B).sum(axis=1).max())
        self.depth = int(abs(self.B).sum(axis=0).max())
        self.mass = self.m2 / (2 * n**3)
        self.spring = k / (C * n**3)
        self.damping = r / (C * n**3 * 2 * self.T)
        rays = np.array([ints() for _ in range(gas)], dtype=np.int64)
        self.cells = rays[:, 0]
        self.origin, self.speed, self.q = (
            rays[:, 1:].reshape(gas, 5, 3).transpose(2, 0, 1)
        )
        require(np.all((self.q > RAY) & (self.q <= 2 * RAY)), "local Mach range")
        require(np.all((self.speed > 0) & (self.speed <= 2 * RAY)), "front speed range")
        self.initial = vector()
        self.stored = [vector() for _ in range(steps)]
        present, *self.address = ints()
        require(present == 1, "an arrival is needed")
        require(
            0 <= self.address[1] < steps and 0 < self.address[2] <= self.address[3],
            "arrival offset",
        )
        self.site = list(map(Q, next(lines).split()))
        require(len(self.site) == 36, "arrival record")
        self.snapshot = np.stack([vector(), vector()])
        if source.is_dir():
            with np.load(source / "coupled-contact.npz", allow_pickle=False) as contact:
                actual = np.stack([contact["face_d"], contact["face_v"]])
                np.testing.assert_array_equal(self.snapshot, actual, strict=True)
        self.history = [[Q(x) for x in line.split()] for line in lines]
        require(np.shape(self.history) == (steps + 1, 42), "history size")

        # Time inside a gas cell lies between the crossings of its two
        # x faces. The common denominator of the crossing times is n*s.
        i = self.cells[:, None] % (2 * n)
        self.enter = n * self.origin - RAY * (i + 1)
        self.leave = n * self.origin - RAY * i
        # Group equal Mach numbers and speeds so all shock integrals
        # remain exact through the time clipping and summation.
        pairs = np.stack([self.q.ravel(), self.speed.ravel()], axis=1)
        unique, index = np.unique(pairs, axis=0, return_inverse=True)
        self.index = index.reshape(self.q.shape)
        self.flux = []
        rates = []
        for q, s in unique:
            x = Q(int(q), RAY)
            j = 2 * (x**2 - 1) ** 3 / (9 * x * (x**2 + 2))
            self.flux.append(j / (n**3 * int(s)))
            rates.append(int(2**36 * j))
        self.rates = np.array(rates)[self.index]
        self.shape = (n, n, 2 * n)

    def pressure(self, step):
        # Integrate the pressure jump over the swept length, floor once
        # after averaging the four rays, then difference adjacent cells.
        a = np.minimum(
            RAY * self.T,
            np.maximum(0, self.n * self.speed * step - self.T * self.enter),
        )
        pa = a * (self.q**2 - RAY**2)
        numerator = np.stack([pa[:, 1:].sum(1), 4 * pa[:, 0]])
        cells = np.zeros((2, 2 * self.n**3), dtype=np.int64)
        cells[:, self.cells] = (numerator * (V // RAY**2)) // (6 * RAY * self.T)
        p = cells.reshape((2, *self.shape))
        return np.concatenate(
            [-np.diff(p, axis=i).reshape(2, -1) for i in (3, 2, 1)], axis=1
        )

    def heat(self, t):
        end = np.minimum(t.numerator * self.speed * self.n, t.denominator * self.leave)
        start = t.denominator * np.maximum(self.enter, 0)
        exposure = np.maximum(0, end - start)

        def total(cols):
            lengths = np.zeros(len(self.flux), dtype=np.int64)
            np.add.at(lengths, self.index[:, cols], exposure[:, cols])
            return (
                sum(
                    rate * int(length)
                    for rate, length in zip(self.flux, lengths, strict=True)
                )
                / t.denominator
            )

        return total(slice(1, None)) / 4, total(0)

    def sampled(self, step):
        a = (2 * step - 1) * self.n * self.speed
        active = (2 * self.T * self.enter < a) & (a <= 2 * self.T * self.leave)
        m = self.rates * active
        count = m[:, 1:].sum() if self.four else 4 * m[:, 0].sum()
        return Q(int(count), 4 * 2**36 * self.T * self.n**2)


class Dynamics:
    def __init__(self, m):
        self.m = m
        self.b = m.B.astype(float)
        self.stiffness = self.b.T @ sparse.diags(m.spring) @ self.b
        self.resistance = self.b.T @ sparse.diags(m.damping) @ self.b
        # Eliminate the displacement in the midpoint linear system.
        self.mid = factorized(
            (
                2 * m.T * sparse.diags(m.mass)
                + self.resistance
                + self.stiffness / (2 * m.T)
            ).tocsc()
        )
        self.steps = np.zeros(len(TOLERANCES), dtype=int)
        # The squared velocity polynomial has degree 2*(degree-1).
        # Gauss-Legendre integrates it without the production moment matrix.
        x, w = np.polynomial.legendre.leggauss(m.degree)
        self.basis = np.vander((x + 1) / 2, m.degree, increasing=True).T / (V * m.amp)
        self.weights = w / (2 * m.T)

    def integral(self, coefficients):
        v = np.stack([row[1] for row in coefficients[:-1]]).T
        doses = ((self.b @ (v @ self.basis)) ** 2 @ self.weights) * self.m.damping
        return np.bincount(self.m.kind, weights=doses, minlength=4)

    def joint(self, center, doses, reference):
        # Mechanical error together with all four root-dose errors.
        difference = center - reference[:-4].reshape(2, -1)
        loss = (np.sqrt(doses) - np.sqrt(reference[-4:])) ** 2
        return np.sqrt(2 * (self.energy(*difference) + sum(loss)))

    def losses(self, v):
        return np.bincount(
            self.m.kind, weights=self.m.damping * (self.b @ v) ** 2, minlength=4
        )

    def energy(self, d, v):
        return (self.m.mass @ (v**2) + self.m.spring @ ((self.b @ d) ** 2)) / 2

    def midpoint(self, x, force):
        m = self.m
        d, v = np.split(x[:-4], 2)
        w = self.mid(2 * m.T * m.mass * v + force - self.stiffness @ d)
        return np.r_[d + w / m.T, 2 * w - v, x[-4:] + self.losses(w) / m.T]

    def advance(self, state, first, last, trial, length=1):
        m = self.m

        def ode(t, x):
            d, v = x[: m.faces], x[m.faces : -4]
            a = (
                first
                + t * m.T * (last - first)
                - self.stiffness @ d
                - self.resistance @ v
            )
            return np.concatenate((v, a / m.mass, self.losses(v)))

        rtol, atol = TOLERANCES[trial]
        dt = float(Q(length) / m.T)
        result = solve_ivp(
            ode,
            (0, dt),
            state,
            first_step=dt,
            method="DOP853",
            rtol=rtol,
            atol=atol,
        )
        require(result.success, result.message)
        self.steps[trial] += result.nfev
        return result.y[:, -1]


def reconstruct(m, x, left, right):
    """Recover the reported centers, independently of the stopped motion.

    For degree > 2 combine the base path with its correction *before*
    the recurrence. The linear term of the base velocity is even, so
    translating by it commutes with rounding to a multiple of two.
    This calculation supplies comparison centers only, never the reference.
    """
    d, v = x
    result = x.copy()
    coeff = [x]
    f = 2 * C * m.T * m.n * m.amp
    # The incidence products below are exact if this conservative
    # bound fits. Keep the guard itself in arbitrary precision.
    pressure = f * max(int(abs(left).max()), int(abs(right - left).max()))
    k, r = int(m.k.max()), int(m.r.max())
    for j in range(1, m.degree + 1):
        largest = max(int(abs(d).max()), int(abs(v).max()))
        require(m.width * largest < 2**63, "incidence may overflow int64")
        strain, rate = m.B @ d, m.B @ v
        # The largest displacement and the stiffest row can be in
        # different phases. Bound the actual row load before Bᵀ.
        require(
            2 * k * int(abs(strain).max()) + r * int(abs(rate).max()) < 2**63,
            "row stress may overflow int64",
        )
        stress = 2 * m.k * strain + m.r * rate
        bound = pressure + m.depth * int(abs(stress).max())
        den = C * m.T**2 * m.m2 * j * (j + 1)
        require(
            bound + int(den.max()) < 2**63, "polynomial coefficient may overflow int64"
        )
        rhs = f * left if j == 1 else f * (right - left) if j == 2 else 0
        rhs = rhs - m.B.T @ stress
        d, v = (
            v // j,
            ((rhs + den // 2) // den) * (j + 1) if j < m.degree else np.zeros_like(v),
        )
        require(
            int(abs(result).max()) + max(int(abs(d).max()), int(abs(v).max())) < 2**63,
            "endpoint may overflow int64",
        )
        result[0] += d
        result[1] += v
        coeff.append((d, v))
    return result, coeff


def check_projection(m, coeff, scale):
    # Exact Horner evaluation with a single floor at the dyadic scale.
    a, b = m.address[2:4]
    value = np.array(coeff[-1], object)
    denominator = 1
    for row in reversed(coeff[:-1]):
        denominator *= b
        value = value * a + denominator * np.array(row, object)
    encoded = (value * 2**40) // (denominator * m.amp * scale.astype(object))
    np.testing.assert_array_equal(encoded, m.snapshot)


def convergence(pair):
    """Tolerance deltas for every face and each of the four ODE integrals."""
    difference = abs(pair[0] - pair[1])
    delta = np.r_[difference[:-4].reshape(2, -1).max(axis=1), difference[-4:].max()]
    require(np.all(delta < np.array([1e-13, 1e-12, 1e-15])), f"refinement {delta}")
    return delta


def rotation(m, states):
    # Independent matrix construction. Average (staggered) normal strains
    # at the cell centres and transverse shears on edges at the same vertex.
    n = m.n
    vertex = [(31 * n + 10) // 20, (3 * n + 2) // 4, (n + 1) // 2]
    dims = (2 * n, n, n)
    box = tuple(slice(c - 1, c + 1) for c in vertex)
    cells = np.zeros(m.shape, dtype=bool)
    cells.flat[m.cells] = True
    in_gas = bool(np.all(cells.transpose(2, 1, 0)[box]))

    def spectrum(v):
        start = 0
        matrix = np.empty((3, 3))
        for i in range(3):
            shape = list(dims)
            shape[i] -= 1
            stop = start + int(np.prod(shape))
            field = v[start:stop].reshape(shape, order="F")
            start = stop
            for j in range(3):
                if i == j:
                    width = [(0, 0)] * 3
                    width[i] = (1, 1)
                    diff = np.diff(np.pad(field, width), axis=i)[box]
                    assert diff.size == 8
                else:
                    cuts = list(box)
                    cuts[i] = vertex[i] - 1
                    diff = np.diff(field, axis=j)[
                        tuple(
                            cuts[axis] if axis != j else vertex[j] - 1
                            for axis in range(3)
                        )
                    ]
                    assert diff.size == 2
                matrix[i, j] = n * diff.mean()
        values = np.linalg.eigvals(matrix)
        delta = np.prod(
            [(values[i] - values[j]) ** 2 for i in range(3) for j in range(i)]
        )
        return float(delta.real), float(np.max(abs(values.imag)))

    initial, first = spectrum(m.initial / V)
    a, b, error = map(float, m.site[33:36])
    np.testing.assert_allclose(initial, a, rtol=1e-10, atol=1e-25)
    arrival = []
    for y in states:
        d, omega = spectrum(y[m.faces : 2 * m.faces])
        require(abs(d - b) <= error, "arrival discriminant")
        if in_gas and a < 0 and b + error < 0:
            require(first > 0 and omega > 0, "missing complex eigenvalues in gas")
        arrival.append([d, omega])
    return {
        "vertex": vertex,
        "gas": in_gas,
        "initial": initial,
        "initial_imaginary": first,
        "arrival": arrival[0][0],
        "arrival_imaginary": arrival[0][1],
        "interval": [b - error, b + error],
        "refinement": abs(arrival[0][0] - arrival[1][0]),
    }


def observations(m, states, first, last):
    _, step, a, b, x, y, z, wx, wy, wz, _, beam, ray = m.address
    t = (step + Q(a, b)) / m.T
    require(t == m.site[0], "arrival time")
    require(m.cells[beam] == np.ravel_multi_index((z, y, x), m.shape), "gas cell")
    s = int(m.speed[beam, ray + 1])
    x0 = int(m.origin[beam, ray + 1])
    require(x0 - t * s == Q(x * RAY, m.n), "ray does not arrive at the shared face")

    # Indices below follow the geometry directly. Do not consult B.
    def east(i, j, k):
        return np.ravel_multi_index((k, j, i), (m.n, m.n, 2 * m.n - 1))

    def top(i, j, k):
        return m.n**2 * (2 * m.n - 1) + np.ravel_multi_index(
            (k, j, i), (m.n, m.n - 1, 2 * m.n)
        )

    surface = top(wx, wy, wz)
    shared = east(x - 1, y, z)
    force = Q(
        int(first[shared]) * b + a * int(last[shared] - first[shared]), b * V * m.n**2
    )
    require(force == m.site[18], "incident force")
    center = m.snapshot / 2**40
    bounds = np.array(m.site[21:23], float)
    intervals = np.array(m.site[23:33], float).reshape(5, 2)
    indices = [8, 10, 12, 14, 16, 19]
    value, radius = (
        np.array([m.site[i + k] for i in indices], float) for k in range(2)
    )
    require(
        np.all(abs(value) > radius) and np.all(intervals[:, 0] > 0),
        "indeterminate signs",
    )
    shock = m.heat(t)[0]
    require(m.site[23] <= shock <= m.site[24], "arrival shock")
    checks = []
    for sol in states:
        d, v = field = sol[:-4].reshape(2, -1)
        curl = m.n * (
            (v[top(x + 1, y, z)] - v[top(x, y, z)])
            - (v[east(x, y + 1, z)] - v[east(x, y, z)])
        )
        strain = m.n * (d[shared] - d[east(x - 2, y, z)])
        local = np.array(
            [d[surface], v[surface], strain, curl, v[shared], float(force) * v[shared]]
        )
        heat = np.r_[float(shock), sol[-4:]]
        peak = abs(field - center).max(axis=1)
        require(np.all(peak <= bounds), f"arrival face error {peak} > {bounds}")
        require(np.all(abs(local - value) <= radius), "arrival signal")
        require(
            np.all((intervals[:, 0] <= heat) & (heat <= intervals[:, 1])),
            "arrival heat",
        )
        checks.append((local, heat, peak))
    local, heat, peak = checks[0]
    delta = convergence(states)
    require(
        np.all(abs(local - checks[1][0]) <= radius / 100), "arrival signal refinement"
    )
    return {
        "time": str(t),
        "rotation": rotation(m, states),
        "dyadic_values": int(center.size),
        "peak_abs_dv": peak.tolist(),
        "bounds_dv": bounds.tolist(),
        "signals": dict(zip(SIGNALS, local.tolist(), strict=True)),
        "heat": dict(zip(CHANNELS[:5], heat.tolist(), strict=True)),
        "max_signal_ratio": float(np.max(abs(local - value) / radius)),
        "max_tolerance_delta_signal": float(abs(local - checks[1][0]).max()),
        "max_tolerance_delta_heat": float(delta[2]),
        "tolerance_delta_dv": delta[:2].tolist(),
    }


def study(source):
    m = Model(source)
    op = Dynamics(m)
    selector = 0 if m.four else 1
    scale = np.array([m.T * V, V])[:, None]
    stopped = np.stack([0 * m.initial, m.initial])
    corrected = [stopped * m.amp for _ in range(1 + selector)]
    dose = np.zeros((1 + selector, 4))
    raw_dose = np.zeros(4)
    midpoint = np.r_[(stopped / scale).ravel(), np.zeros(4)]
    states = [[midpoint.copy() for _ in TOLERANCES] for _ in range(1 + selector)]
    work, sampled = 0.0, Q()
    initial = op.energy(*(stopped / scale))
    require(
        all(x == 0 for i, x in enumerate(m.history[0]) if i != 40)
        and abs(float(m.history[0][40]) - initial) <= 2e-13 * initial,
        "initial state",
    )
    pressure = m.pressure(0)
    peak = np.zeros((3, 2))
    channel_ratios = np.zeros(8)
    face_ratios = np.zeros((3, 2))
    refinement = np.zeros(3)
    joint_ratios = np.zeros(3)
    for i, w in enumerate(m.stored, 1):
        new = m.pressure(i)
        first, last = pressure / (V * m.n**2), new / (V * m.n**2)
        for j, center in enumerate(corrected):
            corrected[j], coeff = reconstruct(m, center, pressure[j], new[j])
            dose[j] += op.integral(coeff)
            if j == 0 and i - 1 == m.address[1]:
                check_projection(m, coeff, scale)
        if i - 1 == m.address[1]:
            fraction = Q(*m.address[2:4])
            at = [
                op.advance(x, first[0], last[0], k, fraction)
                for k, x in enumerate(states[0])
            ]
            hit = observations(m, at, pressure[0], new[0])
        for j, pair in enumerate(states):
            for k, x in enumerate(pair):
                pair[k] = op.advance(x, first[j], last[j], k)
            refinement = np.maximum(refinement, convergence(pair))
        load = (first[selector] + last[selector]) / 2
        midpoint = op.midpoint(midpoint, load)
        stopped[0] += w
        stopped[1] = 2 * w - stopped[1]
        pressure = new
        work += (load @ (w / V)) / m.T
        raw_dose += op.losses(w / V) / m.T
        sampled += m.sampled(i)
        exact = m.heat(Q(i, m.T))
        shock = np.array(exact, float)
        raw = stopped / scale
        energy = op.energy(*raw)
        stop = float(sampled) + initial + work - energy
        discrete = float(sampled) + sum(midpoint[-4:])
        h = m.history[i]
        # Last six motion bounds in the transcript are in v,d order.
        shift = abs(corrected[0] - m.amp * stopped).max(axis=1)
        for k in (0, 1):
            require(
                Q(int(shift[k]), m.amp * int(scale[k, 0])) == h[35 - k] - h[37 - k],
                f"stored correction at {i}",
            )
        # KASUMI-GRID 4 row layout
        # 0:8 signed centers, 8:16 radii, 16:20 total and stop
        # 20:23 joint bounds, 23:31 selected and stopped dissipation
        # 31:34 shock samples, 34:40 motion bounds, 40:42 energy and work.
        r = np.array(h, float)
        require(sampled == h[31], f"sampled heat at {i}")
        require(h[0] <= exact[0] <= h[0] + h[8], f"four-ray shock at {i}")
        require(h[32] <= exact[selector] <= h[32] + h[33], f"chosen shock at {i}")
        # Only the auxiliary binary64 integration of printed centers
        # uses roundoff slack. Every certified enclosure below is tested
        # at the published width, without an additive tolerance.
        expected = np.r_[r[1:5], r[23:31]]
        integrated = np.r_[dose[0], dose[selector], raw_dose]
        require(
            np.all(abs(integrated - expected) <= 2e-13 * expected)
            and np.all(integrated >= 0),
            f"dissipation at {i}",
        )
        require(
            abs(energy - r[40]) <= 2e-13 * energy
            and abs(work - r[41]) <= 2e-13 * (initial + abs(work)),
            f"mechanical balance at {i}",
        )
        require(
            abs(stop - r[18]) <= 2e-13 * (initial + abs(work) + float(sampled)),
            f"energy at {i}",
        )
        limits = r[34:40].reshape(3, 2)[:, ::-1]
        trial = [c / (m.amp * scale) for c in corrected]
        for k in range(len(TOLERANCES)):
            fine, chosen = states[0][k], states[selector][k]
            joint = np.array(
                [
                    op.joint(raw, raw_dose, midpoint),
                    op.joint(trial[selector], dose[selector], chosen),
                    op.joint(trial[0], dose[0], fine),
                ]
            )
            require(np.all(joint <= r[20:23]), f"joint estimate at {i}")
            joint_ratios = np.maximum(joint_ratios, joint / r[20:23])
            target = shock[0] + sum(fine[-4:])
            selected = shock[selector] + sum(chosen[-4:])
            channels = np.r_[
                shock[0],
                fine[-4:],
                selected - target,
                discrete - selected,
                stop - discrete,
            ]
            diff = abs(channels - r[:8])
            require(
                np.all(diff <= r[8:16]) and shock[0] >= r[0],
                f"channels at {i}: {diff} vs {r[8:16]}",
            )
            require(
                abs(target - r[16]) <= r[17] and abs(target - stop) <= r[19],
                f"total at {i}",
            )
            ratios = np.divide(diff, r[8:16], out=np.zeros(8), where=r[8:16] > 0)
            channel_ratios = np.maximum(channel_ratios, ratios)
            field = fine[:-4].reshape(2, -1)
            errors = np.stack(
                [
                    raw - field,
                    trial[0] - field,
                    raw - midpoint[:-4].reshape(2, -1),
                ]
            )
            error = abs(errors).max(axis=2)
            require(np.all(error <= limits), f"motion at {i}: {error} vs {limits}")
            peak = np.maximum(peak, error)
            face_ratios = np.maximum(face_ratios, error / limits)
            if k == 0:
                end = channels
    return {
        "archive_sha256": m.digest,
        "n": m.n,
        "faces": m.faces,
        "steps": m.steps,
        "rtol": [r for r, _ in TOLERANCES],
        "atol": [a for _, a in TOLERANCES],
        "rhs_evaluations": op.steps.tolist(),
        "arrival": hit,
        "final": dict(zip(CHANNELS, end.tolist(), strict=True)),
        "max_tolerance_delta_dv_heat": refinement.tolist(),
        "arrival_exact_projection": True,
        "max_joint_ratio": dict(
            zip(("midpoint", "chosen", "four"), joint_ratios.tolist(), strict=True)
        ),
        "max_channel_ratio": dict(zip(CHANNELS, channel_ratios.tolist(), strict=True)),
        "motion": {
            name: {
                "peak_abs_dv": peak[k].tolist(),
                "max_ratio_dv": face_ratios[k].tolist(),
            }
            for k, name in enumerate(("stopped", "corrected", "stopped_vs_midpoint"))
        },
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", type=Path)
    parser.add_argument("--json", type=Path)
    args = parser.parse_args()
    result = json.dumps(study(args.case), indent=2, allow_nan=False)
    if args.json:
        with args.json.open("x", encoding="utf-8") as out:
            print(result, file=out)
    print(result)
