"""Numerical regression of the coupled certificate on a small 3-D mesh.

Only the test computes comparison trajectories. The ODE and direct
midpoint solves share the model's integer mesh and pressure knots.
They use physical units throughout and bypass the polynomial, PCG and
integer residual implementations. This check is independent of the
formal proofs and does not estimate error relative to a continuum PDE.
"""

import unittest
from fractions import Fraction as Q

import numpy as np
from scipy import sparse
from scipy.integrate import solve_ivp
from scipy.sparse.linalg import factorized

from solvers.coupled import SPEC, validate
from solvers.coupled_grid import GAS, K_SCALE, VEL, build
from solvers.coupled_load import DOSE, RAY, Incident, vortex
from solvers.coupled_step import integrate


def shock(g, wave, steps):
    """Integrate exact times of entry and exit for decreasing front position."""
    mids = [Q(2 * i + 1, 2 * g.tick) for i in range(steps)]
    final = Q(steps, g.tick)
    fine = center = sampled = Q(0)
    for iz, iy, cell in np.argwhere(g.material == GAS).tolist():
        for ray in range(5):
            start, speed, q = (
                Q(int(x[ray, iz, iy]), RAY)
                for x in (wave.origin, wave.speed, wave.strength)
            )
            entered = (start - Q(cell + 1, g.n)) / speed
            left = (start - Q(cell, g.n)) / speed
            rate = 2 * (q**2 - 1) ** 3 / (9 * q * (q**2 + 2))
            heat = rate * max(0, min(final, left) - max(0, entered))
            if ray:
                fine += heat / 4
            else:
                center += heat
                count = sum(entered < t <= left for t in mids)
                sampled += Q(count * int(rate * DOSE), DOSE * g.tick)
    return tuple(x / g.n**2 for x in (fine, center, sampled))


def reference(g, wave, v0, steps, final_fraction=1):
    """DOP853 on each affine forcing segment and one LU of the midpoint block."""
    count = len(v0)
    dt = 1 / g.tick
    volume = 1 / g.n**3
    mass = g.mass2 * volume / 2
    spring = g.k * volume / K_SCALE
    damping = g.r * volume / (2 * K_SCALE * g.tick)
    b = g.B.astype(float)
    stiffness = b.T @ sparse.diags(spring) @ b
    resistance = b.T @ sparse.diags(damping) @ b
    inv = sparse.diags(1 / mass)
    system = sparse.bmat(
        [[None, sparse.eye(count)], [-inv @ stiffness, -inv @ resistance]], format="csr"
    )
    midpoint = factorized((sparse.eye(2 * count) - dt / 2 * system).tocsc())

    def forcing(i):
        # For each interior face use the pressure difference directly.
        p = np.stack(wave.pressure(i), axis=-1).reshape(-1, 2)
        return (p[g.left] - p[g.right]) / (VEL * g.n**2)

    def losses(v):
        return np.bincount(g.kind, weights=damping * (b @ v) ** 2, minlength=4)

    def energy(d, v):
        return (mass @ (v**2) + spring @ ((b @ d) ** 2)) / 2

    def continuous_step(state, first, last, tolerance, fraction):
        def ode(t, x):
            rate = system @ x[:-4]
            rate[count:] += (first + (last - first) * (t / dt)) / mass
            return np.r_[rate, losses(x[count:-4])]

        sol = solve_ivp(
            ode,
            (0, dt * float(fraction)),
            state,
            method="DOP853",
            rtol=tolerance,
            atol=tolerance * 1e-6,
        )
        if not sol.success:
            raise AssertionError(sol.message)
        return sol.y[:, -1]

    mid = np.r_[np.zeros(count), v0 / VEL]
    mid_heat = np.zeros(4)
    histories = []
    # Two resolutions estimate the numerical oracle's own stability.
    # Neither tolerance enters any of the certificate checks.
    states = [[np.r_[mid, mid_heat] for _ in range(2)] for _ in range(2)]
    first = forcing(0)
    for i in range(steps):
        last = forcing(i + 1)
        for j in range(2):
            for k, tol in enumerate((1e-13, 1e-11)):
                states[j][k] = continuous_step(
                    states[j][k],
                    first[:, j],
                    last[:, j],
                    tol,
                    (final_fraction if i + 1 == steps else 1),
                )
        average = (first[:, 1] + last[:, 1]) / 2
        center = midpoint(mid + np.r_[np.zeros(count), dt / 2 * average / mass])
        mid = 2 * center - mid
        mid_heat += dt * losses(center[count:])
        histories.append(
            (tuple(states[0]), tuple(states[1]), np.r_[mid, mid_heat], average)
        )
        first = last
    return histories, energy, losses, mass


class CoupledDynamics(unittest.TestCase):
    def test_two_continuous_loads_and_direct_midpoint(self):
        p = {row[0]: row[3] for row in SPEC["parameters"]} | {
            "grid": 6,
            "steps": 24,
            "load_rule": "center",
            "shape": "sphere",
            "size": 0.46,
            "cx": 1.29,
            "cy": 0.44,
            "cz": 0.5,
            "fill": 0.5,
            "density": 2,
            "modulus": 6,
            "slip": 0.125,
            "drag": 0.25,
            "digits": 10,
            "shock_mach": 1.025,
            "swirl": 0.02,
            "bend": 0.0625,
        }
        validate(p)
        g = build(p)
        v0 = vortex(g, p)
        self.assertGreater(np.max(abs(v0)), 0)
        wave = Incident(g, p, v0)
        histories, energy, losses, mass = reference(g, wave, v0, p["steps"])
        shock_fine, shock_center, sampled = shock(g, wave, p["steps"])

        def joint(x, y):
            d, v = np.split(x[:-4] - y[:-4], 2)
            return np.sqrt(
                2 * energy(d, v) + 2 * np.sum((np.sqrt(x[-4:]) - np.sqrt(y[-4:])) ** 2)
            )

        def check_motion(i, x, y, radius):
            # No tolerance is added to the actual inequalities.
            self.assertLessEqual(joint(x, y), radius)
            d, v = np.split(x[:-4] - y[:-4], 2)
            self.assertLessEqual(np.max(np.sqrt(mass) * abs(v)), radius)
            self.assertLessEqual(np.max(np.sqrt(mass) * abs(d)), i * radius / g.tick)
            bars = np.sqrt(2 * x[-4:]) * radius + radius**2 / 2
            np.testing.assert_array_less(abs(x[-4:] - y[-4:]), bars)

        def run(iterations):
            available = energy(np.zeros_like(v0), v0 / VEL)
            prev = v0 / VEL
            discrete = np.zeros(4)
            seen = []

            def compare(i, d, v, record):
                nonlocal prev, available
                if i == 0:
                    return
                seen.append(i)
                disp, vel = d / (g.tick * VEL), v / VEL
                fine, chosen, mid, force = histories[i - 1]
                average = (prev + vel) / 2
                prev = vel
                available += (force @ average) / g.tick
                discrete[:] += losses(average) / g.tick
                check_motion(
                    i, np.r_[disp, vel, discrete], mid, float(record.iteration)
                )
                for trial, (tight, loose) in (
                    (record.fine, fine),
                    (record.chosen, chosen),
                ):
                    bound = float(trial.budget)
                    # Tolerance refinement must be small relative to the
                    # certificate, even at the first prefix.
                    self.assertLess(joint(tight, loose), bound / 100)
                    x = np.r_[
                        disp + trial.d / (VEL * g.tick * trial.amp),
                        vel + trial.v / (VEL * trial.amp),
                        np.array(trial.dose(), float),
                    ]
                    check_motion(i, x, tight, bound)

            result = integrate(
                g, wave, v0, p | {"iterations": iterations}, output=compare
            )
            self.assertEqual(seen, list(range(1, p["steps"] + 1)))
            measured = result["records"].ledger(wave.sweep(p["steps"]))
            self.assertEqual(measured["sampled"], sampled)
            centers = np.array(measured["values"], float)
            bars = np.array(measured["bars"], float)
            fine, chosen, mid, _ = histories[-1]
            target = float(shock_fine) + sum(fine[0][-4:])
            space = float(shock_center) + sum(chosen[0][-4:])
            time = float(sampled) + sum(mid[-4:])
            displacement = result["displacement"] / (VEL * g.tick)
            self.assertGreater(np.max(abs(displacement[g.surface])), 0)
            self.assertGreater(np.max(abs((g.div @ displacement)[g.solids])), 0)
            final = energy(displacement, result["velocity"] / VEL)
            stopped = float(sampled) + available - final
            independent = np.array(
                [
                    float(shock_fine),
                    *fine[0][-4:],
                    space - target,
                    time - space,
                    stopped - time,
                ]
            )
            np.testing.assert_array_less(abs(centers - independent), bars)
            self.assertLessEqual(
                abs(float(measured["total"]) - target), float(measured["total_bar"])
            )
            self.assertLessEqual(measured["values"][0], shock_fine)
            self.assertLessEqual(
                shock_fine, measured["values"][0] + measured["bars"][0]
            )
            self.assertLessEqual(measured["selected"], shock_center)
            self.assertLessEqual(
                shock_center, measured["selected"] + measured["selected_rounding"]
            )
            # Even an early stop must report the actual midpoint heat.
            # Its difference from the chosen ODE carries only the chosen
            # reconstruction error when evaluated with the stopped states.
            chosen_dose = sum(measured["chosen"])
            chosen_cost = float(result["records"].chosen.budget)
            chosen_width = (
                float(measured["selected_rounding"])
                + np.sqrt(2 * float(chosen_dose)) * chosen_cost
                + chosen_cost**2 / 2
            )
            self.assertLessEqual(
                abs(centers[6] - (float(sampled) + sum(discrete) - space)), chosen_width
            )
            # Check the residual sign independently of the iteration bar.
            # For the float work identity only, budget 128 epsilons for
            # dot products and 24 sequential additions, scaling before
            # subtracting final energy to avoid cancellation in the test.
            tol = 128 * np.finfo(float).eps * (abs(available) + abs(final))
            np.testing.assert_allclose(
                np.array(measured["midpoint"], float), discrete, rtol=0, atol=tol
            )
            self.assertAlmostEqual(float(measured["stopped"]), stopped, delta=tol)
            self.assertAlmostEqual(
                centers[7], stopped - float(sampled) - sum(discrete), delta=tol
            )
            return centers, independent

        # Deliberate under-solves exercise both residual-work signs.
        for iterations, sign in [(1, 1), (3, -1), (20, 1)]:
            with self.subTest(iterations=iterations):
                values, expected = run(iterations)
                for x in (values, expected):
                    self.assertTrue(np.all(x[:5] > 0))
                    np.testing.assert_array_equal(np.sign(x[5:]), [1, -1, sign])

    def test_local_observations(self):
        from solvers.coupled_encounter import UNIT, arrivals, locate
        from solvers.coupled_fields import bounds

        p = {row[0]: row[3] for row in SPEC["parameters"]} | {"grid": 6, "steps": 48}
        g = build(p)
        v0 = vortex(g, p)
        wave = Incident(g, p, v0)
        events = arrivals(g, wave, p)
        sites = []
        previous = None

        def read(step, d, v, rec):
            nonlocal previous
            totals = rec.ledger(wave.sweep(step))
            if step in events:
                limits = bounds(g, step, rec)

                def probe(env):
                    return locate(g, wave, v0, events[step], rec, env, previous, totals)

                sites.append(probe(limits))
                self.assertIsNone(probe(limits | {"corrected_velocity": Q(1)}))
                self.assertIsNone(probe(limits | {"corrected_displacement": Q(1)}))
            previous = totals

        integrate(g, wave, v0, p, output=read)
        site = sites[0]
        addr = site.address
        self.assertEqual((addr.step, addr.gas, addr.water), (34, (9, 3, 2), (9, 2, 2)))
        (
            t,
            q,
            s,
            base,
            front,
            normal,
            trace,
            start,
            h,
            dh,
            vy,
            dvy,
            e,
            de,
            w,
            dw,
            u,
            du,
            f,
            power,
            dp,
            bd,
            bv,
            *bars,
        ) = site.values
        self.assertEqual(t, Q(1517, 4195))
        self.assertGreater(q, 1)
        self.assertNotEqual(q, s)
        self.assertEqual(front, base - s * t)
        self.assertEqual(front, Q(9, g.n))
        self.assertEqual(normal, q - s)
        self.assertLessEqual(abs(normal - trace), Q(1, 2 * RAY))
        self.assertEqual(dp, abs(f) * du)
        self.assertGreater(power, dp)
        self.assertTrue(all(x > 0 for x in bars))
        self.assertEqual(bd, dh + Q(1, UNIT))
        self.assertEqual(bv, du + Q(1, UNIT))

        def cell(x, y):
            return np.ravel_multi_index((2, y, x), g.material.shape)

        def plus(axis, x, y):
            return g.ids[axis, 1, cell(x, y)]

        def omega(z):
            return g.n * (
                (z[plus(1, 10, 3)] - z[plus(1, 9, 3)])
                - (z[plus(0, 9, 4)] - z[plus(0, 9, 3)])
            )

        self.assertEqual(float(start), omega(v0 / VEL))
        alpha = t * g.tick - 34
        self.assertEqual(alpha, addr.w)
        p0, p1 = (int(wave.pressure(j)[0][2, 3, 9]) for j in (34, 35))
        load = -(p0 + alpha * (p1 - p0)) / (VEL * g.n**2)
        self.assertEqual(load, f)
        curves, *_ = reference(g, wave, v0, 35, alpha)
        for sol in curves[-1][0]:
            d, v = np.split(sol[:-4], 2)
            self.assertLess(np.max(abs(d - site.d / UNIT)), float(bd))
            self.assertLess(np.max(abs(v - site.v / UNIT)), float(bv))
            value = v[plus(0, 8, 3)]
            for center, budget, obs in (
                (h, dh, d[plus(1, 9, 2)]),
                (vy, dvy, v[plus(1, 9, 2)]),
                (e, de, g.n * (d[plus(0, 8, 3)] - d[plus(0, 7, 3)])),
                (w, dw, omega(v)),
                (u, du, value),
                (power, dp, float(load) * value),
            ):
                self.assertLess(abs(obs - float(center)), float(budget))
                self.assertGreater(abs(center), budget)
            for k, loss in enumerate(sol[-4:], 1):
                self.assertLess(float(bars[2 * k]), loss)
                self.assertGreater(float(bars[2 * k + 1]), loss)
