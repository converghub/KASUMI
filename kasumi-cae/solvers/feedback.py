"""Cylindrical gas cells driving a liquid annulus and an elastic sleeve.

The shared face Q[n-1] is determined by both the gas and the annuli. All
energies are per radian and unit axial length. Fixed-step RK4 gives a
floating-point diagnostic. The companion certificate bounds observables
of the exact finite system without a reference trajectory.
"""

import argparse
from dataclasses import asdict, dataclass, field
from itertools import pairwise
from math import fsum, isfinite, pi, sin
from pathlib import Path

from .annulus_load import Tube
from .driven import encode
from .medium import advance

END = 2.0
STEPS = 1024
INTERVALS = 32
HEATS = ("bulk", "drag", "liquid", "solid", "slip")


def _finite(x):
    return type(x) in (int, float) and isfinite(x)


def _command(amplitude, pressure):
    if pressure is None and _finite(amplitude):
        return lambda t: 1 + amplitude * sin(pi * t) ** 2 if 0 < t < 1 else 1.0
    if amplitude is not None or not callable(pressure):
        raise ValueError("有限の振幅か外圧関数のいずれか一方を指定してください")

    def value(t):
        p = pressure(t)
        if not _finite(p):
            raise ValueError("外圧関数の戻り値には有限の数値が必要です")
        return p

    return value


@dataclass(frozen=True, slots=True)
class Model:
    cells: int = 8
    kappa: float | tuple[float, ...] = 0.015
    s0: float = 0.5
    beta: float = 0.75
    tube: Tube = field(default_factory=lambda: Tube(1.0))

    interior_masses: tuple[float, ...] | None = None

    def __post_init__(self):
        if not isinstance(self.tube, Tube):
            raise TypeError("液体・固体の物性には Tube を指定してください")
        if type(self.cells) is not int or self.cells < 1:
            raise ValueError("気体セル数には正の整数を指定してください")
        if self.interior_masses is not None and (
            not isinstance(self.interior_masses, tuple)
            or len(self.interior_masses) != self.cells - 1
            or any(not _finite(m) or m <= 0 for m in self.interior_masses)
        ):
            raise ValueError("内点質量にはセル数より一つ少ない正の値の組が必要です")
        if len(self.viscosities) != self.cells or not all(
            _finite(x) and x >= 0 for x in (*self.viscosities, self.beta)
        ):
            raise ValueError("体積粘性と摩擦係数には非負の有限値が必要です")
        if not _finite(self.s0):
            raise ValueError("すべり速度には有限値が必要です")

    @property
    def viscosities(self):
        return (
            self.kappa if isinstance(self.kappa, tuple) else (self.kappa,) * self.cells
        )

    @property
    def masses(self):
        # The final face carries the exact shell inertia, no extra gas mass.
        interior = self.interior_masses
        if interior is None:
            interior = (1 / (2 * self.cells),) * (self.cells - 1)
        return interior + (0.0,)

    @property
    def axial_mass(self):
        return self.tube.solid_density * self.tube.solid_area

    def _initial(self, initial):
        n = self.cells
        if initial is None:
            Q = tuple(self.tube.reference**2 * (i + 1) / n for i in range(n))
            H = (0.0,) * n
            K = tuple(((b - a) / 2) ** 2 for a, b in pairwise((0.0, *Q)))
        else:
            Q, H, K = map(tuple, initial)
            if any(len(v) != n for v in (Q, H, K)) or not all(map(_finite, Q + H + K)):
                raise ValueError("初期値にはセル数に等しい有限値の列が3組必要です")
            if any(b <= a for a, b in pairwise((0.0, *Q))) or min(K) <= 0:
                raise ValueError("初期体積と K は正でなければなりません")
        # Q, H, K, two work integrals, reversible compression, five heats.
        return Q + H + K + (0.0,) * (3 + len(HEATS))

    def _gas(self, state):
        n = self.cells
        Q, H, K = state[:n], state[n : 2 * n], state[2 * n : 3 * n]
        V = tuple((b - a) / 2 for a, b in pairwise((0.0, *Q)))
        D = tuple(b - a for a, b in pairwise((0.0, *H)))
        if not all(map(isfinite, state)) or min(V) <= 0 or min(K) <= 0:
            raise ArithmeticError("気体セルの体積・内圧または運動が計算範囲外です")
        p = [k / v**2 for k, v in zip(K, V, strict=True)]
        P = [
            x - k * d / v for x, k, d, v in zip(p, self.viscosities, D, V, strict=True)
        ]
        if not all(map(isfinite, (*p, *P))):
            raise ArithmeticError("気体セルの圧力が有限値ではありません")
        return Q, H, K, V, D, p, P

    def _rates(self, t, state, command):
        Q, H, _, V, D, p, P = self._gas(state)
        mass, resistance, _, drag, liquid, solid = self.tube.terms(Q[-1], H[-1])
        accel = [
            H[i] ** 2 / Q[i] + Q[i] / m * (P[i] - P[i + 1])
            for i, m in enumerate(self.masses[:-1])
        ]
        external = command(t)
        accel.append((P[-1] - external - resistance) / mass)
        dK = [k * d**2 for k, d in zip(self.viscosities, D, strict=True)]
        compression = -fsum(x * d for x, d in zip(p, D, strict=True))
        bulk = fsum(x / v for x, v in zip(dK, V, strict=True))
        traction = self.beta * self.s0
        u = traction * t / self.axial_mass
        return (
            *(2 * h for h in H),
            *accel,
            *dK,
            -external * H[-1],
            traction * (u + self.s0),
            compression,
            bulk,
            drag,
            liquid,
            solid,
            traction * self.s0,
        )

    def _row(self, t, state, command, start=None):
        Q, H, K, V, _, p, P = self._gas(state)
        outer, sleeve, compression, *heats = state[3 * self.cells :]
        work = outer + sleeve
        bulk, *losses = heats
        u = self.beta * self.s0 * t / self.axial_mass
        shell = self.tube.terms(Q[-1], H[-1])[2]
        internal = fsum(k / v for k, v in zip(K, V, strict=True))
        kinetic = fsum(
            m * h**2 / (2 * q) for m, h, q in zip(self.masses, H, Q, strict=True)
        )
        mechanical = kinetic + shell + self.axial_mass * u**2 / 2
        energy = internal + mechanical
        # The energy reference subtracts the constant axial prestrain.
        # Bulk heating stays in the gas. The other four channels leave the system.
        initial = energy if start is None else start["energy"]
        gas0 = internal if start is None else start["internal"]
        mech0 = mechanical if start is None else start["mechanical"]
        residual = {
            "total": energy - initial + fsum(losses) - work,
            "internal": internal - gas0 - compression - bulk,
            "mechanical": mechanical - mech0 + compression + fsum(heats) - work,
        }
        # Positivity alone misses unstable steps, e.g. 90 cells at 1024 steps.
        # Scale each identity separately so sleeve work cannot mask gas errors.
        scales = {
            "total": max(initial, abs(energy), abs(work), fsum(losses)),
            "internal": max(gas0, abs(internal), abs(compression), bulk),
            "mechanical": max(
                initial, abs(mechanical), abs(compression), fsum(heats), abs(work)
            ),
        }
        for key, value in residual.items():
            if not isfinite(value) or abs(value) > 1e-8 * scales[key]:
                raise ArithmeticError(
                    f"時刻 {t:g} の収支 {key} が許容範囲外です（残差 {value:.4g}）。"
                    "時間分割数 steps を増やしてください"
                )
        return {
            "time": t,
            "external": command(t),
            "Q": list(Q),
            "H": list(H),
            "K": list(K),
            "p": p,
            "P": P,
            "s": self.s0,
            "u": u,
            "energy": energy,
            "internal": internal,
            "mechanical": mechanical,
            "shell": shell,
            "outerWork": outer,
            "sleeveWork": sleeve,
            "work": work,
            "compression": compression,
            "heat": dict(zip(HEATS, heats, strict=True)),
            "residual": residual,
        }

    def run(
        self, amplitude=None, steps=STEPS, *, pressure=None, initial=None, duration=END
    ):
        """Sample the state and simultaneously integrated budgets at 33 times."""
        command = _command(amplitude, pressure)
        if not _finite(duration) or duration <= 0:
            raise ValueError("計算時間は正の有限値にしてください")
        if type(steps) is not int or steps <= 0 or steps % INTERVALS:
            raise ValueError("ステップ数には 32 の正の倍数を指定してください")
        state = self._initial(initial)
        rows = [self._row(0.0, state, command)]
        dt = duration / steps
        if not dt:
            raise ValueError("計算時間に対して分割数が大きすぎます")
        for i in range(steps):
            mid = (i + 0.5) * dt
            end = (i + 1) * dt
            a = self._rates(i * dt, state, command)
            b = self._rates(mid, advance(state, dt / 2, a), command)
            c = self._rates(mid, advance(state, dt / 2, b), command)
            d = self._rates(end, advance(state, dt, c), command)
            slope = (w + 2 * (x + y) + z for w, x, y, z in zip(a, b, c, d, strict=True))
            state = advance(state, dt / 6, slope)
            if (i + 1) % (steps // INTERVALS) == 0:
                rows.append(self._row(end, state, command, rows[0]))
        return rows

    def refined(
        self,
        amplitude=None,
        steps=STEPS,
        *,
        pressure=None,
        initial=None,
        duration=END,
        tolerance=1e-7,
        doublings=6,
    ):
        """Return (steps, rows) after two accepted runs agree at all sample times.

        The mixed absolute/relative tolerance is a convergence diagnostic.
        Stage or balance failures invalidate the pair and trigger refinement.
        """
        if not _finite(tolerance) or tolerance <= 0:
            raise ValueError("許容差には正の有限値が必要です")
        if type(doublings) is not int or doublings < 1:
            raise ValueError("再分割回数には正の整数が必要です")

        def samples(rows):
            for row in rows:
                for key in ("Q", "H", "K", "p", "P"):
                    yield from row[key]
                yield from row["heat"].values()
                for key in ("compression", "energy", "outerWork", "sleeveWork"):
                    yield row[key]

        previous = None
        for _ in range(doublings + 1):
            try:
                current = self.run(
                    amplitude,
                    steps,
                    pressure=pressure,
                    initial=initial,
                    duration=duration,
                )
            except ArithmeticError:
                previous = None
            else:
                if previous is not None and all(
                    abs(a - b) <= tolerance * max(1, abs(a), abs(b))
                    for a, b in zip(samples(current), samples(previous), strict=True)
                ):
                    return steps, current
                previous = current
            steps *= 2
        raise ArithmeticError(
            f"{steps // 2} 分割までに刻み半減による一致を確認できません"
        )


def record():
    model = Model()
    return {
        **{k: v for k, v in asdict(model).items() if k != "interior_masses"},
        "masses": list(model.masses),
        "steps": STEPS,
        "end": END,
        "cases": [{"amplitude": a, "rows": model.run(a)} for a in (0.6, -0.3)],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=Path("build/feedback"))
    args = parser.parse_args()
    data = encode(record())
    args.out.mkdir(parents=True, exist_ok=True)
    (args.out / "feedback.json").write_text(data, encoding="ascii")


if __name__ == "__main__":
    main()
