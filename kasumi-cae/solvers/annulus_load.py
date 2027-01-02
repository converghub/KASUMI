"""Driven radial motion corresponding to Annulus.LoadLaws.

An input returns gas pressure plus signed outer traction at (time, q², q*q').
The gas evolution for a modified load is not part of this initial value problem.
All outputs are floating point diagnostics per radian and axial length.
"""

import itertools
from dataclasses import dataclass
from fractions import Fraction
from math import isfinite, log1p, sqrt

from scipy.integrate import solve_ivp

from .annulus import _band, _factors


@dataclass(frozen=True, slots=True)
class Tube:
    reference: float
    liquid_area: float = 1 / 8
    solid_area: float = 1 / 4
    liquid_density: float = 1.0
    solid_density: float = 3.0
    drag: float = 1 / 4
    liquid_viscosity: float = 1 / 32
    modulus: float = 2.0
    solid_viscosity: float = 1 / 16

    def __post_init__(self):
        if not all(
            isfinite(n) and n > 0
            for n in (
                self.reference,
                self.liquid_area,
                self.solid_area,
                self.liquid_density,
                self.solid_density,
                self.modulus,
            )
        ):
            raise ValueError("基準半径・面積・密度・弾性率には正の有限値が必要です")
        if not all(
            isfinite(n) and n >= 0
            for n in (self.drag, self.liquid_viscosity, self.solid_viscosity)
        ):
            raise ValueError("散逸係数には非負の有限値が必要です")

    def terms(self, Q, H):
        """Return inertia, resistance, radial energy and the three heat rates."""
        if not (isfinite(Q) and Q > 0 and isfinite(H)):
            raise ArithmeticError("半径運動を正の内径の範囲で評価できません")
        L, A = self.liquid_area, self.solid_area
        d = Q - self.reference**2
        geo = {"b": self.reference, "q": sqrt(Q), "H": H, "offset": d, "slope": 0.0}
        # The width of a very thin solid survives even when float(L+A)==L.
        bond = Fraction(L)
        outer = bond + Fraction(A)
        left = _factors(geo, 0, bond)[0]
        right = _factors(geo, bond, outer)[0]
        mass = self.liquid_density * left + self.solid_density * right
        il, a, b = _band(geo, 0, bond, self.liquid_density)
        io, _, c = _band(geo, bond, outer, self.solid_density, self.modulus)
        losses = self.drag * a, self.liquid_viscosity * b, self.solid_viscosity * c
        # Exact integral of the radial strain energy over the solid labels.
        ratio = 2 * A * d / ((self.reference**2 + 2 * L) * (Q + 2 * (L + A)))
        stored = self.modulus * d * log1p(ratio) / 4
        values = (
            mass,
            il + io + sum(losses),
            mass * H**2 / 2 + stored,
            *(H * x for x in losses),
        )
        if mass <= 0 or not all(map(isfinite, values)):
            raise ArithmeticError("半径運動の慣性または収支を評価できません")
        return values

    def evolve(self, pressure, times, *, q0, speed):
        """Integrate the prescribed smooth feedback and its work on a time grid."""
        times = tuple(map(float, times))
        if (
            len(times) < 2
            or not all(map(isfinite, times))
            or any(a >= b for a, b in itertools.pairwise(times))
        ):
            raise ValueError("出力時刻には単調増加する複数の有限値が必要です")
        if not (isfinite(q0) and q0 > 0 and isfinite(speed)):
            raise ValueError("初期内半径は正、初速度は有限値を指定してください")

        def rhs(t, state):
            Q, H = map(float, state[:2])
            mass, resistance, _, *heat = self.terms(Q, H)
            load = float(pressure(t, Q, H))
            if not isfinite(load):
                raise ValueError("合成圧力が有限値ではありません")
            return 2 * H, (load - resistance) / mass, H * load, *heat

        initial = q0**2, q0 * speed, 0, 0, 0, 0
        energy0 = self.terms(*initial[:2])[2]
        path = solve_ivp(
            rhs,
            (times[0], times[-1]),
            initial,
            t_eval=times,
            method="DOP853",
            rtol=1e-11,
            atol=1e-13,
        )
        if not path.success or len(path.t) != len(times):
            raise ArithmeticError(path.message)
        rows = []
        for t, state in zip(times, path.y.T, strict=True):
            Q, H, work, drag, liquid, solid = map(float, state)
            energy = self.terms(Q, H)[2]
            rows.append(
                {
                    "time": t,
                    "q": sqrt(Q),
                    "speed": H / sqrt(Q),
                    "energy": energy,
                    "work": work,
                    "drag": drag,
                    "liquid": liquid,
                    "solid": solid,
                    "residual": energy - energy0 + drag + liquid + solid - work,
                }
            )
        return rows
