"""Direct thermal experiment at t=1/16, with separate sliding traces.

Extrude the three layers across two unit reference directions. Axial
geometry uses the midpoint branch for display. The shear solution supplies
the actual characteristic cells, end nodes and time slabs. In particular,
the geometry integrates velocity from every slab up to the snapshot.
"""

import argparse
import sys
from fractions import Fraction as Q

import numpy as np

from . import antiplane_vtk as vtk
from . import release
from . import thermal_rays as rays
from .impact_interval import I, precision

TIME = Q(1, 16)


def _record(row, key, box):
    """The radius includes conversion of the central value to binary64."""
    value = float(box.mid)
    row[key] = value
    row[key + "_radius"] = vtk._upper(max(Q(value) - box.lo, box.hi - Q(value)))
    return value


class _Frame:
    def __init__(self, n):
        self.n = n
        # Each summand has magnitude <=2*S. Even 128 steps fit in int64.
        self.integral = np.zeros((2, 3, n), dtype=np.int64)

    def observe(self, step, tube, cells, nodes, rate):
        if step * 16 > self.n:
            return
        self.integral += tube[:, ::2] + tube[:, 1::2, ::-1]
        if step * 16 == self.n:
            self.cells, self.nodes = cells, nodes
            self.rate = rays._unpack(rate)

    def shift(self, layer, y):
        # Intersect the histories of the two adjacent closed cells at a
        # shared vertex. Never cross between the two sides of a contact.
        j = min(int(y * self.n), self.n - 1)
        box = rays._unpack(self.integral[:, layer, j])
        if j and y * self.n == j:
            near = rays._unpack(self.integral[:, layer, j - 1])
            box = I(max(box.lo, near.lo), min(box.hi, near.hi))
        return box / (2 * self.n)

    def pair(self, layer, y):
        if y * self.n == int(y * self.n):
            states, count = self.nodes, self.n
        else:
            states, count = self.cells, self.n - 1
        j = int(y * self.n)
        a = rays._unpack(states[:, 2 * layer, j])
        c = rays._unpack(states[:, 2 * layer + 1, count - j])
        return (a + c) / 2, c - a


def snapshot(cells=400):
    if type(cells) is not int or not 16 <= cells <= 2048 or cells % 16:
        raise ValueError(
            "時刻1/16を節点に置くため、16〜2048の16の倍数を指定してください。"
        )
    with precision(256):
        frame = _Frame(cells)
        axial = rays._axial()
        report = rays._solve(cells, axial, None, None, capture=frame.observe)
        return _mesh(frame, axial, report, release.solve()["direct"])


def _mesh(frame, axial, report, branch):
    waves = branch["waves"]
    water = TIME * axial.front.mid
    solid = TIME * vtk._mid(waves["release"]["speed"])
    contact = rays._interval(branch["interface_displacement"])
    p0 = release._pressure(release.J0)

    def normal(x):
        if x <= water:
            return I(1), I(0), I(1)
        if x >= solid:
            return release.J0, release.U0, p0
        stretch = axial.stretch if x < 0 else rays._interval(branch["z"])
        return stretch, contact, axial.pressure

    def axis(x):
        j, u, _ = normal(x)
        return j.mid * x + TIME * u.mid

    info = {
        "time": TIME,
        "cells_per_layer": frame.n,
        "surface_x": vtk.SURFACE,
        "water_shock_x": water,
        "slip_x": axis(Q(0)),
        "solid_front_x": axis(solid),
    }
    for side in ("upstream", "downstream"):
        for mode, name in (("hot", "omega_"), ("hot_minus_frozen", "omega_change_")):
            _record(info, name + side, rays._interval(report["curl"][mode][side]))
    for key, box in report["hot"]["heat"].items():
        _record(info, "t1_" + key, rays._interval(box))
        _record(info, "t1_change_" + key, rays._interval(report["heat_change"][key]))
    _record(info, "t1_residual", rays._interval(report["hot"]["balance"]))
    _record(
        info, "gas_water_power", (frame.pair(0, Q(1))[0] - frame.pair(1, Q(0))[0]) ** 2
    )
    _record(
        info,
        "water_solid_power",
        axial.pressure * (frame.pair(1, Q(1))[0] - frame.pair(2, Q(0))[0]) ** 2,
    )
    _record(info, "water_shock_power", axial.water)
    _record(info, "solid_front_power", axial.solid)

    points, labels, connectivity, samples = [], [], [], []
    for layer, (start, length) in enumerate(
        ((Q(-5, 2), Q(2)), (vtk.SURFACE, Q(1, 2)), (Q(0), Q(1)))
    ):
        cuts = {start + length * Q(i, frame.n) for i in range(frame.n + 1)}
        cuts.update(x for x in (water, solid) if start < x < start + length)
        # A new set of vertices for each layer retains both traces.
        previous = None
        for x in sorted(cuts):
            y = (x - start) / length
            offset = frame.shift(layer, y)
            vertex = len(points)
            for a, b in vtk.CORNERS:
                points.append((axis(x), a + offset.mid, b))
                labels.append((x, a, b))
            if previous is not None:
                if float(axis(previous)) >= float(axis(x)):
                    raise ArithmeticError("表示精度で前線と格子面を分離できません。")
                connectivity.append(tuple(range(vertex - 4, vertex + 4)))
                mid = (x + previous) / 2
                left = (previous - start) / length
                j, u, p = normal(mid)
                speed, stress = frame.pair(layer, (left + y) / 2)
                row = {
                    "material": layer + 1,
                    "label_X": mid,
                    "stretch": j.mid,
                    "pressure": p.mid,
                }
                v = _record(row, "velocity_y", speed)
                row["velocity"] = (u.mid, v, 0)
                _record(row, "shear_stress", stress)
                _record(row, "relaxation_density", frame.rate * stress**2 / length)
                _record(row, "shift_left", frame.shift(layer, left))
                _record(row, "shift_right", offset)
                # A secant over this display cell. The actual one-sided
                # derivatives are separate field data, recovered from B.
                diff = frame.pair(layer, y)[0] - frame.pair(layer, left)[0]
                _record(row, "vorticity_z_secant", diff / (axis(x) - axis(previous)))
                samples.append(row)
            previous = x
    return vtk._render(info, points, labels, connectivity, samples)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cells", type=int, default=400)
    args = parser.parse_args()
    try:
        sys.stdout.write(snapshot(args.cells))
    except (ValueError, ArithmeticError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
