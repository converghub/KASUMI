"""Extruded, moving column from the active elastic_echo run.

The wave model depends on one mass coordinate label_X. reference_xyz gives
the unloaded Cartesian coordinates, including twice the length per unit
mass in the gas. Each layer retains its own sliding contact vertices.

The shock cut is at the midpoint of its mass interval. Material samples are
at fixed labels, including inside a split cell. The radii cover interval
uncertainty and binary64 conversion of those samples. They exclude
interpolation between samples, surface rendering and model discrepancy.
Global heat and work are cumulative per unit area up to the selected step.
"""

import argparse
import sys
from fractions import Fraction as Q

from . import antiplane_vtk as vtk
from . import elastic_echo as echo
from . import thermal_rays as rays
from .impact_interval import I, precision
from .thermal_vtk import _Frame as _RayFrame
from .thermal_vtk import _record


def _reference(x):
    return x + max(0, x - echo.HALF)


def _display_shift(shift):
    # |shift| <= 2 over the unit slab. A shared binary lattice makes
    # both opposite corners and their unit difference exact in float64.
    # Record the displacement radius about this displayed value.
    return Q(round(shift.mid * (1 << 51)), 1 << 51)


class _Frame(_RayFrame):
    def __init__(self, n, step):
        super().__init__(n)
        self.step = step

    def observe(self, step, tube, cells, nodes, rate, column):
        if step > self.step:
            return
        # Each summand has magnitude <= 2*S. The accumulated integer
        # is bounded by 2*2048*S < 2^43, including a full-time capture.
        self.integral += tube[:, ::2] + tube[:, 1::2, ::-1]
        if step == self.step:
            self.cells, self.nodes, self.column = cells, nodes, column

    def shift(self, layer, y):
        return 2 * super().shift(layer, y)

    def pair(self, layer, y):
        speed, gap = super().pair(layer, y)
        return 2 * speed, gap


def snapshot(cells=400, *, step=None, gain="1", beta="1", wave=echo.DEFAULT_WAVE):
    """Return an ASCII VTK file at t=step/cells (default t=1)."""
    rays._validate_observation(cells, None, None)
    if step is None:
        step = cells
    if type(step) is not int or not 1 <= step <= cells:
        raise ValueError("表示ステップは1以上、格子数以下の整数で指定してください。")
    with precision(256):
        frame = _Frame(cells, step)
        run = echo.solve(cells, gain=gain, beta=beta, wave=wave, capture=frame.observe)
        return _mesh(frame, run)


def _mesh(frame, run):
    n = frame.n
    t = Q(frame.step, n)
    active = run["active"]
    reading = active["frames"][frame.step]
    front = rays._interval(reading["front"])
    shock = I(_reference(front.lo), _reference(front.hi))
    info = {"cells_per_layer": n, "step": frame.step}
    _record(info, "gain", I(Q(active["gain"])))
    _record(info, "beta", I(Q(run["beta"])))
    for key in ("time", "thermal", "spent", "front"):
        _record(info, key, rays._interval(reading[key]))
    for key, box in reading["heat"].items():
        _record(info, key, rays._interval(box))
    _record(info, "front_x", shock, center=_reference(front.mid))
    rate = (1 + Q(run["beta"]) * rays._interval(reading["thermal"])) / 32
    _record(info, "rate", rate)
    faces = {
        -echo.HALF: "left",
        -echo.LAG: "driver",
        0: "contact",
        echo.HALF: "surface",
    }

    points, labels, connectivity, samples = [], [], [], []
    for layer in (vtk.SOLID, vtk.WATER, vtk.GAS):
        i = layer - 1
        right = 1 - i * echo.HALF
        cuts = {right - Q(j, 2 * n) for j in range(n + 1)}
        if right - echo.HALF < front.mid < right:
            cuts.add(front.mid)
        previous = None
        for x in sorted(cuts):
            y = 2 * (right - x)
            shift = frame.shift(i, y)
            pos = frame.column.fields(t, x)[0]
            # Anchor the display cut to the intact material, even if the
            # two sides of its enclosure straddle a nearby mesh plane.
            if x >= front.mid:
                center = _reference(x)
            else:
                center = min(pos.mid, _reference(front.mid) - Q(5, 8) * (front.mid - x))
            if x in faces:
                name = faces[x]
                _record(info, name + "_x", rays._interval(reading[name]), center=center)
            vertex = len(points)
            cross_center = _display_shift(shift)
            for a, b in vtk.CORNERS:
                points.append((center, a + cross_center, b))
                labels.append((_reference(x), a, b))
            if previous is not None:
                left, left_pos, left_center, left_shift = previous
                if float(left_center) >= float(center):
                    raise ArithmeticError("表示精度で格子面を分離できません。")
                connectivity.append(tuple(range(vertex - 4, vertex + 4)))
                mid = (left + x) / 2
                position, speed, pressure = frame.column.fields(t, mid)
                section = 2 * (right - mid)
                cross, gap = frame.pair(i, section)
                row = {"material": layer, "label_X": mid}
                _record(row, "position_left", left_pos, center=left_center)
                _record(row, "position_right", pos, center=center)
                _record(
                    row, "shift_left", left_shift, center=_display_shift(left_shift)
                )
                _record(row, "shift_right", shift, center=cross_center)
                _record(row, "displacement_x", position - _reference(mid))
                _record(row, "displacement_y", frame.shift(i, section))
                vx = _record(row, "velocity_x", speed)
                vy = _record(row, "velocity_y", cross)
                row["velocity"] = (vx, vy, 0)
                _record(row, "pressure", pressure)
                # dy = -2 dx, with x the mass coordinate.
                _record(row, "relaxation_per_mass", 2 * rate * gap**2)
                samples.append(row)
            previous = x, pos, center, shift

    text = vtk._render(info, points, labels, connectivity, samples)
    version, _, body = text.split("\n", 2)
    title = "KASUMI elastic column | midpoint samples | cumulative heat per unit area"
    return f"{version}\n{title}\n{body}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cells", type=int, default=400)
    parser.add_argument("--step", type=int)
    parser.add_argument("--wave", default=echo.DEFAULT_WAVE)
    parser.add_argument("--gain", default="1")
    parser.add_argument("--beta", default="1")
    args = parser.parse_args()
    try:
        sys.stdout.write(snapshot(**vars(args)))
    except (ValueError, ArithmeticError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
