"""Direct thin-layer wave before surface impact, as an ASCII 3D VTK file.

Each display cell spans a unit square in the two homogeneous directions.
Coordinates are deformed corner samples, cell fields are material midpoint
samples. The Hermite grid for the pulse is independent of this display grid.
Interpolation radii refer to those samples at fixed normal solution. They
exclude geometry chords, interval midpoints and rendering roundoff. The
solver's JSON retains the enclosures. Rates are per reference volume, or
per reference area for moving shocks and slip in the global FIELD arrays.
The t1 totals cover the entire problem, including waves outside this view.
"""

import argparse
import itertools
import math
import sys
from fractions import Fraction as Q

from . import antiplane, release
from .cubic_flux import rational

GAS, WATER, SOLID = 1, 2, 3
SURFACE = Q(-1, 2)
CORNERS = ((0, 0), (1, 0), (1, 1), (0, 1))


def _mid(pair):
    return (Q(pair[0]) + Q(pair[1])) / 2


def _upper(x):
    """Round a nonnegative rational radius up to a binary64 value."""
    v = float(x)
    return math.nextafter(v, math.inf) if v < x else v


def _shifts(cells, time, transmission):
    """Exact primitives of f(q) and q f(q) on each Hermite cell."""

    def integrate(a, b):
        # Cubic Bernstein coefficients on a subinterval of a single cell.
        h = b - a
        v, d = antiplane._jet(a, cells)
        w, e = antiplane._jet(b, cells)
        c = (v, v + h * d / 3, w - h * e / 3, w)
        mass = h * sum(c) / 4
        moment = a * mass + h**2 * sum(i * u for i, u in enumerate(c, 1)) / 20
        return mass, moment

    prefix = [(Q(0), Q(0))]
    for i in range(cells):
        m, p = integrate(Q(i, cells), Q(i + 1, cells))
        prefix.append((prefix[-1][0] + m, prefix[-1][1] + p))

    def primitive(q):
        if q <= 0:
            return prefix[0]
        if q >= 1:
            return prefix[-1]
        i = int(q * cells)
        a = Q(i, cells)
        if a == q:
            return prefix[i]
        m, p = integrate(a, q)
        return prefix[i][0] + m, prefix[i][1] + p

    def travel(a, sign):
        # q = a + sign*s. Integrate (1 - s/2) f(q) from s=0 to s=time.
        m, p = primitive(a)
        n, r = primitive(a + sign * time)
        return (sign + a / 2) * (n - m) - (r - p) / 2

    def displacement(label, material):
        if material == GAS:
            return Q(0)
        if material == SOLID:
            return transmission * travel(-label, 1)
        a = -4 * label
        return travel(a, 1) + travel(a, -1) + (1 - 2 * transmission) * travel(-a, 1)

    return displacement


def _render(metadata, points, reference, cells, samples):
    lines = [
        "# vtk DataFile Version 3.0",
        "KASUMI direct thin layer | midpoint samples | t1 totals per reference area",
        "ASCII",
        "DATASET UNSTRUCTURED_GRID",
    ]

    def vectors(header, rows):
        lines.append(header)
        lines.extend(" ".join(str(float(x)) for x in row) for row in rows)

    vectors(f"POINTS {len(points)} double", points)
    count = len(cells)
    lines.append(f"CELLS {count} {count * 9}")
    lines.extend("8 " + " ".join(map(str, indices)) for indices in cells)
    lines.append(f"CELL_TYPES {count}")
    lines.extend(["12"] * count)  # VTK_HEXAHEDRON
    lines.append(f"FIELD FieldData {len(metadata)}")
    for key, value in metadata.items():
        lines.extend((f"{key} 1 1 double", repr(float(value))))

    lines.append(f"POINT_DATA {len(points)}")
    vectors("VECTORS reference_xyz double", reference)
    lines.append(f"CELL_DATA {count}")
    vectors("VECTORS velocity double", (s["velocity"] for s in samples))
    for key in samples[0]:
        if key == "velocity":
            continue
        cast = int if key == "material" else float
        kind = "int" if cast is int else "double"
        lines.extend((f"SCALARS {key} {kind} 1", "LOOKUP_TABLE default"))
        lines.extend(str(cast(s[key])) for s in samples)
    return "\n".join(lines) + "\n"


def snapshot(cells=128, time="1/16"):
    """Return a legacy VTK snapshot for 0 < time <= 1/2."""
    t = rational(time)
    if not 0 < t <= Q(1, 2):
        raise ValueError("表示時刻は0より大きく1/2以下で指定してください。")
    report = antiplane.solve(cells, grid_only=True)
    direct = report["direct"]
    branch = release.solve()["direct"]
    waves = branch["waves"]
    water = t * _mid(waves["water"]["speed"])
    solid = t * _mid(waves["release"]["speed"])
    contact = _mid(branch["interface_displacement"])
    p = _mid(branch["pressure"])
    T = antiplane._box(direct["T"])
    shift = _shifts(cells, t, T.mid)
    errors = antiplane._error(cells)
    state = (release.J0.mid, release.U0.mid, release._pressure(release.J0).mid)
    fw, fs = branch["water_stretch"], branch["z"]

    def normal(x):
        # Return J, u, p and a lower bound on J for gradient radii.
        if x <= water:
            return Q(1), Q(0), Q(1), Q(1)
        if x >= solid:
            return *state, state[0]
        j = fw if x < 0 else fs
        return _mid(j), contact, p, Q(j[0])

    def sample(x, material):
        j, u, pressure, lower = normal(x)
        v = stress = grad = drag = relax = Q(0)
        ev = es = ew = er = Q(0)
        if material != GAS:
            field = antiplane._field(t, x, T, cells)[0]
            v, stress, grad = (
                _mid(field[k]) for k in ("velocity", "stress", "velocity_X")
            )
            name, rho, modulus, constant = (
                ("fluid", 4, Q(1, 4), 32)
                if material == WATER
                else ("solid", 2, Q(2), 4)
            )
            drag = rho * v**2 / (2 - t)
            relax = stress**2 / (modulus * (2 - t))
            ev = errors[name + "_velocity"]
            es = errors[name + "_stress"]
            ew = errors[name + "_velocity_X"] / lower
            er = constant * errors["pulse"]
        return {
            "material": material,
            "label_X": x,
            "velocity": (u, v, 0),
            "stretch": j,
            "pressure": pressure,
            "shear_stress": stress,
            "vorticity_z": grad / j,
            "drag_rate": drag,
            "fluid_relax_rate": relax if material == WATER else 0,
            "solid_relax_rate": relax if material == SOLID else 0,
            "velocity_y_interp_upper": _upper(ev),
            "stress_interp_upper": _upper(es),
            "vorticity_interp_upper": _upper(ew),
            "each_volume_rate_interp_upper": _upper(er),
        }

    # Insert moving discontinuities into a fixed display grid. Duplicate the
    # contact plane so the two different tangential displacements survive.
    cuts = {Q(i, 128) for i in range(-96, 65)}
    cuts.add(water)
    if solid < Q(1, 2):
        cuts.add(solid)
    cuts = sorted(cuts)
    points, reference, connectivity, samples = [], [], [], []

    def plane(x, material):
        j, u, _, _ = normal(x)
        y = shift(x, material)
        first = len(points)
        for a, b in CORNERS:
            reference.append((x, a, b))
            points.append((j * x + u * t, a + y, b))
        return tuple(range(first, first + 4))

    left = plane(cuts[0], GAS)
    for a, b in itertools.pairwise(cuts):
        x = (a + b) / 2
        material = GAS if x < SURFACE else WATER if x < 0 else SOLID
        if a == 0:
            left = plane(a, SOLID)
        right = plane(b, material)
        if not float(points[left[0]][0]) < float(points[right[0]][0]):
            raise ValueError("表示精度で前線と格子面を分離できません。")
        connectivity.append(left + right)
        samples.append(sample(x, material))
        left = right

    slip = (1 - t / 2) * (2 - 3 * T.mid) * antiplane._jet(t, cells)[0]
    metadata = {
        "time": t,
        "pulse_cells": cells,
        "surface_x": SURFACE,
        "water_shock_x": water,
        "solid_front_x": state[0] * solid + state[1] * t,
        "slip_x": contact * t,
        "water_shock_rate": _mid(waves["water"]["loss_rate"]),
        "solid_front_rate": _mid(waves["release"]["loss_rate"]),
        "slip_rate": p * slip**2,
        "slip_rate_interp_upper": _upper(errors["slip"]),
    }
    for key in antiplane.CHANNELS:
        metadata["t1_" + key] = _mid(direct["grid"]["heat"][key])
        metadata["t1_" + key + "_interp_upper"] = _upper(
            Q(report["error_bounds"][str(cells)][key])
        )
    return _render(metadata, points, reference, connectivity, samples)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cells", type=int, default=128, help="初期パルスの補間格子数")
    parser.add_argument("--time", default="1/16", help="表示時刻（0より大きく1/2以下）")
    args = parser.parse_args()
    try:
        result = snapshot(args.cells, args.time)
    except (ArithmeticError, ValueError) as exc:
        parser.error(str(exc))
    sys.stdout.write(result)


if __name__ == "__main__":
    main()
