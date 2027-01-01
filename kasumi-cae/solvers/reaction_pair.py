"""Lower bounds for a shear intervention, at one common discrete state.

Each candidate is checked against its own nonlinear equation. No solve is
performed on replay. The comparison fixes displacement, velocity and the
sampled damping, not the elastic energy stored at the start of the step.
"""

from fractions import Fraction as Q

import numpy as np

from .coupled_bounds import outward
from .coupled_grid import GAS, INTERNAL, SOLID, VEL, WATER
from .coupled_rotation import observe as rotation
from .reaction_cert import _shock_endpoint, enclose
from .reaction_grid import CHANNELS, SCALE, assemble


def _same(a, b, keys):
    for key in keys:
        left, right = getattr(a, key), getattr(b, key)
        if getattr(left, "dtype", None) != getattr(
            right, "dtype", None
        ) or not np.array_equal(left, right):
            raise ValueError(f"intervention changed {key}")


def _validate(a, b, edges_only=False):
    g = a.grid
    _same(
        g, b.grid, ("n", "tick", "material", "left", "right", "axis", "ids", "surface")
    )
    _same(
        a,
        b,
        (
            "ports",
            "mass2",
            "kind",
            "area",
            "wind",
            "damping0",
            "dscale",
            "gain",
            "initial",
        ),
    )
    for key in ("B", "share"):
        _same(getattr(a, key), getattr(b, key), ("shape", "indptr", "indices", "data"))

    # The first block is bulk compression, including the solid bulk rows.
    rows = np.arange(a.B.shape[0])
    elastic = (a.kind == INTERNAL) & (rows >= (4 if edges_only else 1) * g.cells)
    if (
        not elastic.any()
        or not (a.k16[elastic] > 0).any()
        or b.k16[elastic].any()
        or not np.array_equal(a.k16[~elastic], b.k16[~elastic])
        or not np.array_equal(a.cubic, elastic & (rows >= 4 * g.cells) & (a.k16 > 0))
        or b.cubic.any()
    ):
        raise ValueError("expected positive solid shear versus zero shear only")

    # The last rows must be independent receiver speeds z_i = -w_i.
    count = a.ports.size
    faces = np.arange(g.mass2.size, a.B.shape[1])
    if (
        not count
        or count != faces.size
        or not np.all(np.diff(a.B.indptr[-count - 1 :]) == 1)
        or not np.array_equal(a.B.indices[-count:], faces)
        or not np.all(a.B.data[-count:] == -1)
        or not np.all(a.area[-count:] == g.n)
        or a.area[:-count].any()
    ):
        raise ValueError("invalid port orientation or area")
    return faces


def _gap(lo, hi, lo0, hi0):
    return max(Q(0), lo - hi0, lo0 - hi)


def _flux(r, upper):
    # Evaluate shock heat per unit area at an exact rational endpoint.
    # Keep an extra 80 binary places even if its denominator is small.
    G = r.denominator << 80
    return Q(_shock_endpoint(r.numerator << 80, G, 1, 1, upper=upper), G**2)


def _gas_curl(g, signed, error, scale=SCALE):
    """One signed curl component at the updated velocity, before taking abs.

    A full gas 3 x 3 patch ensures that every sampled face is interior to
    the gas. Centre averaging and centred differences give eight terms of
    magnitude n/4. Updating velocity doubles every midpoint difference.
    """
    gas = g.material == GAS
    cells = np.arange(g.cells).reshape(gas.shape)
    stride = (1, 2 * g.n, 2 * g.n**2)
    delta = np.asarray(signed, dtype=object)
    best = -1
    cell = axis = None

    def term(centres, direction, component):
        plus = g.ids[component, :, centres + stride[direction]]
        minus = g.ids[component, :, centres - stride[direction]]
        return delta[plus].sum(axis=1) - delta[minus].sum(axis=1)

    for k, (i, j) in enumerate(((1, 2), (2, 0), (0, 1))):
        dims = (2 - i, 2 - j)
        windows = np.lib.stride_tricks.sliding_window_view(gas, (3, 3), axis=dims)
        inside = tuple(slice(1, -1) if dim in dims else slice(None) for dim in range(3))
        centres = cells[inside][windows.all(axis=(-2, -1))]
        if not centres.size:
            continue

        raw = np.abs(term(centres, i, j) - term(centres, j, i))
        index = raw.argmax()
        if raw[index] > best:
            best, cell, axis = int(raw[index]), int(centres[index]), k
    bound = max(Q(0), Q(g.n * best, 2 * scale) - 4 * g.n * error)
    return {"cell": cell, "axis": axis, "lower": outward(bound, False)}


def _rotation(a, v, w, w0, radius, radius0, scale=SCALE):
    """Use the preassigned gas vertex to distinguish rotation from simple shear."""
    initial = a.initial // (SCALE // VEL)

    def endpoint(mid, error):
        updated = [2 * u - i for u, i in zip(mid.tolist(), v.tolist(), strict=True)]
        obs = rotation(a.grid, initial, updated, scale, 2 * error)
        band = obs.arrival
        return obs, (band.center - band.radius, band.center + band.radius)

    obs, full = endpoint(w, radius)
    _, off = endpoint(w0, radius0)

    def interval(bounds):
        return [outward(bounds[0], False), outward(bounds[1])]

    return {
        "vertex": list(obs.vertex),
        "gas": obs.gas,
        "elastic": interval(full),
        "zero_mu": interval(off),
        "lower": outward(_gap(*full, *off), False) if obs.gas else 0.0,
    }


def assess(a, b, x, v, dnum, w, w0, *, scale=SCALE, edges_only=False):
    """Compare shear-on and shear-off steps with the same x, v and damping.

    Face indices are zero-based. Each group uses the largest observed
    midpoint separation. All reported differences bound absolute differences
    from below. Zero includes inconclusive intervals and empty groups.
    Heat rates include the cell volume, without the step duration.
    """
    g = a.grid
    ports = _validate(a, b, edges_only)
    # x, v, w and w0 share the refined scale. The recorded wind and
    # vortex retain their original lattice to preserve the same problem.
    if type(scale) is not int or scale < SCALE or scale % SCALE:
        raise ValueError("comparison scale must be a multiple of the base scale")
    ratio = scale // SCALE

    def check(s, mid):
        return enclose(
            s.B,
            s.mass2,
            s.k16,
            s.cubic,
            dnum,
            s.dscale,
            s.area,
            s.wind if ratio == 1 else s.wind.astype(object) * ratio,
            g.n,
            g.tick,
            scale,
            x,
            v,
            mid,
            kind=s.kind,
            wide=ratio != 1,
        )

    full, off = check(a, w), check(b, w0)
    radius, radius0 = full["radius"], off["radius"]
    # Convert before subtraction so even opposite int64 extremes are safe.
    signed = [i - j for i, j in zip(w.tolist(), w0.tolist(), strict=True)]
    delta = [abs(i) for i in signed]

    def observe(indices):
        i = max(map(int, indices), key=delta.__getitem__, default=None)
        gap = Q(0) if i is None else max(Q(0), Q(delta[i], scale) - radius - radius0)
        return {
            "index": i,
            "midpoint": outward(gap, False),
            "velocity": outward(2 * gap, False),
            "displacement": outward(gap / g.tick, False),
            "acceleration": outward(2 * g.tick * gap, False),
        }

    mat = g.material.ravel()
    faces = {
        name: observe(np.flatnonzero((mat[g.left] == phase) & (mat[g.right] == phase)))
        for name, phase in (("gas", GAS), ("water", WATER), ("solid", SOLID))
    }
    faces["surface"] = observe(g.surface)
    port = faces["port"] = observe(ports)
    i = port["index"]
    wind = int(a.wind[-ports.size :][i - g.mass2.size])
    r = Q(wind * ratio + int(w[i]), scale)
    r0 = Q(wind * ratio + int(w0[i]), scale)
    compressive = r > radius and r0 > radius0
    # In compression push(r) = M(r)*r with M increasing and M >= 1.
    port["compressive"] = compressive
    port["pressure_jump"] = port["midpoint"] if compressive else 0.0
    port["shock_flux"] = outward(
        _gap(
            _flux(r - radius, False),
            _flux(r + radius, True),
            _flux(r0 - radius0, False),
            _flux(r0 + radius0, True),
        ),
        False,
    )
    rotation_check = _rotation(a, v, w, w0, radius, radius0, scale)
    if edges_only:
        rotation_check["zero_edges"] = rotation_check.pop("zero_mu")
    return {
        "radius_upper": [outward(radius), outward(radius0)],
        "faces": faces,
        "gas_curl": _gas_curl(g, signed, radius + radius0, scale),
        "rotation": rotation_check,
        "heat_rate": {
            k: outward(
                g.volume
                * _gap(
                    full["heat_lo"][j],
                    full["heat_hi"][j],
                    off["heat_lo"][j],
                    off["heat_hi"][j],
                ),
                False,
            )
            for j, k in enumerate(CHANNELS)
        },
    }


def replay(p, gain, filename):
    """Rebuild the stencils and check both candidates without rerunning Newton."""
    with np.load(filename, allow_pickle=False) as data:
        if sorted(data.files) != ["thermal", "v", "w", "w0", "x"]:
            raise ValueError("expected exactly x, v, thermal, w and w0")
        thermal = data["thermal"]
        if thermal.dtype != np.float64:
            raise ValueError("thermal must be a float64 array")
        a = assemble(p, gain=gain)
        b = assemble(p | {"modulus": 0}, gain=gain, material=a.grid.material)
        return assess(
            a, b, data["x"], data["v"], a.damping(thermal), data["w"], data["w0"]
        )
