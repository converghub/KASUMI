"""Field samples, boundary tessellation and native P2 output for post-processing."""

from __future__ import annotations

import base64
from itertools import combinations
from pathlib import Path

import numpy as np

from .simplex import basis


def raster(g, extents, ny=None):
    """Map a regular display grid back to original curved simplices.

    Enumerate candidates by the convex hull of each quadratic Bezier
    patch. Never extrapolate through a hole. Newton failures leave gaps.
    """
    d = g.d
    size = ny or (133 if d == 2 else 37)
    count = np.maximum(
        3,
        np.minimum(
            (800 if d == 2 else 220), np.rint((size - 1) * extents).astype(int) + 1
        ),
    )
    step = extents / (count - 1)
    axes = [np.linspace(0, m, c) for m, c in zip(extents, count)]
    n = np.prod(count)
    owner = np.full(n, -1, dtype=np.int32)
    L = np.zeros((n, d + 1))
    left, right = np.array(list(combinations(range(d + 1), 2))).T
    mid = 0.5 * (g.coords[:, left] + g.coords[:, right])
    bezier = np.concatenate(
        (g.coords[:, : d + 1], 2 * g.coords[:, d + 1 :] - mid), axis=1
    )
    curved = np.max(abs(g.coords[:, d + 1 :] - mid), axis=(1, 2)) > 1.0e-14
    lo = np.maximum(0, np.ceil(bezier.min(axis=1) / step - 1.0e-7).astype(int))
    hi = np.minimum(count - 1, np.floor(bezier.max(axis=1) / step + 1.0e-7).astype(int))
    spans = np.maximum(0, hi - lo + 1)
    offsets = np.r_[0, np.cumsum(np.prod(spans, axis=1))]
    if offsets[-1] > 45000000:
        raise ValueError("画像の補間候補が多すぎます。アスペクト比を見直してください。")
    inv = np.linalg.inv((g.coords[:, 1 : d + 1] - g.coords[:, :1]).transpose(0, 2, 1))
    for start in range(0, int(offsets[-1]), 100000):
        order = np.arange(start, min(start + 100000, offsets[-1]))
        cells = np.searchsorted(offsets, order, side="right") - 1
        within = order - offsets[cells]
        ij = []
        for j in range(d):
            within, r = np.divmod(within, spans[cells, j])
            ij.append(r + lo[cells, j])
        flat = np.ravel_multi_index(tuple(ij[::-1]), tuple(count[::-1]))
        ids = owner[flat] < 0
        flat, cells = flat[ids], cells[ids]
        pt = np.column_stack(ij)[ids] * step
        xi = np.einsum("kab,kb->ka", inv[cells], pt - g.coords[cells, 0])
        close = np.ones(len(cells), dtype=bool)
        active = np.flatnonzero(curved[cells])
        close[active] = False
        for _ in range(10):
            if not len(active):
                break
            xx = xi[active]
            l = np.column_stack((1 - xx.sum(axis=1), xx))
            phi, df = basis(l)
            points = g.coords[cells[active]]
            diff = pt[active] - np.einsum("ki,kia->ka", phi, points)
            ok = np.max(abs(diff), axis=1) < 2.0e-12
            close[active[ok]] = True
            idx = np.flatnonzero((~ok) & (np.max(abs(xx), axis=1) < 8))
            J = points[idx].transpose(0, 2, 1) @ df[idx]
            good = np.flatnonzero(abs(np.linalg.det(J)) > 1.0e-16)
            active = active[idx[good]]
            xi[active] += np.linalg.solve(J[good], diff[idx[good], :, None])[:, :, 0]
        lam = np.column_stack((1 - xi.sum(axis=1), xi))
        good = close & (lam.min(axis=1) >= -5.0e-10)
        selected = flat[good]
        owner[selected] = cells[good]
        L[selected] = lam[good]
    return axes, owner, L


def regular(flow, geom, p, thermal=None):
    g = flow.g
    axes, owner, lam = raster(g, geom.extents)
    valid = owner >= 0
    indices = np.flatnonzero(valid)
    shape = tuple(len(x) for x in reversed(axes))
    factor = p["rho"] * p["speed"] ** 2
    params = [
        ["speed", "速さ", "m/s"],
        ["pressure", "静圧", "Pa"],
        ["vorticity", "渦度 z" if g.d == 2 else "渦度の大きさ", "1/s"],
        [
            "dissipation",
            "粘性散逸密度（熱源から除外）"
            if thermal and p["viscous"] == "off"
            else "粘性発熱密度",
            "W/m³",
        ],
    ]
    for axis in "xyz"[: g.d]:
        params.append(["u" + axis, "速度 " + axis, "m/s"])
    if thermal:
        params.append(["temperature", "温度", "K"])
    values = {name: np.full(len(owner), np.nan) for name, _, _ in params}
    for start in range(0, len(indices), 18000):
        sel = indices[start : start + 18000]
        phi, df = basis(lam[sel])
        m = owner[sel]
        nodes = g.nodes[m]
        u = np.einsum("ki,kia->ka", phi, flow.u[nodes]) * p["speed"]
        J = g.coords[m].transpose(0, 2, 1) @ df
        grad = flow.u[nodes].transpose(0, 2, 1) @ df @ np.linalg.inv(J)
        grad *= p["speed"] / p["height"]
        sk = grad - grad.transpose(0, 2, 1)
        sym = grad + grad.transpose(0, 2, 1)
        values["dissipation"][sel] = (
            0.5 * p["rho"] * p["nu"] * np.sum(sym**2, axis=(1, 2))
        )
        values["vorticity"][sel] = (
            sk[:, 1, 0] if g.d == 2 else np.sqrt(0.5 * np.sum(sk**2, axis=(1, 2)))
        )
        values["speed"][sel] = np.linalg.norm(u, axis=1)
        values["pressure"][sel] = factor * np.sum(
            flow.p[g.pnodes[m]] * lam[sel], axis=1
        )
        for j, axis in enumerate("xyz"[: g.d]):
            values["u" + axis][sel] = u[:, j]
        if thermal:
            values["temperature"][sel] = np.sum(phi * thermal.T[nodes], axis=1)
    fields = {k: v.reshape(shape) for k, v in values.items()}
    fields.update({k: t * p["height"] for k, t in zip("xyz", axes)})
    return params, fields


def volume_file(folder, flow, p, thermal=None):
    """VTK quadratic triangles/tetrahedra with continuous nodal fields."""
    g = flow.g
    d = g.d
    points = np.zeros((g.n, 3))
    points[:, :d] = g.points * p["height"]
    velocity = np.zeros_like(points)
    velocity[:, :d] = flow.u * p["speed"]
    corner = flow.p[g.pnodes]
    i, j = np.array(list(combinations(range(d + 1), 2))).T
    pressure = np.zeros(g.n)
    pressure[g.nodes] = (
        np.hstack((corner, 0.5 * (corner[:, i] + corner[:, j])))
        * p["rho"]
        * p["speed"] ** 2
    )
    order = [0, 1, 2, 3, 5, 4] if d == 2 else [0, 1, 2, 3, 4, 7, 5, 6, 8, 9]
    # The solver accepts either orientation. VTK requires consistently
    # positive tetrahedra. Recheck the actual exported SI binary64 points
    # and move mid-edge nodes with the swapped vertices.
    from .orientation import certify

    lower, upper, positive = certify(
        points[:, :d], g.nodes, basis(np.eye(d + 1))[1], orientations=True
    )
    cells = g.nodes[:, order].copy()
    permutation = [0, 2, 1, 5, 4, 3] if d == 2 else [0, 2, 1, 3, 6, 5, 4, 7, 9, 8]
    cells[~positive] = cells[~positive][:, permutation]
    with (Path(folder) / "flow.vtu").open("w") as out:

        def add(name, array, dtype="<f8", components=1):
            arr = np.ascontiguousarray(array, dtype=dtype)
            packet = np.array([arr.nbytes], dtype="<u4").tobytes() + arr.tobytes()
            kind = {"<f8": "Float64", "<i4": "Int32", "u1": "UInt8"}[dtype]
            out.write(
                f'<DataArray Name="{name}" NumberOfComponents="{components}" type="{kind}" format="binary">'
            )
            out.write(base64.b64encode(packet).decode())
            out.write("</DataArray>\n")

        out.write(
            '<?xml version="1.0"?>\n<VTKFile type="UnstructuredGrid" version="1.0" '
            'byte_order="LittleEndian" header_type="UInt32">\n<UnstructuredGrid>\n'
        )
        out.write(f'<Piece NumberOfPoints="{g.n}" NumberOfCells="{g.m}">\n')
        out.write("<Points>\n")
        add("Coordinates_m", points, components=3)
        out.write("</Points>\n<Cells>\n")
        add("connectivity", cells, "<i4")
        add("offsets", np.arange(1, g.m + 1) * cells.shape[1], "<i4")
        add("types", np.full(g.m, 22 if d == 2 else 24), "u1")
        out.write(
            '</Cells>\n<PointData Scalars="Pressure_Pa" Vectors="Velocity_m_per_s">\n'
        )
        add("Velocity_m_per_s", velocity, components=3)
        add("Pressure_Pa", pressure)
        if thermal:
            add("Temperature_K", thermal.T)
        out.write("</PointData>\n<CellData>\n")
        add(
            "Transport_net_outflow",
            (flow.faces.B @ flow.f) * p["speed"] * p["height"] ** (d - 1),
        )
        add("Jacobian_ratio_lower", np.nextafter(lower / upper, 0.0))
        out.write("</CellData>\n</Piece>\n</UnstructuredGrid>\n</VTKFile>\n")

    # Native grid surface for the UI. Preserve the actual P2 edge nodes.
    boundary = g.boundary[g.labels == "body"]
    if d == 3 and len(boundary):
        tri = boundary[:, [[0, 3, 4], [3, 1, 5], [4, 5, 2], [3, 5, 4]]].reshape(-1, 3)
        ids, inv = np.unique(tri, return_inverse=True)
        np.savez(
            Path(folder) / "skin.npz",
            xyz=points[ids],
            tri=inv.reshape(-1, 3),
            pressure=pressure[ids],
        )
    elif d == 2:
        edge = g.boundary[:, [[0, 2], [2, 1]]].reshape(-1, 2)
        edges = g.nodes[:, [[0, 3], [3, 1], [0, 4], [4, 2], [1, 5], [5, 2]]]
        edges = np.unique(np.sort(edges.reshape(-1, 2), axis=1), axis=0)
        np.savez_compressed(
            Path(folder) / "skin.npz", edges=points[edges, :2], border=points[edge, :2]
        )
