"""Thermal balance on the same curved mesh and corrected fluxes."""

from __future__ import annotations

from itertools import combinations

import numpy as np
from scipy.sparse.linalg import splu

from .simplex import basis, geometry


def viscous_density(flow):
    """Non-dimensional 2 D:D, with D the symmetric rate of strain."""
    grad = flow.g.derivative(flow.u)
    return 0.5 * np.sum((grad + grad.swapaxes(2, 3)) ** 2, axis=(2, 3))


def laplacian(g):
    """Laplacian of P2 basis, including the second derivatives of the map."""
    lines = np.vstack((-np.ones(g.d), np.eye(g.d)))
    H = [4 * np.outer(a, a) for a in lines]
    for a, b in combinations(lines, 2):
        H.append(4 * (np.outer(a, b) + np.outer(b, a)))
    H = np.array(H)
    out = np.empty(g.grad.shape[:3])
    df = basis(g.lam)[1]
    for start in range(0, g.m, 1024):
        block = slice(start, start + 1024)
        _, _, inv = geometry(g.coords[block], df)
        metric = inv @ inv.transpose(0, 1, 3, 2)
        base = np.einsum("kqab,iab->kqi", metric, H)
        mapped = base @ g.coords[block]
        out[block] = base - np.einsum("kqia,kqa->kqi", g.grad[block], mapped)
    return out


class Heat:
    """Temperature rise in kelvins. Energy scale k H^(d-2) per kelvin."""

    def __init__(self, flow, p):
        self.flow = flow
        g = flow.g
        faces = flow.faces
        L = p["height"]
        k = p["conductivity"]
        mu = p["rho"] * p["nu"]
        self.scale = k * L ** (g.d - 2)
        self.pe = pe = p["speed"] * L * p["rho"] * p["cp"] / k
        mode = p["heating"]
        self.mode = mode
        inlet = g.bnodes["inlet"]
        walls = g.bnodes["wall"]
        solid = g.bnodes.get("body")
        theta = np.zeros(g.n)
        fixed = np.zeros(g.n, dtype=bool)
        fixed[inlet] = True
        self.inlet = p["Tin"]
        if mode == "body":
            if solid is None:
                raise ValueError("物体加熱には物体のある形状を選択してください。")
            fixed[solid] = True
            theta[solid] = p["Tw"] - p["Tin"]
        elif mode == "wall":
            # Ramp avoids a discontinuous trace at the inlet.
            fixed[walls] = True
            theta[walls] = (p["Tw"] - p["Tin"]) * np.minimum(
                1.0, g.points[walls, 0] / 0.5
            )
        elif mode == "developed":
            if p["shape"] != "channel":
                raise ValueError("粘性発熱の解析解は平行平板流路にのみ適用できます。")
            fixed[walls] = True
            y = g.points[inlet, 1]
            theta[inlet] = 0.75 * mu * p["speed"] ** 2 / k * (1 - (2 * y - 1) ** 4)
        elif mode != "flux":
            raise ValueError("熱境界条件を確認してください。")
        self.phi = mu * (p["speed"] / L) ** 2 * viscous_density(flow)
        heat = mode == "developed" or p["viscous"] == "on"
        source = self.phi * L**2 / k if heat else np.zeros_like(self.phi)
        if mode != "developed":
            source += p["generation"] * L**2 / k
        self.viscous = (
            float(self.scale * np.sum(g.weights * self.phi) * L**2 / k) if heat else 0.0
        )
        self.source = float(self.scale * np.sum(g.weights * source))

        mat = g.laplace() + pe * faces.advection(
            flow.u, flow.w, flow.f, flow.raw, skew=False
        )
        test = g.phi[None, :, :]
        if p["stabilization"] == "supg":
            # Residual stabilization on the curved physical map.
            h = g.vol[:, None] ** (1 / g.d)
            rate = np.linalg.norm(flow.w, axis=2) * pe
            tau = 1 / np.sqrt((2 * rate / h) ** 2 + (12 / (h * h)) ** 2)
            direction = pe * np.einsum("kqa,kqia->kqi", flow.w, g.grad)
            test_up = direction * tau[:, :, None]
            test = test + test_up
            strong = direction - laplacian(g)
            mat += g.assemble(
                test_up.transpose(0, 2, 1) @ (strong * g.weights[:, :, None])
            )
        rhs = np.bincount(
            g.nodes.ravel(),
            weights=np.sum(test * (source * g.weights)[:, :, None], axis=1).ravel(),
            minlength=g.n,
        )
        self.flux = 0.0
        if mode == "flux":
            for selection, _, phi, _, nds in faces.quad:
                mask = faces.labels[selection] == "wall"
                ds = np.linalg.norm(nds[mask], axis=2)
                val = (p["heat_flux"] * L / k) * (ds @ phi)
                np.add.at(rhs, g.nodes[faces.owner[selection[mask]]], val)
                self.flux += float(val.sum() * self.scale)
        free = ~fixed
        theta[free] = splu(
            mat[free][:, free].tocsc(), permc_spec="MMD_AT_PLUS_A"
        ).solve((rhs - mat @ theta)[free])
        if not np.isfinite(theta).all() or p["Tin"] + theta.min() <= 0:
            raise RuntimeError(
                "温度が非有限または絶対零度以下です。熱負荷と格子を見直してください。"
            )
        self.theta = theta
        self.T = p["Tin"] + theta
        # Check both the temperature solved as a rise plus Tin, and
        # the rounded coefficients exported to the viewer and VTU.
        from fractions import Fraction

        from .extrema import exact_range

        self.absolute = exact_range(g.nodes, self.T)
        self.rise = tuple(v + Fraction(p["Tin"]) for v in exact_range(g.nodes, theta))
        if min(self.absolute[0], self.rise[0]) <= 0:
            raise RuntimeError(
                "要素内の温度が絶対零度以下です。熱負荷と格子を見直してください。"
            )
        reaction = mat @ theta - rhs
        self.residual = np.linalg.norm(reaction[free]) / max(
            1.0e-20, np.linalg.norm(rhs), np.linalg.norm(reaction[fixed])
        )
        self.qin = float(reaction[inlet].sum() * self.scale)
        self.qwall = (
            float(reaction[np.setdiff1d(walls, inlet)].sum() * self.scale)
            if mode in ("wall", "developed")
            else self.flux
        )
        self.qbody = (
            float(reaction[solid].sum() * self.scale) if mode == "body" else 0.0
        )
        self.adv = 0.0
        self.outlet = 0.0
        for ids, owner, _, _, rate, _, phi, _, _ in faces.boundary_flux(
            flow.u, flow.f, flow.raw
        ):
            transported = rate * (theta[g.nodes[owner]] @ phi.T)
            self.adv += float(self.scale * pe * transported.sum())
            self.outlet += float(transported[faces.outlet[ids]].sum())
        self.outlet = self.inlet + self.outlet / flow.f[faces.outlet].sum()
        self.imbalance = self.adv - self.qin - self.qbody - self.qwall - self.source
        self.scale_q = max(
            1.0e-16,
            abs(self.adv),
            abs(self.qin),
            abs(self.qbody),
            abs(self.qwall),
            abs(self.source),
        )
        self.heat = self.qbody if mode == "body" else self.qwall
