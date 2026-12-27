"""Own curved viscous predictor, KASUMI graph correction and Oseen loop."""

from __future__ import annotations

import numpy as np
import scipy.sparse as sp
from scipy.sparse.linalg import LinearOperator, gmres, splu

from .face import Faces
from .simplex import geometry


class Flow:
    """Nondimensional predictor with weak reaction and independent face checks."""

    def __init__(self, grid, profile, re, flowrate=None):
        g = self.g = grid
        self.faces = Faces(g)
        self.u0 = np.zeros((g.n, g.d))
        i = g.bnodes["inlet"]
        self.u0[i, 0] = profile(g.points[i])
        free = np.ones(g.n, dtype=bool)
        for name, nodes in g.bnodes.items():
            if name != "outlet":
                free[nodes] = False
        self.u0[g.bnodes["wall"]] = 0.0
        self.inlet_scale = 1.0
        if flowrate is not None:
            observed = -self.faces.raw(self.u0)[self.faces.inlet].sum()
            if not (observed > 0 and flowrate > 0):
                raise ValueError(
                    "入口流量の正規化に失敗しました。格子を細かくしてください。"
                )
            self.inlet_scale = flowrate / observed
            self.u0 *= self.inlet_scale
        self.free = free
        self.D = g.divergence()
        self.grad = sp.hstack(self.D, format="csr")
        self.dfree = [dk[:, free] for dk in self.D]
        self.visc = g.laplace() / re
        self.re = re
        self.inverse = None
        self.history = []
        self.iters = []

    def direct(self, matrix):
        """Coupled solve of the scalar viscous blocks and the weak pressure gradient."""
        f, u, D = self.free, self.u0.copy(), self.dfree
        H = matrix[f][:, f]
        r = -(matrix @ u)[f].T
        h = -(self.grad @ u.T.ravel())
        K = sp.bmat(
            [[sp.block_diag([H] * self.g.d), sp.hstack(D).T], [sp.hstack(D), None]],
            format="csc",
        )
        b = np.concatenate((r.ravel(), h))
        val = splu(K).solve(b)
        u[f] = val[: r.size].reshape(r.shape).T
        self.iters.append(1)
        return u, -val[r.size :]

    def schur(self, matrix):
        f, u, D = self.free, self.u0.copy(), self.dfree
        A = matrix[f][:, f].tocsc()
        H = splu(A, permc_spec="MMD_AT_PLUS_A")
        # Least-squares commutator on the free velocity space.
        if self.inverse is None:
            g = self.g
            mass = np.bincount(
                g.nodes.ravel(), weights=(g.weights @ (g.phi**2)).ravel(), minlength=g.n
            )
            self.weighted = [dk.multiply(1 / mass[f]).tocsr() for dk in D]
            Q = sum(wd @ dk.T for wd, dk in zip(self.weighted, D))
            self.inverse = splu(Q.tocsc(), permc_spec="MMD_AT_PLUS_A").solve

        def prec(x):
            z = self.inverse(x)
            return self.inverse(sum(wd @ (A @ (wd.T @ z)) for wd in self.weighted))

        u[f] = H.solve(-(matrix @ u)[f])

        def delta(p):
            return H.solve(np.column_stack([dk.T @ p for dk in D]))

        def pressure(p):
            x = delta(p)
            return sum(dk @ x[:, k] for k, dk in enumerate(D))

        rhs = -(self.grad @ u.T.ravel())
        shape = (len(rhs), len(rhs))
        values = []
        p, info = gmres(
            LinearOperator(shape, pressure, dtype=float),
            rhs,
            M=LinearOperator(shape, prec, dtype=float),
            rtol=1e-11,
            atol=1e-14,
            restart=64,
            maxiter=8,
            callback_type="pr_norm",
            callback=values.append,
        )
        if info:
            raise RuntimeError(
                "圧力反復が収束しません。速度、粘性、メッシュを確認してください。"
            )
        self.iters.append(len(values))
        u[f] += delta(p)
        return u, p

    def reaction(self, mat, u, p):
        return mat @ u - np.column_stack([d.T @ p for d in self.D])

    def solve(self, progress=lambda *_: None, method="auto", tol=2e-9, maxit=50):
        if method not in ("direct", "schur", "auto"):
            raise ValueError("圧力解法を選択してください。")
        self.method = (
            ("direct" if self.g.d == 2 else "schur") if method == "auto" else method
        )
        single = self.schur if self.method == "schur" else self.direct
        u, p = single(self.visc)
        # Anderson mixing combines complete fields. All Oseen solutions share
        # the prescribed boundary trace and linear divergence constraints.
        states, defects = [], []
        for it in range(maxit + 1):
            w, f, psi, raw = self.faces.velocity(u)
            advection = self.faces.advection(u, w, f, raw)
            mat = self.visc + advection
            reaction = self.reaction(mat, u, p)
            residual = np.linalg.norm(reaction[self.free])
            scale = max(
                np.linalg.norm(reaction[~self.free]), np.linalg.norm(mat @ u), 1e-14
            )
            norm = residual / scale
            force = (
                -reaction[self.g.bnodes["body"]].sum(axis=0)
                if "body" in self.g.bnodes
                else np.zeros(self.g.d)
            )
            self.history.append((it, norm, *force))
            progress(
                1 - min(0.98, 0.92**it), f"速度・圧力 {it} 回　相対残差 {norm:.2e}"
            )
            if not np.isfinite(norm):
                break
            if norm < tol:
                self.u, self.p, self.w, self.f, self.psi, self.raw = (
                    u,
                    p,
                    w,
                    f,
                    psi,
                    raw,
                )
                self.change = self.faces.change
                self.force, self.residual, self.reactions = force, norm, reaction
                self.adv = advection
                return self
            if it == maxit:
                break
            us, ps = single(mat)
            states = states[-5:] + [(us, ps)]
            defects = defects[-5:] + [(us - u).ravel()]
            R = np.array(defects)
            form = R @ R.T
            form += np.eye(len(states)) * (1e-14 * np.trace(form) + 1e-32)
            c = np.linalg.solve(form, np.ones(len(states)))
            c /= c.sum()
            if abs(c).max() > 25:
                c[:] = 0
                c[-1] = 1
            u = sum(a * x[0] for a, x in zip(c, states))
            p = sum(a * x[1] for a, x in zip(c, states))
        raise RuntimeError(
            f"非線形計算が収束しません。相対残差 {norm:.3g}。速度を下げるか分割数を増やしてください。"
        )

    def traction(self, name="body"):
        g = self.g
        pressure = np.zeros(g.d)
        viscous = np.zeros(g.d)
        rows = []
        for k, l, phi, df, nds in self.faces.quad:
            mask = self.faces.labels[k] == name
            if not np.any(mask):
                continue
            cells = self.faces.owner[k[mask]]
            _, _, inv = geometry(g.coords[cells], df)
            grad = np.einsum("qib,kqba->kqia", df, inv)
            p = self.p[g.pnodes[cells]] @ l.T
            du = np.einsum("kqia,kib->kqba", grad, self.u[g.nodes[cells]])
            pr = p[:, :, None] * nds[mask]
            sh = -np.einsum("kqab,kqb->kqa", du, nds[mask]) / self.re
            pressure += pr.sum(axis=(0, 1))
            viscous += sh.sum(axis=(0, 1))
            rows.append((phi[None] @ g.coords[cells], p, nds[mask], sh))
        return pressure, viscous, rows
