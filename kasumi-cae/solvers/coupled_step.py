"""Matrix-free Jacobi-preconditioned conjugate gradients and signed replay."""

from time import perf_counter

import numpy as np
from scipy.sparse.linalg import LinearOperator, cg

from .coupled_bounds import Moments
from .coupled_grid import K_SCALE


class Advance:
    def __init__(self, g, p):
        self.grid = g
        self.p = p
        self.inc = g.B.astype(float)
        self.ks = g.k.astype(float)
        self.kd = self.ks + g.r
        self.diag = g.mass2.astype(float) * (2 * K_SCALE * g.tick**2)
        diagonal = self.diag + self.inc.power(2).T @ self.kd
        self.pre = LinearOperator(
            (diagonal.size,) * 2, lambda x: x / diagonal, dtype=float
        )
        self.op = LinearOperator(self.pre.shape, self.multiply, dtype=float)
        self.steps = []

    def multiply(self, x):
        return self.diag * x + self.inc.T @ (self.kd * (self.inc @ x))

    def __call__(self, d, v, first, last):
        rhs = (
            self.diag * v
            + self.grid.tick * K_SCALE * (first[1].astype(float) + last[1])
            - 2 * (self.inc.T @ (self.ks * (self.inc @ d)))
        )
        count = 0

        def log(_):
            nonlocal count
            count += 1

        w, status = cg(
            self.op,
            rhs,
            x0=v.astype(float),
            rtol=10.0 ** -self.p["digits"],
            atol=0.0,
            maxiter=self.p["iterations"],
            M=self.pre,
            callback=log,
        )
        if status < 0 or not np.isfinite(w).all() or np.abs(w).max() >= 2**52:
            raise ArithmeticError("反復で有限の面速度を回収できませんでした。")
        self.steps.append((count, int(status)))
        return np.rint(w).astype(np.int64)


def integrate(
    g, incident, v0, p, *, stored=None, output=None, progress=None, confirm=False
):
    start = perf_counter()
    replay = stored is not None
    solver = Advance(g, p) if not replay or confirm else None
    records = Moments(g, incident.four)
    first = records.scale.forces(incident.pressure(0))
    d, v = 0 * v0, v0.copy()
    initial = records.scale.energy(d, v)
    n = p["steps"]
    if stored is None:
        stored = np.empty((n, v.size), dtype=np.int64)
    elif stored.shape != (n, v.size) or stored.dtype != np.int64:
        raise ValueError("記録された速度場の寸法または型が不正です。")
    if output:
        output(0, d, v, records)
    for i in range(n):
        last = records.scale.forces(incident.pressure(i + 1))
        if solver:
            trial = solver(d, v, first, last)
            if replay:
                if not np.array_equal(stored[i], trial):
                    raise ValueError(
                        f"記録された第{i + 1}段の速度が反復の再実行と一致しません。"
                    )
            else:
                stored[i] = trial
        w = stored[i]
        nd, nv = records.scale.advance(d, v, w)
        records.add(d, v, w, first, last, incident.sampled(i))
        d, v = nd, nv
        first = last
        if output:
            output(i + 1, d, v, records)
        if progress and (i % max(1, n // 25) == 0 or i + 1 == n):
            progress(
                0.12 + 0.70 * (i + 1) / n,
                f"気体・水・固体の運動と熱を計算   {i + 1} / {n}",
            )
    final = records.scale.energy(d, v)
    if initial + records.work - final != sum(records.dt) + records.error:
        raise ArithmeticError(
            "運動・弾性エネルギーと散逸、残差仕事の収支が一致しません。"
        )
    return {
        "mid": stored,
        "initial": initial,
        "final": final,
        "records": records,
        "displacement": d,
        "velocity": v,
        "iterations": solver.steps if solver else None,
        "elapsed": perf_counter() - start,
    }
