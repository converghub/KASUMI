# /// script
# requires-python = ">=3.12"
# dependencies = ["numpy==2.2.6", "scipy==1.18.1"]
# ///
"""Frozen cycle-1 error transfer through the four KASUMI prolongation stages."""
import sys
sys.dont_write_bytecode = True

import argparse
from hashlib import sha256
from itertools import combinations
import json
from math import prod
from pathlib import Path

import numpy as np
import scipy
from scipy.ndimage import map_coordinates, zoom
from scipy.sparse import coo_matrix

from audit_pressure import (AXES, COARSE, SHAPE, TARGET, defect32, distribution, laplace,
                            lut, norm, observe, peak, read_inputs, solve)

HEIGHT = 128
FINE = tuple(n * 16 for n in SHAPE)  # z, y, x
MODES = ("live", "norm", "vector", "lift")


def heater(t):
    x = np.clip((t["x"] + .75) * HEIGHT - .5, 0, FINE[2]-1)
    z = np.clip((t["z"] + .375) * HEIGHT - .5, 0, FINE[0]-1)
    return z, x


def scatter(rows, columns, values, count, shape):
    # Rows are independent observations. Accumulate coincident edge/face fluxes.
    a = coo_matrix((np.concatenate(values), (np.tile(rows, len(columns)),
                                             np.concatenate(columns))),
                   shape=(count, prod(shape))).tocsr()
    a.eliminate_zeros()
    return a


def reverse(t):
    z, x = heater(t)
    shape = list(FINE)
    columns, values = [], []
    def linear(v, n):
        i = np.floor(v).astype("i4")
        return ((i, 1 - (v-i)), (np.minimum(i+1, n-1), v-i))

    for iz, wz in linear(z, FINE[0]):
        for ix, wx in linear(x, FINE[2]):
            w = wz * wx
            base = iz * HEIGHT * FINE[2] + ix
            columns.extend((base, base + 64 * FINE[2]))
            values.extend((w, -w))
    a = scatter(np.arange(len(t), dtype="i4"), columns, values, len(t), shape)
    for _ in range(4):
        # Symmetric Jacobi stencil. The missing neighbour contributes to self.
        for _ in range(3):
            q = a.tocoo()
            k = q.col
            columns = [k]
            for axis, n in enumerate(shape):
                stride = prod(shape[axis+1:])
                i = (k // stride) % n
                columns.extend((k - stride * (i > 0), k + stride * (i < n - 1)))
            a = scatter(q.row, columns, [q.data * .25] + [q.data * .125] * 6,
                        len(t), shape)
        # P^T. A child sends 3/4 to its parent and 1/4 to a clamped neighbour.
        for axis, n in enumerate(shape):
            q = a.tocoo()
            stride = prod(shape[axis+1:])
            i = (q.col // stride) % n
            shape[axis] //= 2
            base = ((q.col // (stride*n)) * (n//2)) * stride + q.col % stride
            parent = i // 2
            other = np.clip(parent + 2 * (i % 2) - 1, 0, n//2-1)
            a = scatter(q.row, [base + parent*stride, base + other*stride],
                        [q.data * .75, q.data * .25], len(t), shape)
    return a.toarray().reshape(len(t), *SHAPE)


def forward(p, t):
    # Full 3D, independent of the sparse adjoint. grid_mode places centres
    # at (i+1/2)/2-1/2 in parent cell coordinates.
    for _ in range(4):
        p = zoom(p, 2, order=1, grid_mode=True, mode="nearest")
        for _ in range(3):
            p = p - .125 * laplace(p[None])[0]
    drops = np.sum(p[:, :64] - p[:, 1:65], axis=1)
    return map_coordinates(drops, heater(t), order=1, mode="nearest")


def product(a, b):
    return np.sum(a*b, axis=AXES)


def inputs(csv, raw, dual=False):
    t, p, b = read_inputs(csv, raw)
    if dual and "fineproj" not in t.dtype.names:
        raise ValueError(f"Missing fine projection: {csv}")
    if len(t) != 2698:
        raise ValueError(f"Expected 1,349 ordered cycle pairs: {csv}")
    for k in ("x", "z"):
        t[k] = t[k].astype("f4")
        if not np.array_equal(t[k][::2], t[k][1::2]):
            raise ValueError(f"Changed heater between cycles: {csv}")
    return t, p, b


def adjoints(trace):
    target = np.concatenate([reverse(trace[i:i+64]) for i in range(0, len(trace), 64)])
    w = solve(target)
    wc, _ = observe(trace, lut()[0], target)
    return target, w, wc


def compare_dual(t, p32, b32, target, w, wc):
    # The same heater is used for cycle 0 and cycle 1. For cycle 0 the
    # measurement ends *before* the next V-cycle changes the pressure.
    metrics = {}
    for cycle in (0, 1):
        s = slice(cycle, None, 2)
        p = p32[s].astype("f8")
        b = b32[s].astype("f8")
        r = b - laplace(p)
        error = solve(b)-p
        error -= error.mean(axis=AXES, keepdims=True)
        bn = norm(b)
        if np.min(bn) <= 0:
            raise ValueError("Unexpected zero RHS")
        rho = norm(r)/bn
        c = product(wc,r)/(norm(wc)*bn)
        f = product(w,r)/(norm(w)*bn)
        delta = product(target,error)
        direct_f = delta/(norm(w)*bn)
        defect = defect32(p32[s], b32[s])
        rounded_f = product(w,defect)/(norm(w)*bn)
        if peak(f-direct_f)>1e-11:
            raise ValueError("Dual projection inconsistent with pressure error")
        gpu = t[s]
        rel, coarse, fine = (gpu[k].astype("f4").astype("f8") for k in ("rel","proj","fineproj"))
        gpu_fail = (rel > np.float32(COARSE)) | (abs(coarse)>np.float32(TARGET)) | (abs(fine)>np.float32(TARGET))
        fp_fail = (rho>COARSE) | (abs(c)>TARGET) | (abs(f)>TARGET)
        differences = (gpu_fail != fp_fail) | (gpu_fail != (gpu["passed"] == 0))
        bad = gpu_fail | fp_fail | differences
        metrics[cycle] = dict(
            records=len(rho), iterations=int(gpu["iterations"].sum()),
            cg_iterations=int(gpu["repairs"].sum()),
            corrections=int(gpu["corrections"].sum()),
            corrected_solves=int((gpu["corrections"]>0).sum()),
            relative=distribution(rho), abs_coarse=distribution(abs(c)),
            abs_fine=distribution(abs(f)), signed_fine=distribution(f),
            abs_fine_error=distribution(abs(delta)),
            max_gpu_abs_rel_difference=peak(rho-rel),
            max_gpu_abs_proj_difference=peak(c-coarse),
            max_gpu_abs_fineproj_difference=peak(f-fine),
            max_gpu_abs_fineproj_difference_fp32_stencil=peak(rounded_f-fine),
            max_abs_fineproj_minus_direct=peak(f-direct_f),
            fp64_relative_failures=int((rho>COARSE).sum()),
            fp64_coarse_failures=int((abs(c)>TARGET).sum()),
            fp64_fine_failures=int((abs(f)>TARGET).sum()),
            gpu_failures=int(gpu_fail.sum()),
            verdict_disagreements=int(differences.sum()),
            flagged_steps=np.flatnonzero(bad).tolist())
    return metrics


def replay_projection(live, dual, w, wc):
    # Check the orthogonal projection claim with QR, independently of the
    # rank-two Metal formula. A comparison needs identical pre-correction
    # iterates; we only know the outer/half-step/repair counts from the log.
    tl, pl, _ = live
    td, pd, b = dual
    common = ((tl["iterations"] == td["iterations"]) &
              (tl["halfsteps"] == td["halfsteps"]) &
              (tl["repairs"] == td["repairs"]) & (td["corrections"] == 1))
    q, _ = np.linalg.qr(np.stack((w, wc), axis=-1).reshape(len(w), -1, 2))
    stats = {}
    for cycle in (0, 1):
        s = slice(cycle, None, 2)
        selected = common[s]
        if not selected.any():
            stats[cycle] = {"matching_rows":0}
            continue
        rhs = b[s].astype("f8")
        rl = rhs - laplace(pl[s].astype("f8"))
        rd = rhs - laplace(pd[s].astype("f8"))
        coeff = np.einsum("nsd,ns->nd", q, rl.reshape(len(q), -1))
        projection = np.einsum("nsd,nd->ns", q, coeff).reshape(rl.shape)
        difference = norm(rl-rd-projection) / norm(rhs)
        stats[cycle] = dict(
            matching_rows=int(selected.sum()),
            qr_difference_over_rhs=distribution(difference[selected]),
            relative_residual_ratio=distribution((norm(rd)/norm(rl))[selected]),
            larger_true_defect=int(np.sum(selected & (norm(rd) > norm(rl)))))
    return stats


def film(name):
    csv = Path("measurements") / (name+"-pressure.csv")
    raw = Path("build") / (name+".bin")
    t, p, b = inputs(csv, raw, dual=True)
    return {"name":name, "sha256":{str(path):sha256(path.read_bytes()).hexdigest()
                                      for path in (csv,raw)},
            "cycles":compare_dual(t,p,b,*adjoints(t[1::2]))}


def report(dual=False):
    modes = (*MODES,"dual") if dual else MODES

    source = {}
    pressure = {}
    paired = {}
    for mode in modes:
        paths = [Path(f"measurements/replay-{mode}.csv"), Path(f"build/replay-{mode}.bin")]
        t, p, b = inputs(*paths, dual=(mode=="dual"))
        for path in paths:
            source[str(path)] = sha256(path.read_bytes()).hexdigest()
        if mode == "live":
            trace, rhs = t, b
        elif (not np.array_equal(b.view("u4"), rhs.view("u4"))
              or not np.array_equal(t[["x", "z"]], trace[["x", "z"]])):
            raise ValueError("Different RHS or heater")
        pressure[mode] = p[1::2].astype("f8")
        if mode in ("live", "dual"):
            paired[mode] = (t, p, b)
    trace = trace[1::2]
    target, w, wc = adjoints(trace)
    dual_rows = compare_dual(*paired["dual"],target,w,wc) if dual else None
    projection_stats = replay_projection(paired["live"],paired["dual"],w,wc) if dual else None
    b = rhs[1::2].astype("f8")
    exact = solve(b)
    scale = norm(w) * norm(b)
    if np.min(scale) <= 0:
        raise ValueError("Zero normalization")
    cosine = product(w, wc)/(norm(w)*norm(wc))
    # The same independently propagated 3D perturbation is observed at all
    # recorded positions, even though only one row has this particular input.
    sample = exact[0] - pressure["lift"][0]
    sample -= sample.mean()
    direct = forward(sample, trace)
    via_transpose = product(target, sample)
    checks = {"fine_observable_zero_sum": peak(target.sum(axis=AXES)),
              "adjoint_max_defect": peak(laplace(w)-target),
              "forward_step": 0, "forward_mode": "lift",
              "forward_heaters": len(trace), "forward_max_abs": peak(direct),
              "forward_max_abs_disagreement": peak(direct-via_transpose),
              "forward_relative_inf_disagreement": peak(direct-via_transpose) / peak(direct)}
    if (checks["fine_observable_zero_sum"] > 1e-12 or checks["adjoint_max_defect"] > 1e-12
            or checks["forward_relative_inf_disagreement"] > 1e-11):
        raise ValueError(checks)
    rows, errors = {}, {}
    for mode, p in pressure.items():
        dp = exact - p
        dp -= dp.mean(axis=AXES, keepdims=True)
        delta = product(target, dp)
        q = delta / scale
        r = b - laplace(p)
        qr = product(w, r) / scale
        if peak(q-qr) > 1e-11:
            raise ValueError("Residual projection disagrees with pressure error")
        errors[mode] = np.abs(delta)
        coarse = product(wc, r) / (norm(wc)*norm(b))
        exact_coarse = product(laplace(wc), dp) / (norm(wc)*norm(b))
        if peak(coarse-exact_coarse) > 1e-11:
            raise ValueError("Coarse signal mismatch")
        rho = norm(r)/norm(b)
        envelope = abs(cosine*coarse) + np.sqrt(np.maximum(0, (1-cosine**2)*(rho**2 - coarse**2)))
        if (np.abs(qr) > envelope + 1e-14).any():
            raise ValueError("Orthogonal decomposition bound violated")
        rows[mode] = {
            "abs_error": distribution(np.abs(delta)),
            "signed_error": distribution(delta),
            "abs_normalized": distribution(np.abs(q)),
            "abs_normalized_coarse": distribution(np.abs(coarse)),
            "bound_normalized_fine": distribution(envelope),
            "above_5e_5_normalized_fine": int(np.sum(abs(q)>TARGET)),
            "above_5e_5_normalized_coarse": int(np.sum(abs(coarse)>TARGET)),
            "max_abs_projection_disagreement": peak(q-qr),
            "worst_abs_step": int(abs(delta).argmax()),
            "worst_normalized_step": int(abs(q).argmax())}
    comparisons = {}
    for a, c in combinations(modes, 2):
        delta = errors[c] - errors[a]
        comparisons[f"{c}_vs_{a}"] = {
            "larger": int(np.sum(delta>0)), "equal": int(np.sum(delta==0)),
            "smaller": int(np.sum(delta<0)),
            "mae_ratio": float(errors[c].mean()/errors[a].mean()),
            "normalized_mae_ratio": float((errors[c]/scale).mean()/(errors[a]/scale).mean())}
    return {"numpy": np.__version__, "scipy": scipy.__version__, "sha256": source,
            "cycle": 1, "count": len(trace), "same_rhs_and_heater": True,
            "fine_shape_zyx": FINE, "coarse_shape_zyx": SHAPE,
            "adjoint_cosine": distribution(cosine), "checks": checks,
            "modes": rows, "comparisons": comparisons, "replay_dual_cycles":dual_rows,
            "replay_live_to_dual_qr":projection_stats}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--dual", action="store_true", help="Include replay-dual.{csv,bin}")
    cli.add_argument("--film", nargs="?", const="Kasumi-Dual", help="Also check the independent film")
    cli.add_argument("--out", type=Path, default=Path("measurements/fine-check.json"))
    args = cli.parse_args()
    result = report(args.dual)
    if args.film:
        result["film"] = film(args.film)
    args.out.write_text(
        json.dumps(result, indent=2, allow_nan=False) + "\n")
    for mode, row in result["modes"].items():
        print(mode, row["abs_error"]["mean"], row["abs_normalized"]["p95"],
              row["above_5e_5_normalized_fine"])
    checks = {"replay-dual":result["replay_dual_cycles"]}
    if args.film:
        checks[args.film] = result["film"]["cycles"]
    ok = True
    for key, cycles in checks.items():
        if cycles is None:
            continue
        for cycle, row in cycles.items():
            print(key, cycle, "max fine", row["abs_fine"]["max"], "max signed difference",
                  row["max_gpu_abs_fineproj_difference"], "flagged", row["flagged_steps"])
            ok &= not row["flagged_steps"]
            ok &= max(row["max_gpu_abs_rel_difference"], row["max_gpu_abs_proj_difference"],
                      row["max_gpu_abs_fineproj_difference"]) < 1e-6
    if not ok:
        raise SystemExit("Dual thresholds failed or GPU/FP64 mismatch. See output JSON.")
