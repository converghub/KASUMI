# /// script
# requires-python = ">=3.12"
# dependencies = ["numpy==2.2.6", "scipy==1.18.1"]
# ///
"""CPU audit of signed pressure defects from Capture.mm. See pressure-audit.md."""
import argparse
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path

import numpy as np
import scipy
from scipy.fft import dctn, idctn
from scipy.ndimage import map_coordinates

NZ, NY, NX = SHAPE = (6, 8, 12)
AXES = (1, 2, 3)
MODES = ("live", "norm", "vector")
COARSE, TARGET = 1e-3, 5e-5
COLUMNS = "step cycle iterations halfsteps rejected rel proj wnorm bnorm passed repairs x z".split()


def laplace(p):
    """Accumulate each undirected interior face once. No exterior flux."""
    out = np.zeros_like(p)
    for axis in AXES:
        flux = np.diff(np.moveaxis(p, axis, 0), axis=0)
        y = np.moveaxis(out, axis, 0)
        y[:-1] -= flux
        y[1:] += flux
    return out


def defect32(p, b):
    """Diagnostic only. Round each stencil operation in Metal's source order."""
    out = np.zeros_like(p)
    for direction in (-1, 1):
        for axis in reversed(AXES):
            v, y = (np.moveaxis(a, axis, 0) for a in (p, out))
            difference = np.diff(v, axis=0)
            if direction < 0:
                y[1:] += difference
            else:
                y[:-1] -= difference
    return (b - out).astype(np.float64)


def solve(rhs):
    """Mean-zero pseudoinverse of the cell-centred Neumann Laplacian."""
    z, y, x = np.ogrid[:NZ, :NY, :NX]
    eigen = sum(4 * np.sin(np.pi * k / (2 * n)) ** 2 for k, n in zip((z, y, x), SHAPE))
    eigen[0, 0, 0] = np.inf
    spec = dctn(rhs, type=2, axes=AXES, norm="ortho")
    return idctn(spec / eigen, type=2, axes=AXES, norm="ortho")


def norm(a):
    return np.sqrt(np.sum(a * a, axis=AXES))


def peak(a):
    return float(np.max(np.abs(a)))


def distribution(a):
    keys = ("min", "median", "p95", "p99", "max")
    return dict(zip(keys, np.percentile(a, (0, 50, 95, 99, 100)).tolist()), mean=float(a.mean()))


def lut():
    targets = np.zeros((NZ * NX, *SHAPE))
    columns = np.eye(NZ * NX).reshape(-1, NZ, NX)
    targets[:, :, 0] = columns
    targets[:, :, 4] = -columns
    table = solve(targets)
    return table, {
        "columns": len(table),
        "max_abs_mean": peak(table.mean(axis=AXES)),
        "max_abs_Lw_minus_j": peak(laplace(table) - targets),
        "max_abs_Lw_minus_j_after_fp32_cast": peak(laplace(table.astype("f4").astype("f8")) - targets),
    }


def observe(t, table, error):
    """Interpolate DCT adjoints and independently sample four vertical face drops."""
    x = np.clip(8 * (t["x"] + 0.75) - 0.5, 0, NX - 1)
    z = np.clip(8 * (t["z"] + 0.375) - 0.5, 0, NZ - 1)
    wx = np.maximum(1 - abs(x[:, None] - np.arange(NX)), 0)
    wz = np.maximum(1 - abs(z[:, None] - np.arange(NZ)), 0)
    weights = (wz[:, :, None] * wx[:, None, :]).reshape(len(t), NZ * NX)
    w = np.einsum("ic,czyx->izyx", weights, table)
    drops = (error[:, :, :4] - error[:, :, 1:5]).sum(axis=2)
    direct = map_coordinates(drops, (np.arange(len(t)), z, x), order=1, mode="nearest")
    return w, direct


def read_inputs(csv, raw):
    t = np.genfromtxt(csv, delimiter=",", names=True, ndmin=1)
    if list(t.dtype.names) not in (COLUMNS, COLUMNS + ["corrections"], COLUMNS + ["corrections", "fineproj"]) or not len(t) or len(t) % 2:
        raise ValueError(f"{csv}: expected two cycles per step with the Capture.mm header")
    if not np.isfinite(t.view(float)).all():
        raise ValueError(f"{csv}: nonfinite value")
    i = np.arange(len(t))
    if not (np.array_equal(t["step"], i // 2) and np.array_equal(t["cycle"], i % 2)):
        raise ValueError(f"{csv}: missing or misordered step/cycle")
    counters = ["iterations", "halfsteps", "rejected", "repairs", "passed"]
    if "corrections" in t.dtype.names:
        counters.append("corrections")
    for k in counters:
        if (t[k] < 0).any() or (t[k] % 1).any():
            raise ValueError(f"{csv}: invalid counter {k}")
    if (t["passed"] > 1).any() or (t["halfsteps"] > 2 * t["iterations"]).any():
        raise ValueError(f"{csv}: invalid status or halfsteps")
    if raw.stat().st_size != len(t) * NZ * NY * NX * 8:
        raise ValueError(f"{raw}: expected {len(t)} rows of 576 float2 values")
    values = np.fromfile(raw, "<f4").reshape(len(t), *SHAPE, 2)
    if not np.isfinite(values).all():
        raise ValueError(f"{raw}: nonfinite value")
    return t, values[..., 0], values[..., 1]


def failures(rel, proj):
    scalar = rel > COARSE
    directional = abs(proj) > TARGET
    return {"live": scalar, "norm": rel > TARGET, "vector": scalar | directional,
            "projection_only": directional}


def counts(masks):
    return {k: int(np.count_nonzero(v)) for k, v in masks.items()}


def audit(mode, t, p32, b32, table):
    policy = "vector" if mode in ("lift", "dual") else mode
    if mode in ("lift", "dual") and "corrections" not in t.dtype.names:
        raise ValueError("lift: missing corrections counter")
    corrections = t["corrections"] if "corrections" in t.dtype.names else np.zeros(len(t))
    p, b = p32.astype("f8"), b32.astype("f8")
    r = b - laplace(p)
    exact = solve(b)
    w, goal = observe(t, table, exact - p)
    bn, wn = norm(b), norm(w)
    zero = bn == 0
    if (norm(r)[zero] != 0).any():
        raise ValueError(f"{mode}: nonzero defect at zero RHS")
    scale = np.where(zero, 1., bn)
    rel = norm(r) / scale
    signed = np.sum(w * r, axis=AXES) / (wn * scale)
    direct = goal / (wn * scale)
    mean_b = b.mean(axis=AXES, keepdims=True)
    numerical = {
        "max_normalized_rhs_constant_mode": peak(norm(np.broadcast_to(mean_b, b.shape)) / scale),
        "max_relative_direct_solve_defect": peak(norm(b - mean_b - laplace(exact)) / scale),
        "max_abs_projection_minus_direct": peak(signed - direct),
        "max_abs_gpu_rel_minus_fp64": peak(t["rel"] - rel),
        "max_abs_gpu_proj_minus_fp64": peak(t["proj"] - signed),
        "max_abs_gpu_proj_minus_direct": peak(t["proj"] - direct),
        "max_relative_gpu_wnorm_error": peak((t["wnorm"] - wn) / wn),
        "max_relative_gpu_bnorm_error": peak((t["bnorm"] - bn) / scale),
    }
    # Isolate cancellation in the stencil from rounding in the GPU reductions.
    r32 = defect32(p32, b32)
    rel32 = norm(r32) / scale
    signed32 = np.sum(w * r32, axis=AXES) / (wn * scale)
    numerical.update(max_abs_gpu_rel_minus_fp32_stencil=peak(t["rel"] - rel32),
                     max_abs_gpu_proj_minus_fp32_stencil=peak(t["proj"] - signed32))
    fp64 = failures(rel, signed)
    gpu = failures(t["rel"].astype("f4"), t["proj"].astype("f4"))
    gpu_flag = t["passed"] == 0
    failed = fp64[policy] | gpu_flag | gpu[policy]
    bad = [{"step": int(t["step"][i]), "cycle": int(t["cycle"][i]),
            "gpu_failed": bool(gpu_flag[i]), "fp64_failed": bool(fp64[policy][i]),
            "gpu_rel": t["rel"][i], "gpu_proj": t["proj"][i],
            "fp64_rel": rel[i], "fp64_proj": signed[i]} for i in np.flatnonzero(failed)]
    # Consistency diagnostics only. Solver thresholds above have zero slack.
    eps = np.finfo("f4").eps
    consistent = bool(
        numerical["max_relative_direct_solve_defect"] < 1e-11
        and numerical["max_abs_projection_minus_direct"] < 1e-11
        and numerical["max_relative_gpu_wnorm_error"] < 32 * eps
        and numerical["max_relative_gpu_bnorm_error"] < 32 * eps
        and (abs(t["rel"] - rel32) <= 128 * eps * (rel32 + eps)).all()
        and (abs(t["proj"] - signed32) <= 128 * eps * (rel32 + eps)).all()
        and np.array_equal(gpu_flag, gpu[policy]))
    result = {
        "policy": policy, "solves": len(t), "zero_rhs": int(zero.sum()),
        "bicgstab_iterations": int(t["iterations"].sum()),
        "bicgstab_halfsteps": int(t["halfsteps"].sum()),
        "rejected_candidates": int(t["rejected"].sum()),
        "solves_with_rejections": int((t["rejected"] > 0).sum()),
        "cg_iterations": int(t["repairs"].sum()),
        "solves_with_cg": int((t["repairs"] > 0).sum()),
        "corrections": int(corrections.sum()),
        "solves_with_corrections": int((corrections > 0).sum()),
        "fp64_relative_residual": distribution(rel),
        "fp64_signed_projection": distribution(signed),
        "fp64_abs_projection": distribution(abs(signed)),
        "fp64_abs_goal_error_unnormalized": distribution(abs(goal)),
        "fp64_violations": counts(fp64), "gpu_violations": counts(gpu),
        "gpu_fp64_verdict_differences": counts({k: v ^ gpu[k] for k, v in fp64.items()}),
        "gpu_flagged_failures": int(gpu_flag.sum()), "own_policy_failures": bad,
        "rounding": numerical, "consistent": consistent,
    }
    if mode in ("lift", "dual"):
        for label, rows in (("corrected", corrections > 0), ("uncorrected", corrections == 0)):
            if rows.any():
                result[f"fp64_abs_projection_{label}"] = distribution(abs(signed[rows]))
    return result


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--prefix", default="measurements/probe-", help="CSV prefix before {mode}.csv")
    cli.add_argument("--rawdir", type=Path, default=Path("build"), help="Contains {mode}.bin")
    cli.add_argument("--raw-prefix", default="", help="Binary filename prefix before {mode}.bin")
    cli.add_argument("--lift", action="store_true", help="Also audit lift with the vector policy")
    cli.add_argument("--dual", action="store_true", help="Include dual (coarse only, use fine_check for the fine condition)")
    cli.add_argument("--guarded",action="store_true",help="Use the guarded projection-only trajectory in --film")
    cli.add_argument("--film", action="store_true", help="Read Kasumi-* motion-matched films")
    cli.add_argument("--require-same-rhs", action="store_true", help="Fail on differing FP32 RHS bits")
    cli.add_argument("--out", type=Path, required=True)
    args = cli.parse_args()
    table, checks = lut()
    results, rhs, matching = {}, {}, {}
    positions = None
    modes = (*MODES, "lift") if args.lift else MODES
    if args.dual:
        modes=(*modes, "dual")
    film = {"dual":"Dual", "lift":"Vector", "vector":"Projection", "live":"Baseline", "norm":"Norm"}
    if args.guarded:
        if not args.film:
            cli.error("--guarded requires --film")
        film["vector"]="Guarded"
    for mode in modes:
        csv = Path(f"{args.prefix}{mode}.csv")
        raw = args.rawdir / f"{args.raw_prefix}{mode}.bin"
        if args.film:
            csv = Path(f"measurements/Kasumi-{film[mode]}-pressure.csv")
            raw = args.rawdir / f"Kasumi-{film[mode]}.bin"
        t, p, b = read_inputs(csv, raw)
        coordinates = np.stack((t["x"], t["z"]))
        if positions is not None and not np.array_equal(coordinates, positions):
            raise ValueError(f"{mode}: different step counts or heater positions")
        positions = coordinates
        rhs[mode] = b
        results[mode] = audit(mode, t, p, b, table)
        results[mode]["sha256"] = {str(f): sha256(f.read_bytes()).hexdigest() for f in (csv, raw)}
    for left, right in combinations(modes, 2):
        mismatch = np.flatnonzero((rhs[left].view("<u4") != rhs[right].view("<u4")).any(axis=AXES))
        matching[f"{left}_vs_{right}"] = {
            "identical_rhs_count": len(rhs[left]) - len(mismatch),
            "first_different_step_cycle": list(divmod(int(mismatch[0]), 2)) if len(mismatch) else None,
        }
    same = all(row["first_different_step_cycle"] is None for row in matching.values())
    ok = (checks["max_abs_Lw_minus_j"] < 1e-11 and (same or not args.require_same_rhs)
          and all(v["consistent"] for v in results.values())
          and not any(results[m]["own_policy_failures"] for m in modes if m != "live"))
    report = {"numpy": np.__version__, "scipy": scipy.__version__, "shape_zyx": SHAPE,
              "relative_ceiling": COARSE, "target": TARGET, "dct_adjoint": checks,
              "all_rhs_identical": same, "require_same_rhs": args.require_same_rhs,
              "trajectory_comparison": matching, "modes": results,
              "consistent_and_all_nonlive_policies_pass": ok}
    args.out.write_text(json.dumps(report, indent=2, allow_nan=False) + "\n")
    for m, v in results.items():
        print(m, "FP64 violations", v["fp64_violations"], "consistent", v["consistent"])
    if not ok:
        raise SystemExit("Inconsistent data or non-live pressure threshold failure. See output JSON.")


if __name__ == "__main__":
    main()
