"""Create and verify two-potential pressure certificates on KASWALL1 grids.

Python 3.9+, standard library and a C++20 compiler. All certified values
are rational strings in report.json. Console decimals are for orientation.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import subprocess
import sys
import tempfile
import time
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parent
EXE = ROOT / "build" / "WallLedger" / "ledger"
SOURCE = Path(__file__).with_suffix(".cpp")
BINNED = ("err_rhs", "ideal", "round", "after_sub", "after_add", "err_sub", "err_add", "err_half")
ORDER = ("width", "height", "depth", "tick", "faces", "fluid", "bits", "rounded_rhs",
         "uu", "vv", "du", "dv", *BINNED, "dual", "components",
         "cc", "cz", "A", "B", "C")


ORDER_EXTRA = ("left_x", "left_y", "left_z", "right_x", "right_y", "right_z",
               "ambiguous", "pre_min", "pre_max")


def ensure_native(exe: Path = EXE) -> Path:
    """Only a locally built default executable is updated automatically."""
    if exe != EXE:
        if not exe.is_file():
            raise ValueError("supplied executable does not exist")
        return exe.resolve()
    if exe.is_file() and exe.stat().st_mtime_ns >= SOURCE.stat().st_mtime_ns:
        return exe
    exe.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=exe.parent) as tmp:
        out = Path(tmp) / "ledger"
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++20", "-O3", "-Wall",
                        "-Wextra", "-Werror", "-fno-fast-math", "-ffp-contract=off",
                        str(SOURCE), "-o", str(out)], check=True)
        out.replace(exe)
    return exe


def digest(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def native(exe: Path, snapshot: Path, witness: Path, *, steps: int | None = None,
           mode: str = "dual", orders: bool = False) -> tuple[dict, str, float]:
    if orders and steps is not None:
        raise ValueError("inspect order only during exact replay")
    action = "orders" if orders else "check" if steps is None else "make"
    args = [exe, action, snapshot, witness]
    if steps is not None:
        args.extend([str(steps), mode])
    t0 = time.perf_counter()
    p = subprocess.run(args, text=True, capture_output=True)
    dt = time.perf_counter() - t0
    if p.returncode:
        raise ValueError(p.stderr.strip() or f"native failure {p.returncode}")
    d = {}
    for line in p.stdout.splitlines():
        key, *words = line.split()
        if key in d:
            raise ValueError("duplicate native field")
        if key in BINNED + ("pre_min", "pre_max"):
            terms = [list(map(int, w.split(":"))) for w in words]
            d[key] = sum((m*F(2)**e for e, m in terms), F())
        else:
            (word,) = words
            d[key] = int(word)
    if tuple(d) != ORDER + (ORDER_EXTRA if orders else ()) or d["bits"] != 48:
        raise ValueError("unexpected verifier output")
    return d, p.stderr.strip(), dt


def root_up(x: int) -> int:
    q = math.isqrt(x)
    return q + (q*q != x)


def interval(lo: F, hi: F) -> list[str]:
    if hi < lo:
        raise ValueError("inconsistent interval")
    return [str(lo), str(hi)]


def classify(bounds: list[str]) -> str:
    lo, hi = map(F, bounds)
    return ("positive" if lo > 0 else "negative" if hi < 0
            else "zero" if lo == hi == 0 else "unresolved")


def certificate(d: dict) -> dict:
    # A,B,C are unscaled integer Gram entries of the two carriers.
    a, b, c = d["A"], d["B"], d["C"]
    if a < 0 or b < 0 or c*c > a*b:
        raise ValueError("invalid Gram matrix")
    t = root_up(a*b)
    unit = F(1, 1 << (2*d["bits"]))
    uu, vv, du, dv, cc, cz = (unit*d[k] for k in ("uu", "vv", "du", "dv", "cc", "cz"))
    ideal, storage_sq = d["ideal"], d["round"]
    # The unknowns x,y are <Qh,Qh> and <Qh,Qk>. They must obey the
    # simultaneous ellipse in WallLedgerCertificate. Marginal bounds are
    # rounded outwards once, using an integer square root.
    width = unit*a
    shift = vv - cc
    base = vv - cz
    split = (vv - ideal)/2
    middle = base + unit*c/2
    radius = unit*t/2
    dist = interval(max(F(), middle-radius), middle+radius)
    # Clip only with proven nonnegativity or the contraction of a projector.
    retained = interval(max(F(), cc-width)/2, min(cc, uu)/2)
    kinetic = interval(vv/2 - F(retained[1]), vv/2 - F(retained[0]))
    loss = interval(uu/2 - F(retained[1]), uu/2 - F(retained[0]))
    pressure = interval(max(F(), ideal - 2*F(retained[1])), ideal - 2*F(retained[0]))
    if min(uu, vv, du, dv, *(d[key] for key in BINNED)) < 0:
        raise ValueError("negative square")
    # The replay convention rounds subtraction and addition to binary32
    # separately, then stores binary16. There is only one unknown projected
    # energy shared by every stage.
    stages = {}
    prior = ideal
    for name, current, err in [
        ("sub32", d["after_sub"], d["err_sub"]),
        ("add32", d["after_add"], d["err_add"]),
        ("save16", vv, d["err_half"]),
    ]:
        excess = interval(current/2 - F(retained[1]), current/2 - F(retained[0]))
        stages[name] = {
            "energy": str(current/2),
            "work": str((current-prior)/2),
            "step_norm_sq": str(err),
            "kinetic_excess": excess,
            "sign": classify(excess),
        }
        prior = current
    if (sum(F(row["work"]) for row in stages.values()) != split
            or stages["save16"]["kinetic_excess"] != kinetic):
        raise ValueError("inconsistent stage ledger")
    return {
        "schema": "KASUMI wall ledger 1",
        "grid": {key: d[key] for key in ORDER[:6]+("components","rounded_rhs")},
        "mode": "dual" if d["dual"] else "single",
        "fixed": {
            "predicted_energy": str(uu/2),
            "saved_energy": str(vv/2),
            "saved_loss": str((uu-vv)/2),
            "predicted_divergence_sq": str(du),
            "rhs_discrepancy_sq": str(d["err_rhs"]),
            "saved_divergence_sq": str(dv),
            "unrounded_energy": str(ideal/2),
            "storage_energy_shift": str(split),
            "storage_distance_sq": str(storage_sq),
        },
        "regions": {
            "projected_energy": retained,
            "projected_loss": loss,
            "kinetic_excess": kinetic,
            "pressure_error_sq": pressure,
            "stored_error_sq": dist,
        },
        "sign": classify(kinetic),
        "stages": stages,
        "ellipse": {"twice_kinetic_origin": str(shift), "distance_sq_origin": str(base),
                    "gram": [str(unit*a), str(unit*b), str(unit*c)],
                    "distance_radius_up": str(radius)},
    }


def report(d: dict, snapshot: Path, witness: Path) -> dict:
    result = certificate(d)
    # Bind the evaluation to all bytes, even unused channels. This is a
    # reproducibility check, not a claim about the provenance of the files.
    result["sha256"] = {"snapshot": digest(snapshot), "witness": digest(witness)}
    return result


def encoded(result: dict) -> bytes:
    return (json.dumps(result, sort_keys=True, indent=2)+"\n").encode()


def create(exe: Path, snapshot: Path, folder: Path, steps: int = 16,
           mode: str = "dual") -> tuple[dict, str, float]:
    if folder.exists():
        raise ValueError("choose a new certificate directory")
    folder.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=folder.parent) as tmp:
        witness = Path(tmp) / "trial.q48"
        d, notes, dt = native(exe, snapshot, witness, steps=steps, mode=mode)
        result = report(d, snapshot, witness)
        folder.mkdir()
        witness.replace(folder / witness.name)
        (folder / "report.json").write_bytes(encoded(result))
    return result, notes, dt


def validate_report(snapshot: Path, folder: Path, d: dict) -> dict:
    result = report(d, snapshot, folder / "trial.q48")
    expected = encoded(result)
    claim = folder / "report.json"
    if claim.stat().st_size != len(expected) or claim.read_bytes() != expected:
        raise ValueError("report or byte identity mismatch")
    return result


def verify(exe: Path, snapshot: Path, folder: Path) -> tuple[dict, float]:
    d, _, dt = native(exe, snapshot, folder / "trial.q48")
    return validate_report(snapshot, folder, d), dt


def verify_orders(exe: Path, snapshot: Path, folder: Path) -> tuple[dict, float]:
    """Identify uniform axis orders. Also allow arbitrary per-face choices."""
    d, _, dt = native(exe, snapshot, folder / "trial.q48", orders=True)
    r = validate_report(snapshot, folder, d)
    bad = [[d[k+"_"+j] for j in "xyz"] for k in ("left", "right")]
    lo, hi = d["pre_min"]/2, d["pre_max"]/2
    if not 0 <= lo <= d["after_add"]/2 <= hi:
        raise ValueError("inconsistent order envelope")
    saved = F(r["fixed"]["saved_energy"])
    kept = list(map(F, r["regions"]["projected_energy"]))
    excess = interval(lo-kept[1], hi-kept[0])
    sign = classify(excess)
    return {
        "schema": "KASUMI wall order 1",
        "sha256": r["sha256"],
        "faces": d["faces"],
        "mismatches_u_plus_pi_first": bad[0],
        "mismatches_u_minus_pj_first": bad[1],
        "uniform_axis_order_forced": all(x > 0 for row in bad for x in row),
        "ambiguous_before_save": d["ambiguous"],
        "per_face_energy": interval(lo, hi),
        "per_face_half_work": interval(saved-hi, saved-lo),
        "per_face_kinetic_excess": excess,
        "per_face_sign": sign,
        "per_face_reversal": {sign, r["sign"]} == {"positive", "negative"},
    }, dt


def contrast(result: dict, alpha: F, beta: F) -> dict:
    """Bound alpha*(2*kinetic_excess) + beta*stored_error_sq simultaneously."""
    diag = result["ellipse"]
    a, b, c = map(F, diag["gram"])
    u, v = F(diag["twice_kinetic_origin"]), F(diag["distance_sq_origin"])
    alpha, beta = F(alpha), F(beta)
    center = alpha*(u+a/2) + beta*(v+c/2)
    width_sq = a*(alpha**2*a+2*alpha*beta*c+beta**2*b)
    # Multiply by the denominator before taking an integer square root.
    # The extra dyadic scale makes the absolute outward rounding < 2^-96.
    num, den = width_sq.numerator, width_sq.denominator
    width = F(root_up((num*den) << 192), den << 96)
    if width**2 < width_sq:
        raise ValueError("underrounded support")
    x = sorted(2*alpha*F(x) for x in result["regions"]["kinetic_excess"])
    y = sorted(beta*F(y) for y in result["regions"]["stored_error_sq"])
    separate = x[0]+y[0], x[1]+y[1]
    hull = center-width/2, center+width/2
    bounds = interval(max(hull[0], separate[0]), min(hull[1], separate[1]))
    return {
        "quantity": "alpha * (2 * kinetic_excess) + beta * stored_error_sq",
        "alpha": str(alpha), "beta": str(beta),
        "gram_width_squared": str(width_sq), "gram_interval": interval(*hull),
        "separate_interval": interval(*separate), "intersection": bounds,
        "sign": classify(bounds),
    }


def sqrt_decimal_up(x: F) -> str:
    """Smallest nonnegative multiple of 10^-12 bounding a square root."""
    scale = 10**12
    num, den = x.numerator*scale**2, x.denominator
    q = math.isqrt(num//den)
    q += q*q*den < num
    return f"{q//scale}.{q%scale:012d}"


def velocity_caps(result: dict) -> dict:
    """Norm bounds for a unit-weight grid. None means a possibly zero denominator."""
    d_hi = F(result["regions"]["stored_error_sq"][1])
    norm_sq_lo = 2*F(result["regions"]["projected_energy"][0])
    count = result["grid"]["faces"]
    return {
        "l2": sqrt_decimal_up(d_hi),
        "rms_per_face": sqrt_decimal_up(d_hi/count) if count else None,
        "relative_l2": sqrt_decimal_up(d_hi/norm_sq_lo) if norm_sq_lo > 0 else None,
    }


def brief(result: dict) -> None:
    print(result["grid"], result["mode"], result["sign"])
    for key, (lo, hi) in result["regions"].items():
        print(f"{key:22s} lower {float(F(lo)): .9e} upper {float(F(hi)): .9e} "
              f"width {float(F(hi)-F(lo)):.3e}")
    print("velocity upper bounds", velocity_caps(result))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exe", type=Path, default=EXE)
    sub = parser.add_subparsers(dest="action", required=True)
    for name in ("make", "check", "orders", "contrast"):
        p = sub.add_parser(name)
        p.add_argument("snapshot", type=Path)
        p.add_argument("directory", type=Path)
        if name == "make":
            p.add_argument("--steps", type=int, default=16)
            p.add_argument("--mode", choices=("single", "dual"), default="dual")
        if name == "contrast":
            p.add_argument("alpha", type=F)
            p.add_argument("beta", type=F)
    args = parser.parse_args()
    exe = ensure_native(args.exe)
    if args.action == "contrast":
        result, _ = verify(exe, args.snapshot, args.directory)
        sys.stdout.buffer.write(encoded(contrast(result, args.alpha, args.beta)))
        return
    if args.action == "orders":
        result, _ = verify_orders(exe, args.snapshot, args.directory)
        sys.stdout.buffer.write(encoded(result))
        return
    if args.action == "make":
        result, notes, dt = create(exe, args.snapshot, args.directory, args.steps, args.mode)
        print(notes)
        print(f"native proposal and verification {dt:.3f} s")
    else:
        result, dt = verify(exe, args.snapshot, args.directory)
        print(f"verified without pressure solve in {dt:.3f} s (native stage)")
    brief(result)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        print(f"wall ledger: {error}", file=sys.stderr)
        sys.exit(1)
