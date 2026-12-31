"""Byte-for-byte replay of a standalone measurement inversion."""

import io
import json
from fractions import Fraction
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

from .impact_interval import I
from .survey_exchange import TABLE_LIMIT, analyze_parsed, parse, recovery_csv, table
from .survey_grid import Grid
from .survey_hull import solve
from .survey_hull_lean import certificate
from .survey_inverse import LABELS, LAYOUTS

_FILES = {
    "observations.csv",
    "target.json",
    "report.json",
    "intervals.json",
    "recovery.csv",
    "joint.csv",
    "joint.json",
    "Proof.lean",
}


def read(path, limit=TABLE_LIMIT):
    if path.is_symlink() or not path.is_file():
        raise ValueError("通常のファイルを指定してください。")
    with path.open("rb") as f:
        raw = f.read(limit + 1)
    if len(raw) > limit:
        raise ValueError(f"{path.name} のファイルが大きすぎます。")
    return raw


def _payload(obj):
    return (
        json.dumps(obj, ensure_ascii=False, allow_nan=False, indent=2) + "\n"
    ).encode()


def _wire(v):
    if isinstance(v, I):
        return [str(v.lo), str(v.hi)]
    if isinstance(v, Fraction):
        return str(v)
    if isinstance(v, dict):
        return {k: _wire(x) for k, x in v.items()}
    if isinstance(v, (tuple, list)):
        return [_wire(x) for x in v]
    return v


def _joint_table(joint, T, mode, d):
    return table(
        (
            "component",
            "name",
            "estimate",
            "abs_error",
            "minimax_lower",
            "lower",
            "upper",
            "exact_minimax_before_rounding",
            "compatibility",
            "mode",
            "duration",
            "layers",
            "steps",
            "sweeps",
        ),
        [
            [
                k,
                LABELS[k],
                entry["value"],
                entry["radius"],
                "" if entry["lower"] is None else entry["lower"],
                *entry["bounds"],
                int(entry["optimal"]),
                joint["kind"],
                mode,
                T,
                *d.array(),
            ]
            for k, entry in joint["estimates"].items()
        ],
    )


def bundle(raw, target):
    mode, T, d, data = parse(raw, target)
    report, exact = analyze_parsed(mode, T, d, data)
    joint, witness = solve(T, d, mode, data)
    lean = certificate(mode, T, d, data, joint, witness)
    prior = report["compatibility"]["kind"]
    kind = joint["kind"]
    if (kind == "compatible" and report["inconsistent"]) or (
        kind == "excluded" and prior == "compatible"
    ):
        raise ArithmeticError("二つの区間検査の結論が矛盾しています。")
    if kind == "excluded" and not report["inconsistent"]:
        report["inconsistent"] = ["測定区間と加熱条件の同時成立"]
        report["status"] = "inconsistent"
        exact["inconsistent"] = report["inconsistent"]
        exact["status"] = report["status"]
    if report["inconsistent"] and joint["estimates"]:
        # An independent impossibility test takes precedence over a conditional
        # bound on the outer region. Never advertise that bound as usable.
        joint = {**joint, "estimates": {}}
    report["joint"] = {**joint, "duration": str(T)}
    evidence = {
        "format": "kasumi-joint-1",
        "mode": mode,
        "channels": LAYOUTS[mode],
        "duration": T,
        "grid": d.array(),
        "kind": kind,
        **witness,
    }
    return report, {
        "observations.csv": raw,
        "target.json": _payload(report["grid"]),
        "report.json": _payload(report),
        "intervals.json": _payload(exact),
        "recovery.csv": recovery_csv(report, exact["duration"][0]),
        "joint.csv": _joint_table(joint, T, mode, d),
        "joint.json": _payload(_wire(evidence)),
        "Proof.lean": lean,
    }


def archive(files):
    data = io.BytesIO()
    with ZipFile(data, "w") as z:
        for name in sorted(_FILES):
            z.writestr(ZipInfo(name), files[name], compress_type=ZIP_DEFLATED)
    return data.getvalue()


def run(src, out, layers, steps, sweeps):
    grid = None
    if any(v is not None for v in (layers, steps, sweeps)):
        grid = Grid(layers, steps, sweeps)
    report, files = bundle(read(src), grid)
    out.mkdir(mode=0o700, parents=True, exist_ok=False)
    for name, data in files.items():
        with (out / name).open("xb") as f:
            f.write(data)
    return report


def verify(folder):
    if (
        folder.is_symlink()
        or not folder.is_dir()
        or {p.name for p in folder.iterdir()} != _FILES
    ):
        raise ValueError("測定結果のファイル構成が一致しません。")
    config = json.loads(read(folder / "target.json", 256))
    if type(config) is not list or len(config) != 3:
        raise ValueError("復元先の指定を確認してください。")
    report, files = bundle(read(folder / "observations.csv"), Grid(*config))
    for name, data in files.items():
        if read(folder / name, len(data)) != data:
            raise ValueError(f"{name} が再計算と一致しません。")
    return report
