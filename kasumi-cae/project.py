"""A saved, replayable KASUMI case."""

from __future__ import annotations

import csv
import hashlib
import json
import os
import platform
import re
from datetime import UTC, datetime
from importlib.metadata import version
from math import isfinite
from pathlib import Path
from time import perf_counter

from solvers import arc, coupled, impact, shock, steady, water

UNSTEADY = {
    "water": water,
    "shock": shock,
    "impact": impact,
    "arc": arc,
    "coupled": coupled,
}

ROOT = Path(__file__).resolve().parent
SPECS = {
    key: spec
    | {"integers": [row[0] for row in spec["parameters"] if type(row[3]) is int]}
    for key, spec in (steady.SPECS | {k: v.SPEC for k, v in UNSTEADY.items()}).items()
}
EXTENSIONS = {
    "solid": (".step", ".stp", ".stl", ".obj"),
    "profile": (".csv", ".txt", ".dat"),
}
MAX_BYTES = 24 * 1024**2
ID = re.compile(r"[0-9]{8}-[0-9]{6}-[a-f0-9]{12}")


def now():
    return datetime.now(UTC).isoformat(timespec="seconds")


def digest(path):
    with Path(path).open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def source_info():
    """Fingerprint solver sources even when there is no Git checkout."""
    transport = ROOT.parent / "kasumi-transport"
    src = [
        *ROOT.glob("*.py"),
        *ROOT.glob("solvers/*.py"),
        *ROOT.glob("solvers/*.mm"),
        *ROOT.glob("solvers/*.cpp"),
        *ROOT.glob("solvers/*.hpp"),
        ROOT / "Makefile",
        ROOT / "requirements.txt",
    ]
    for suffix in ("h", "hpp", "metalh", "metal"):
        src.extend(
            p for p in transport.glob("*." + suffix) if "cluster" not in p.name.lower()
        )
    return {p.relative_to(ROOT.parent).as_posix(): digest(p) for p in sorted(src)}


def store(path, data):
    path = Path(path)
    tmp = path.with_suffix(".part")
    tmp.write_text(
        json.dumps(data, ensure_ascii=False, allow_nan=False, indent=2) + "\n",
        encoding="utf-8",
    )
    os.replace(tmp, path)


def load(path):
    return json.loads(Path(path).read_text(encoding="utf-8"))


def select(key, number=0):
    if not isinstance(key, str) or key not in SPECS:
        raise ValueError("解析の種類を確認してください。")
    spec = SPECS[key]
    if type(number) is not int or not 0 <= number < len(spec["presets"]):
        raise ValueError("例題番号が範囲外です。")
    defaults = {row[0]: row[3] for row in spec["parameters"]}
    return defaults | spec["presets"][number]["values"]


def saved_parameters(key, p):
    """Upgrade old water inputs in memory. Keep the original receipt intact."""
    if key == "water" and isinstance(p, dict) and "substeps" not in p:
        return p | {"substeps": 1}
    return p


def checked(key, p):
    if not isinstance(key, str) or key not in SPECS or not isinstance(p, dict):
        raise ValueError("解析の種類と条件を確認してください。")
    p = saved_parameters(key, p)
    expected = {item[0] for item in SPECS[key]["parameters"]}
    if p.keys() != expected:
        raise ValueError(
            "項目の不足または未知の入力があります。例題から条件を読み直してください。"
        )
    values = {}
    for k, label, unit, default, lo, hi, _, group in SPECS[key]["parameters"]:
        v = p[k]
        if isinstance(lo, dict):
            if not isinstance(v, str) or v not in lo:
                raise ValueError(f"{label}を選んでください。")
        elif (
            type(v) not in (int, float)
            or not lo <= v <= hi
            or not isfinite(v)
            or (type(default) is int and v != int(v))
        ):
            digits = "の整数" if type(default) is int else ""
            raise ValueError(
                f"{label}は {lo:g}〜{hi:g} {unit}{digits}で指定してください。"
            )
        values[k] = type(default)(v)
    if key in steady.SPECS:
        steady.validate(key, values)
    else:
        UNSTEADY[key].validate(values)
    return values


def geometry(p, suffix, payload):
    """Normalize local geometry names. Never retain the source path."""
    shape = p.get("shape")
    if shape not in EXTENSIONS:
        if payload is not None:
            raise ValueError("選択した形状ではファイルを使用しません。")
        return None
    if (
        not isinstance(suffix, str)
        or suffix.lower() not in EXTENSIONS[shape]
        or not payload
    ):
        raise ValueError("選択した形状に合うファイルを指定してください。")
    if len(payload) > MAX_BYTES or (shape == "profile" and len(payload) > 128 * 1024):
        raise ValueError("立体は24 MiB、輪郭は128 KiB以下にしてください。")
    return "model" + suffix.lower()


def check_label(label):
    if (
        not isinstance(label, str)
        or len(label) > 80
        or any(not c.isprintable() for c in label)
    ):
        raise ValueError("解析名は改行を含めず80文字以内にしてください。")


def create(folder, key, p, label="", suffix="", payload=None, study=None):
    values = checked(key, p)
    model = geometry(values, suffix, payload)
    check_label(label)
    folder.mkdir(parents=True, mode=0o700)
    if model:
        (folder / model).write_bytes(payload)
    doc = {
        "version": 1,
        "model": key,
        "label": label.strip() or SPECS[key]["title"],
        "parameters": values,
        "geometry": model,
        "study": study,
        "created": now(),
    }
    if model:
        doc["geometry_sha256"] = digest(folder / model)
    store(folder / "case.json", doc)
    return doc


def read_geometry(folder, doc):
    file = doc.get("geometry")
    if not file:
        return "", None
    if not isinstance(file, str) or not re.fullmatch(
        r"model\.(step|stp|stl|obj|csv|dat|txt)", file
    ):
        raise ValueError("形状ファイル名が不正です。")
    path = folder / file
    if path.is_symlink() or not path.is_file() or path.stat().st_size > MAX_BYTES:
        raise ValueError("解析の形状ファイルが見つからないか、形式が不正です。")
    payload = path.read_bytes()
    if hashlib.sha256(payload).hexdigest() != doc.get("geometry_sha256"):
        raise ValueError("元の形状とファイルが一致しません。")
    return path.suffix, payload


def acceptable(row):
    _, value, relation, limit, _ = row
    if relation not in ("<=", ">=") or not isfinite(value) or not isfinite(limit):
        raise ValueError("検査値・基準の指定が不正です。")
    return value <= limit if relation == "<=" else value >= limit


def summary(result):
    missed = [row[0] for row in result["checks"] if not acceptable(row)]
    return {
        "missed": missed,
        "count": len(result["checks"]),
        "passed": not missed and bool(result["checks"]),
    }


def environment(key):
    info = {
        "python": platform.python_version(),
        "platform": platform.system(),
        "machine": platform.machine(),
        "dependencies": {
            n: version(n)
            for n in (
                "numpy",
                "scipy",
                "netgen-mesher",
                "netgen-occt",
                "shapely",
                "trimesh",
                "rtree",
            )
        },
    }
    if key == "water":
        info["binaries"] = {
            f: digest(ROOT / "build" / "water" / f)
            for f in ("solver", "transport.metallib")
        }
    if key == "coupled":
        native = ROOT / "build" / "grid-moments.dylib"
        info["binaries"] = {native.name: digest(native)} if native.is_file() else {}
    return info


def axis_info(folder, report):
    """Verify field shapes and monotone axes without replacing masked samples."""
    import numpy as np

    dim = max(2, report["dim"])
    with np.load(folder / "fields.npz", allow_pickle=False) as data:
        axes = [data[k] for k in "xyz"[:dim]]
        if any(
            v.ndim != 1
            or len(v) < 2
            or not np.isfinite(v).all()
            or not np.all(np.diff(v) > 0)
            for v in axes
        ):
            raise RuntimeError("座標軸の昇順または値に異常があります。")
        shape = tuple(map(len, reversed(axes)))
        for key, *_ in report["fields"]:
            v = data[key]
            if v.shape != shape or np.isinf(v).any() or not np.isfinite(v).any():
                raise RuntimeError(f"出力場 {key} が不正です。")
        return [[len(a), float(a[0]), float(a[-1])] for a in axes]


def datafiles(folder):
    # Exclude transient progress and streams, which change after the receipt.
    return sorted(
        f
        for f in folder.iterdir()
        if f.is_file()
        and not f.is_symlink()
        and (
            f.suffix
            in {".csv", ".json", ".vtk", ".vtu", ".npz", *sum(EXTENSIONS.values(), ())}
            or f.name in {"arc-material.lean", "arc-survey.lean"}
        )
        and f.name not in ("progress.json", "receipt.json")
        and not f.name.startswith(".")
    )


def verify(folder):
    """Check output hashes and replay the applicable numerical certificates."""
    folder = Path(folder)
    receipt = load(folder / "receipt.json")
    if {p.name: digest(p) for p in datafiles(folder)} != receipt["files"]:
        raise ValueError("記録後に結果ファイルが変更されたか、不足しています。")
    case = load(folder / "case.json")
    suffix, payload = read_geometry(folder, case)
    report = load(folder / "report.json")
    if (
        summary(report) != report["quality"]
        or axis_info(folder, report) != report["axes"]
    ):
        raise ValueError("検査記録と出力が一致しません。")
    steady_case = case["model"] in steady.SPECS
    if case["model"] == "impact":
        from solvers.impact_report import replay as replay_impact

        replay_impact(checked("impact", case["parameters"]), folder, report)
    elif "impact" in report or "impact-intervals.json" in receipt["files"]:
        raise ValueError("連成衝撃の記録と解析の種類が一致しません。")
    if case["model"] == "arc":
        from solvers.arc_report import replay as replay_arc

        replay_arc(checked("arc", case["parameters"]), folder, report)
    elif (
        "arc" in report
        or {"arc-intervals.json", "arc-material.lean", "arc-survey.lean"}
        & receipt["files"].keys()
    ):
        raise ValueError("円弧界面の記録と解析の種類が一致しません。")
    if case["model"] == "coupled":
        from solvers.coupled_report import replay as replay_coupled

        params = checked("coupled", case["parameters"])
        file = geometry(params, suffix, payload)
        if file:
            params["_geometry"] = str(folder / file)
        files = {
            "case.json",
            "report.json",
            "metrics.csv",
            "checks.csv",
            "coupled-grid.txt",
            "coupled-ledger.json",
            "coupled.vtk",
            "coupled-heat.csv",
            "coupled-motion.csv",
            *(name for name, _ in report["frames"]),
        }
        if file:
            files.add(file)
        if report["coupled"].get("encounter") is not None:
            files.add("coupled-contact.npz")
        if files != receipt["files"].keys():
            raise ValueError("三相格子の記録ファイルの一覧が一致しません。")
        duration = report.get("elapsed")
        if type(duration) not in (float, int) or not isfinite(duration) or duration < 0:
            raise ValueError("三相格子の計算時間が不正です。")
        replay_coupled(params, folder, report)
    elif "coupled" in report or any(f.startswith("coupled") for f in receipt["files"]):
        raise ValueError("三相格子の記録と解析の種類が一致しません。")
    if steady_case:
        from solvers.certify import displayed, replay
        from solvers.recovery import axes
        from solvers.steady_report import certificate_metrics

        base = replay(folder)
        update = replay(folder, moments=True)
        if report["certificate"] != displayed(base, update):
            raise ValueError("射影区間と表示用データが異なります。")
        recovered = axes(update, case["parameters"])
        expected = certificate_metrics(
            report["certificate"], recovered, case["parameters"]
        )
        keys = {row[0] for row in expected}
        actual = [
            row
            for row in report["metrics"]
            if row[0] in keys
            or row[0].startswith(("ideal_rt_", "force_", "lift_force_", "p2_force_"))
        ]
        if report["recovered"] != recovered or actual != expected:
            raise ValueError("射影の上限・反力寄与の丸め先と表示用データが異なります。")
    if case["model"] == "thermal":
        from fractions import Fraction

        import numpy as np

        from solvers.extrema import exact_range
        from solvers.steady_report import directed

        with (
            np.load(folder / "temperature.npz", allow_pickle=False) as coeff,
            np.load(folder / "projection.npz", allow_pickle=False) as mesh,
        ):
            t = case["parameters"]["Tin"]
            if not np.array_equal(coeff["absolute"], coeff["rise"] + t):
                raise ValueError("保存した温度と温度上昇が対応しません。")
            a = exact_range(mesh["nodes"], coeff["absolute"])
            b = tuple(
                q + Fraction(t) for q in exact_range(mesh["nodes"], coeff["rise"])
            )
        limits = {"absolute": list(map(str, a)), "rise": list(map(str, b))}
        metric = {r[0]: r[-1] for r in report["metrics"]}
        if (
            min(a[0], b[0]) <= 0
            or report.get("temperature_range") != limits
            or metric.get("min_P2") != directed(min(a[0], b[0]), False)
            or metric.get("max_P2") != directed(max(a[1], b[1]), True)
        ):
            raise ValueError("要素内の温度範囲が記録と異なります。")
    return dict(
        files=len(receipt["files"]),
        graph=steady_case,
        **({"impact": True} if case["model"] == "impact" else {}),
        **({"arc": True} if case["model"] == "arc" else {}),
        **({"coupled": True} if case["model"] == "coupled" else {}),
        same_sources=receipt.get("sources") == source_info(),
        **summary(report),
    )


def execute(folder, progress):
    """Run in a separate process. A failed check remains in the saved report."""
    folder = Path(folder).resolve()
    cfg = load(folder / "case.json")
    key = cfg["model"]
    p = checked(key, cfg["parameters"])
    src = source_info()
    info = environment(key)
    suffix, payload = read_geometry(folder, cfg)
    file = geometry(p, suffix, payload)
    if file:
        p["_geometry"] = str(folder / file)
    start = perf_counter()
    if key in steady.SPECS:
        report = steady.solve(key, p, folder, progress)
    else:
        report = UNSTEADY[key].solve(p, folder, progress)
    report["quality"] = summary(report)
    report["axes"] = axis_info(folder, report)
    by_id = {m[0]: m for m in report["metrics"]}
    if len(by_id) != len(report["metrics"]) or SPECS[key]["primary"] not in by_id:
        raise RuntimeError("評価量の識別子に重複または不足があります。")
    report["primary"] = by_id[SPECS[key]["primary"]]
    for name, headers, rows in [
        ("metrics", ["id", "name", "unit", "value"], report["metrics"]),
        (
            "checks",
            ["name", "value", "test", "limit", "unit", "passed"],
            [[*c, acceptable(c)] for c in report["checks"]],
        ),
    ]:
        with (folder / (name + ".csv")).open(
            "w", newline="", encoding="utf-8-sig"
        ) as f:
            writer = csv.writer(f, lineterminator="\n")
            writer.writerow(headers)
            writer.writerows(rows)
    report["elapsed"] = perf_counter() - start
    store(folder / "report.json", report)
    if src != source_info():
        raise RuntimeError(
            "実行中に計算コードが変更されました。もう一度実行してください。"
        )
    store(
        folder / "receipt.json",
        {
            "finished": now(),
            "sources": src,
            "environment": info,
            "files": {p.name: digest(p) for p in datafiles(folder)},
        },
    )
    return report
