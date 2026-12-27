"""Read the published numerical tables without importing the solvers.

Check file coverage, screens, CSV round trips and the word implied by
each archived pair of rational endpoints. Does not rerun a PDE solver.
"""

import csv
import hashlib
import json
import math
from collections import Counter
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "evidence"


def require(test, where):
    if not test:
        raise ValueError(f"Inconsistent evidence: {where}")


def distinct(items):
    result = dict(items)
    require(len(result) == len(items), "repeated JSON key")
    return result


def read(path):
    data = json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=distinct)
    # Reject NaN, infinities and exponents overflowing binary64.
    json.dumps(data, allow_nan=False)
    return data


def failed(checks):
    require(checks, "missing checks")
    result = []
    for row in checks:
        _, value, op, limit, _ = row
        require(op in ("<=", ">="), row)
        if not (value <= limit if op == "<=" else value >= limit):
            result.append(row)
    return result


STEADY = [
    "case",
    "status",
    "cells",
    "cd",
    "cl",
    "tap",
    "stress_gap_pct",
    "dfg_cd",
    "dfg_cl",
    "dfg_tap",
    "dp",
    "theory",
    "dp_gap",
    "qvisc",
    "wall_exact",
    "rms",
    "div_old",
    "div_new",
    "projection_bound",
    "force_x",
    "lift_force_x",
    "p2_force_x",
    "p2_input",
    "p2_actual",
]
OUTLET = [
    "preset",
    "shape",
    "cells",
    "outlet_faces",
    "lo",
    "hi",
    "area",
    "signed_gap",
    "ms",
]


def table(stream, header):
    rows = csv.DictReader(stream, strict=True)
    require(rows.fieldnames == header, "unexpected CSV columns")
    records = list(rows)
    require(
        all(None not in r and None not in r.values() for r in records), "ragged CSV"
    )
    return records


def check_words(record, values):
    axes = record["recovered"]
    if record["model"] == "aero":
        require(set(axes) in (set("xy"), set("xyz")), "missing force")
    for axis, v in axes.items():
        lo, hi = map(Fraction, v["interval"])
        stored = Fraction(v["written"])
        require(lo <= hi, "empty interval")
        require(float(stored).hex() == v["written_hex"], "written word")
        # Monotonicity is enough for a closed interval in a single cell.
        # hex() also distinguishes +0 from -0.
        require(
            float(lo).hex() == float(hi).hex() == v["ideal_hex"] == v["value"].hex(),
            "recovered word",
        )
        require(
            max(abs(stored - lo), abs(stored - hi))
            <= Fraction(values["p2_force_" + axis]),
            "SI force bound",
        )
        require(values["ideal_rt_" + axis].hex() == v["ideal_hex"], "SI force readout")
        nearest = v["nearest"]
        a, b = map(Fraction, nearest["range"])
        require(a <= stored <= b and nearest["state"] == "nearest", "tie envelope")
    return len(axes)


def steady(group, expected):
    folder = DATA / group
    with (folder / "results.csv").open(newline="") as f:
        rows = table(f, STEADY)
    require(
        sorted(row["case"] for row in rows)
        == sorted(p.stem for p in folder.glob("*.json")),
        group,
    )
    counts = Counter()
    words = 0
    for row in rows:
        case = row.pop("case")
        status = row.pop("status")
        doc = read(folder / (case + ".json"))
        values = {}
        if "error" in doc:
            require(
                case == "cuboid-x5-4-0" and "格子が大きすぎます" in doc["error"], case
            )
            actual = "error"
        else:
            actual = "miss" if failed(doc["checks"]) else "ok"
            values = distinct([(r[0], r[-1]) for r in doc["metrics"]])
            words += check_words(doc, values)
            values["stress_gap_pct"] = next(
                (r[1] for r in doc["checks"] if r[0].startswith("弱形式")), None
            )
        require(status == actual, case)
        for key, value in row.items():
            require(
                (float(value) if value else None) == values.get(key), f"{case} {key}"
            )
        counts[actual] += 1
    require(counts == Counter(dict(zip(("ok", "miss", "error"), expected))), group)
    print(group, dict(counts), "force components", words)
    return words


def transient(path, total, misses):
    data = read(path)
    require(len(data) == total, path)
    count = 0
    for name, doc in data.items():
        bad = failed(doc["checks"])
        require(bad == doc["failed"], name)
        count += bool(bad)
    require(count == misses, path)
    print(path.parent.name, total - count, "met,", count, "missed")
    return data


def water():
    folder = DATA / "water"
    data = transient(folder / "results.json", 22, 6)
    checks = read(folder / "direct-check.json")
    for name, unit in (
        ("force", "N"),
        ("moment", "Nm"),
        ("pressure", "Pa"),
        ("residual", "mps"),
    ):
        require(0 <= checks[f"{name}_{unit}"] <= checks[f"{name}_bound_{unit}"], name)
    gaps = read(folder / "centre-gaps.json")
    require(len(gaps) == len({tuple(r["cases"]) for r in gaps}) == 18, "gap coverage")
    for row in gaps:
        require(row["gap_m"] >= 0 and set(row["cases"]) <= data.keys(), row)
    lines = (folder / "sources.sha256").read_text().splitlines()
    require(len(lines) == 16, "water source list")
    for line in lines:
        digest, name = line.split("  ")
        source = (ROOT.parent / name).resolve()
        require(source.is_relative_to(ROOT.parent), name)
        require(hashlib.sha256(source.read_bytes()).hexdigest() == digest, name)


def outlet():
    with (DATA / "outlet.csv").open(newline="") as f:
        rows = table(f, OUTLET)
    expected = {
        f"{k}{i}"
        for k, n in (("aero", 8), ("pipe", 4), ("thermal", 4))
        for i in range(n)
    }
    require(
        len(rows) == len(expected) and {r["preset"] for r in rows} == expected, "outlet"
    )
    for row in rows:
        lo, hi, area, gap = (float(row[k]) for k in ("lo", "hi", "area", "signed_gap"))
        require(0 <= lo <= hi and 0 < area <= 1 and 0 <= gap < 4.45e-16, row)
        require(
            100 * (hi - lo) / area < 2.33e-8 and math.isfinite(float(row["ms"])), row
        )
    print("outlet", len(rows), "intervals")


if __name__ == "__main__":
    counts = {
        "steady": (16, 9, 0),
        "local": (5, 6, 1),
        "edges": (4, 2, 0),
        "cad": (1, 4, 0),
    }
    require(sum(steady(k, v) for k, v in counts.items()) == 92, "force components")
    transient(DATA / "shock/study.json", 47, 16)
    water()
    outlet()
