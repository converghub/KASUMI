"""Recompute the four selected examples. Re-meshing can change low bits."""

import argparse
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from solvers.certify import contrast, replay
from solvers.steady import SPECS, solve

EXAMPLES = {
    "cylinder": (
        (3, -1),
        {
            "length": 2.0,
            "size": 0.85,
            "cx": 1.0,
            "cy": 0.475,
            "speed": 1.0,
            "nu": 0.0125,
        },
    ),
    "drag": (
        (1, 0),
        {
            "length": 1.5,
            "size": 0.9,
            "cx": 0.74,
            "cy": 0.5,
            "speed": 0.375,
            "nu": 0.125,
        },
    ),
    "cube-x": (
        (1, 0, 0),
        {
            "shape": "cuboid",
            "length": 1.0,
            "size": 0.6,
            "span": 0.6,
            "thickness": 0.6,
            "cx": 0.5,
            "cy": 0.53,
            "speed": 1.0,
            "nu": 0.05,
            "resolution": 2,
        },
    ),
    "cube-z": (
        (0, 0, 1),
        {
            "shape": "cuboid",
            "length": 1.0,
            "size": 0.45,
            "span": 0.45,
            "thickness": 0.45,
            "cx": 0.5,
            "cy": 0.47,
            "speed": 1.0,
            "nu": 0.025,
            "angle": 5.0,
        },
    ),
}


def run(out):
    for name, (coeff, values) in EXAMPLES.items():
        p = {q[0]: q[3] for q in SPECS["aero"]["parameters"]}
        p.update(height=1.0, width=1.0, cz=0.5, resolution=3)
        p.update(values)
        path = out / name
        path.mkdir(parents=True)
        report = solve("aero", p, path, lambda *_: None)
        for f, data in (("parameters", p), ("report", report)):
            (path / (f + ".json")).write_text(
                json.dumps(data, indent=2, ensure_ascii=False, allow_nan=False) + "\n"
            )
        c = dict(zip(("force_" + x for x in "xyz"), coeff))
        g = replay(path)
        m = replay(path, moments=True)
        vals = [contrast(g, c), contrast(g, c, lift=True), contrast(m, c)]
        print(name, [(float(a), float(b - a)) for a, b in vals], flush=True)
        print(
            [
                row
                for row in report["checks"]
                if not (row[1] <= row[3] if row[2] == "<=" else row[1] >= row[3])
            ],
            flush=True,
        )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="a new directory")
    run(parser.parse_args().output)
