"""Third-order endpoint enclosures for the two-coordinate lake.

Run after solvers.duo with python -m solvers.duo_precision build/duo.
The original swept boxes supply the third derivative remainders. No work
identity, reference solution or fit to the endpoint enters the update.
"""

import argparse
import io
import json
from pathlib import Path

from . import duo, material_step
from .medium import ticks
from .sweep_box import ONE, Box


def _step(left, window, h, coeff):
    # Edge speed starts at zero. Strictly negative acceleration on every
    # swept box proves compression at every positive time. Accumulated heat
    # starts at zero and its derivative is nonnegative by the five rate laws.
    speed = duo.rates(window, coeff)
    if (speed[2] + 2 * speed[3]).hi >= 0:
        raise ValueError("edge compression not certified")
    return material_step.taylor(left, window, h, coeff, duo.rates, speed)


def refine(data, trace: bytes):
    """Reproduce the original witness before using any of its boxes."""
    n = data["steps"]
    if type(n) is not int or n != len(trace.splitlines()):
        raise ValueError("wrong step count")
    raw = io.StringIO()
    expected = duo.run(n, data["alpha"], trace=raw)
    if raw.getvalue().encode("ascii") != trace or json.dumps(
        data, sort_keys=True
    ) != json.dumps(expected, sort_keys=True):
        raise ValueError("coarse run mismatch")

    h = Box(*expected["step"])
    coeff = tuple(Box(*w) for w in expected["moments"])
    state = duo.START
    frames = [duo.record(state, coeff)]
    endpoints = []
    for line in trace.splitlines():
        i, window, _ = json.loads(line)
        state = _step(state, tuple(Box(*w) for w in window), h, coeff)
        endpoints.append(ticks(state))
        if i % (n // 16) == 0:
            frames.append(duo.record(state, coeff))
    return dict(expected, order=3, frames=frames, endpoints=endpoints)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory", type=Path)
    base = p.parse_args().directory
    data = json.loads((base / "duo.json").read_text(encoding="ascii"))
    result = refine(data, (base / "panels.jsonl").read_bytes())
    (base / "precision.json").write_text(
        json.dumps(result, sort_keys=True, separators=(",", ":")) + "\n",
        encoding="ascii",
    )
    final = result["frames"][-1]
    print("Approximate display of refined intervals in precision.json")
    for name in ("center", "edge", *duo.KEYS[4:9], "balance"):
        print(name, *(f"{v / ONE:.13g}" for v in final[name]))
    print("surface radius", final["surfaceRadius"] / ONE)


if __name__ == "__main__":
    main()
