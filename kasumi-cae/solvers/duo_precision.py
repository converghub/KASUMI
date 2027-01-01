"""Third-order endpoint enclosures for the two-coordinate lake.

Run after solvers.duo with python -m solvers.duo_precision build/duo.
The original swept boxes supply the third derivative remainders. No work
identity, reference solution or fit to the endpoint enters the update.
"""

import argparse
import io
import json
from dataclasses import dataclass
from pathlib import Path

from . import duo
from .medium import ZERO, ticks
from .sweep_box import ONE, Box


@dataclass(frozen=True, slots=True)
class _Jet:
    """Real interval extension of a value and its two time derivatives."""

    value: Box
    d: Box
    dd: Box = ZERO

    def __neg__(self):
        return _Jet(-self.value, -self.d, -self.dd)

    def __add__(self, other):
        if isinstance(other, _Jet):
            return _Jet(self.value + other.value, self.d + other.d, self.dd + other.dd)
        return _Jet(self.value + other, self.d, self.dd)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        if isinstance(other, _Jet):
            return _Jet(
                self.value * other.value,
                self.d * other.value + self.value * other.d,
                self.dd * other.value + 2 * self.d * other.d + self.value * other.dd,
            )
        return _Jet(self.value * other, self.d * other, self.dd * other)

    __rmul__ = __mul__

    def __truediv__(self, other):
        if isinstance(other, _Jet):
            z = self.value / other.value
            d = (self.d - z * other.d) / other.value
            return _Jet(z, d, (self.dd - 2 * d * other.d - z * other.dd) / other.value)
        return _Jet(self.value / other, self.d / other, self.dd / other)

    def __pow__(self, n):
        if n != 2:
            return NotImplemented
        return _Jet(
            self.value**2,
            2 * self.value * self.d,
            2 * (self.d**2 + self.value * self.dd),
        )

    def sqrt(self):
        z = self.value.sqrt()
        d = self.d / (2 * z)
        return _Jet(z, d, (self.dd - 2 * d**2) / (2 * z))

    def positive_part(self):
        # Use the analytic extension of the compressive branch, even if the
        # coarse box straddles zero. _step checks the branch along the solution.
        return self


def _second(state, first, coeff):
    path = tuple(_Jet(x, v) for x, v in zip(state, first, strict=True))
    return tuple(w.d for w in duo.rates(path, coeff))


def _step(left, window, h, coeff):
    # Edge speed starts at zero. Strictly negative acceleration on every
    # swept box proves compression at every positive time. Accumulated heat
    # starts at zero and its derivative is nonnegative by the five rate laws.
    speed = duo.rates(window, coeff)
    if (speed[2] + 2 * speed[3]).hi >= 0:
        raise ValueError("edge compression not certified")
    accel = _second(window, speed, coeff)
    path = tuple(_Jet(x, d, q) for x, d, q in zip(window, speed, accel, strict=True))
    third = tuple(w.dd for w in duo.rates(path, coeff))

    first = duo.rates(left, coeff)
    second = _second(left, first, coeff)
    # Apply scalar Taylor's theorem component by component. No common
    # intermediate time is required for the eleven remainder values.
    return tuple(
        x + h * d + h**2 * q / 2 + h**2 * h * j / 6
        for x, d, q, j in zip(left, first, second, third, strict=True)
    )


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
