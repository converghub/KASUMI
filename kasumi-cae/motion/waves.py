"""How a shock run reached its saved state, for playback.

The solver repeats the same steps from the saved inputs. Some of its states go
to a hidden file that the receipt and the exported bundle ignore. The last
state must equal the saved one, otherwise the replay is discarded.

The gas, liquid and solid impact has a closed solution. It is evaluated again
at the times that the picture needs and nothing is stored.
"""

import functools
import json
import os
from itertools import pairwise
from pathlib import Path

import project as pr
from solvers import shock
from solvers.shock_report import Output

NAME = ".waves.npz"


class Enough(Exception):
    """The run has reached its end. What follows only evaluates it."""


class Replay(Output):
    def __init__(self, p, progress):
        super().__init__(p, None, progress)
        # A front moves by one to two cells from one kept state to the next.
        self.count = min(160, max(60, p["nx"] // (2 if p["case"] == "tube" else 3)))
        self.kept, self.latest = [], None

    def watch(self, time, w):
        self.latest = (time, w)
        if not self.kept:
            self.keep()

    def keep(self):
        self.kept.append((self.latest[0], self.latest[1].astype("<f4")))

    def update(self, fraction, msg):
        if fraction >= len(self.kept) / self.count or fraction >= 1:
            self.keep()
            self.progress(fraction)
        if fraction >= 1:
            raise Enough


def inputs(folder):
    return shock.validate(dict(pr.load(Path(folder) / "case.json")["parameters"]))


def fields(p, w, x, y):
    """The fields of one state, with the solver's own names and units."""
    out = Output(p, None, None)
    out.states(w, x, y)
    return out.arrays


def build(folder, progress=lambda share: None):
    import numpy as np

    from solvers.shock_cases import tube, vortex

    folder = Path(folder)
    p = inputs(folder)
    replay = Replay(p, progress)
    try:
        {"tube": tube, "vortex": vortex}[p["case"]](replay)
    except Enough:
        pass
    n = p["nx"]
    x = (np.arange(n) + 0.5) / n
    with np.load(folder / "fields.npz", allow_pickle=False) as saved:
        y = saved["y"] / replay.l
        last = fields(p, replay.latest[1], x, y)
        for k in ("pressure", "density", "ux", "uy"):
            if not np.array_equal(last[k], saved[k]):
                raise RuntimeError("再計算した流れが保存した結果と一致しません。")
    states = np.stack([w for _, w in replay.kept])
    # Sixteen bits of the range of each variable. Differences pack well.
    axes = (0, *range(2, states.ndim))
    low = states.min(axis=axes, keepdims=True).astype(float)
    step = np.maximum(states.max(axis=axes, keepdims=True) - low, 1e-30) / 65535
    whole = np.rint((states - low) / step).astype("<u2")
    whole[..., 1:] = np.diff(whole, axis=-1)
    part = folder / (NAME + ".part")
    with part.open("wb") as f:
        np.savez_compressed(
            f,
            time=np.array([t for t, _ in replay.kept]) * replay.time,
            whole=whole,
            low=low,
            step=step,
            y=y,
        )
    os.replace(part, folder / NAME)


def head(folder):
    import numpy as np

    with np.load(Path(folder) / NAME, allow_pickle=False) as data:
        return {"time": data["time"].tolist()}


@functools.lru_cache(maxsize=2)
def states(folder):
    import numpy as np

    with np.load(Path(folder) / NAME, allow_pickle=False) as data:
        whole = np.cumsum(data["whole"], axis=-1, dtype="<u2")
        return data["low"] + data["step"] * whole, data["y"]


def film(folder, names):
    """Fields at every kept time: their size and their values."""
    import numpy as np

    p = inputs(folder)
    kept, y = states(str(folder))
    x = (np.arange(p["nx"]) + 0.5) / p["nx"]
    rows = [fields(p, w, x, y) for w in kept]
    out = np.stack([[r[k] for r in rows] for k in names]).astype("<f4")
    return {"size": list(out.shape)}, [out]


# ---- gas, liquid and solid -------------------------------------------------
@functools.lru_cache(maxsize=4)
def solution(text):
    from solvers.impact_core import evaluate

    p = json.loads(text)
    return p, evaluate(p)[0]


def pulse(folder, names, count=9, inside=48):
    """The impact between its events, one block of samples per region.

    A region ends at a front or at a surface of a material. Its ends move at
    constant speed between two events, so the picture can place them exactly
    at any time between two rows.
    """
    import numpy as np

    from solvers import impact_fields as im

    case = pr.load(Path(folder) / "case.json")["parameters"]
    p, run = solution(json.dumps(case, sort_keys=True))
    events = [im.mid(v) for v in (run.start, run.arrival, run.finish)]
    events.insert(1, 0.0)
    rows, blocks = [], []
    for stage, (a, b) in enumerate(pairwise(events)):
        # A front starts with no width, so begin just after the event.
        tiny = 1e-7 * (b - a)
        for t in np.linspace(a + (tiny if stage else 0), b - tiny, count):
            t = float(t)
            at = im.positions(run, t)
            ends = [(k, float(v)) for k, v in im._boundaries(run, t, at)]
            data = im.samples(p, run, t, False)
            x, block = data["x"], []
            for (_, lo), (_, hi) in pairwise(ends):
                here = np.flatnonzero((x > lo) & (x <= hi))
                if len(here) < 2:
                    here = np.clip([here[0] - 1, here[0]] if len(here) else [0, 1], 0, None)
                want = lo + (hi - lo) * (np.arange(inside) + 0.5) / inside
                block.append(
                    [
                        [np.interp(want, x[here], line[here]) for line in data[k][0]]
                        for k in names
                    ]
                )
            rows.append(
                {
                    "time": t,
                    "stage": stage,
                    "names": [k for k, _ in ends],
                    "cuts": [v for _, v in ends],
                }
            )
            blocks.append(np.asarray(block, dtype="<f4"))
    info = {
        "rows": rows,
        "lines": blocks[0].shape[2],
        "inside": inside,
        "events": events,
        "fields": len(names),
    }
    return info, [b.ravel() for b in blocks]


# ---- a shock across layers with one curved surface --------------------------
def layers(folder, names, count=33, inside=64):
    """The crossing shock as profiles over the layers, ahead of it and behind.

    The closed solution is constant along the wave on each side of the front.
    Across the layers it depends on y alone. The height enters only through the
    curved surface between the first liquid and the gas. One profile per layer
    and side therefore holds the whole solution at one time.
    """
    import numpy as np

    from solvers import arc_fields

    p = pr.load(Path(folder) / "case.json")["parameters"]
    fine = dict(p, resolution=64)
    times = np.linspace(0, p["duration"], count)
    front, blocks = [], []
    for t in times:
        data = arc_fields.samples(fine, float(t), True)
        y, kind = data["y"], data["material"][:, :, 0]
        front.append(float(data["x"][1]))
        middle = len(data["z"]) // 2
        # The first liquid reaches furthest at the edges, the gas in the middle.
        rows = [
            (0, (kind[0] == 2) & (y <= 0)),
            (middle, kind[middle] == 1),
            (middle, (y > 0) & (y <= 1)),
            (middle, y > 1),
        ]
        ends, block = [], []
        for row, here in rows:
            a = y[here]
            ends.append([float(a[0]), float(a[-1])])
            want = np.linspace(a[0], a[-1], inside)
            block.append(
                [
                    [np.interp(want, a, data[k][row, here, side]) for side in (0, 3)]
                    for k in names
                ]
            )
        blocks.append(np.asarray(block, dtype="<f4").transpose(1, 0, 2, 3))
    z = data["z"]
    info = {
        "time": times.tolist(),
        "front": front,
        "layers": ends,
        "kinds": [2, 1, 2, 3],
        "bowl": [-1.0, p["radius"]],
        "thick": [float(z[0]), float(z[-1])],
        "reach": p["length"],
        "inside": inside,
    }
    # One field after the other, each [time][layer][side][sample].
    return info, [np.stack(blocks, axis=1)]
