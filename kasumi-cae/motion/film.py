"""A smooth liquid surface for playback, recomputed from the saved inputs.

The saved record keeps at most sixteen coarse frames. This module replays the
same tank and stores the liquid fraction only, as bytes, in a hidden file that
the receipt and the exported bundle ignore. The last volume must match the
saved field, otherwise the film is discarded.
"""

import json
import os
import subprocess
import threading
from pathlib import Path
from tempfile import TemporaryDirectory

import project as pr
from solvers import water

BINARY = pr.ROOT / "build" / "water" / "motion"
NAME = ".motion.npz"
BUDGET = 44_000_000


def plan(case):
    """Reuse the solver's own argument list up to the cycle count."""
    _, args, n, steps, *_ = water._controls(dict(case["parameters"]))
    stride = 1
    while n // stride > 128:
        stride *= 2
    cells = (n // stride) ** 3 // 4
    count = max(2, min(150, BUDGET // cells))
    every = max(1, -(-steps // count))
    return args[:25] + [str(every), str(stride)], n // stride, steps, every, stride


def build(folder):
    import numpy as np

    folder = Path(folder)
    case = pr.load(folder / "case.json")
    args, n, steps, every, stride = plan(case)
    with TemporaryDirectory(dir=folder, prefix=".motion-") as tmp:
        done = subprocess.run(
            [str(BINARY), *args],
            cwd=tmp,
            capture_output=True,
            text=True,
            timeout=900,
        )
        if done.returncode:
            raise RuntimeError(done.stderr.strip()[-200:] or "水面の再生データを作れません。")
        data = np.fromfile(Path(tmp) / "motion.u8", dtype=np.uint8)
    marks = [0, *range(every, steps + 1, every)]
    if marks[-1] != steps:
        marks.append(steps)
    data = data.reshape(len(marks), n, n // 4, n)
    with np.load(folder / "fields.npz", allow_pickle=False) as saved:
        final = saved["liquid"]
        if stride > 1:
            k = stride
            a, b, c = (m // k for m in final.shape)
            final = final.reshape(a, k, b, k, c, k).mean(axis=(1, 3, 5))
    gap = np.abs(data[-1] / 255.0 - np.clip(final, 0, 1)).max()
    if gap > 1.5 / 255:
        raise RuntimeError("再計算した水面が保存した結果と一致しません。")
    times = np.array(marks) * (case["parameters"]["duration"] / steps)
    part = folder / (NAME + ".part")
    with part.open("wb") as f:
        np.savez_compressed(f, liquid=data, time=times, gap=gap)
    os.replace(part, folder / NAME)


class Films:
    """At most one film is prepared at a time. Failures stay in memory."""

    def __init__(self):
        self.lock = threading.Lock()
        self.busy = None
        self.failed = {}

    def request(self, folder):
        folder = Path(folder)
        if (folder / NAME).is_file():
            return {"state": "ready"}
        if not BINARY.is_file():
            return {"state": "failed", "message": "再生用のプログラムがありません。"}
        with self.lock:
            if folder.name in self.failed:
                return {"state": "failed", "message": self.failed[folder.name]}
            if self.busy is None:
                self.busy = folder.name
                threading.Thread(target=self._run, args=(folder,), daemon=True).start()
        return {"state": "preparing"}

    def _run(self, folder):
        try:
            build(folder)
        except (OSError, ValueError, RuntimeError, KeyError, subprocess.SubprocessError) as e:
            self.failed[folder.name] = str(e)[:200]
        finally:
            with self.lock:
                self.busy = None


def read(folder):
    import numpy as np

    with np.load(Path(folder) / NAME, allow_pickle=False) as data:
        liquid, time = data["liquid"], data["time"]
        head = {"size": list(liquid.shape), "time": time.tolist(), "gap": float(data["gap"])}
        return json.dumps(head).encode() + b"\n" + liquid.tobytes()
