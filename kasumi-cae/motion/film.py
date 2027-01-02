"""A smooth liquid surface for playback, recomputed from the saved inputs.

The saved record keeps at most sixteen coarse frames. This module replays the
same tank and stores the liquid fraction, as bytes, and the velocity on a grid
twice as coarse, in a hidden file that the receipt and the exported bundle
ignore. The last volume must match the saved field, otherwise the film is
discarded.
"""

import json
import os
import subprocess
import threading
import zlib
from pathlib import Path

import project as pr
from solvers import water

BINARY = pr.ROOT / "build" / "water" / "motion"
NAME = ".motion.bin"
EARLIER = ".motion.npz"  # the same film without its velocity
FRAMES = 150


def plan(case):
    """Reuse the solver's own argument list up to the cycle count."""
    p, args, n, steps, *_ = water._controls(dict(case["parameters"]))
    every = max(1, -(-steps // FRAMES))
    controls = args[:25] + [str(every)]
    if p["substeps"] != 1:
        controls.append(str(p["substeps"]))
    return controls, n, steps, every


def build(folder, progress=lambda share: None):
    import numpy as np

    folder = Path(folder)
    case = pr.load(folder / "case.json")
    args, n, steps, every = plan(case)
    marks = [0, *range(every, steps + 1, every)]
    if marks[-1] != steps:
        marks.append(steps)
    cells, drift = n**3 // 4, 3 * 4 * n**3 // 32
    parts, speed = [], []
    with subprocess.Popen(
        [str(BINARY), *args], stdout=subprocess.PIPE, stderr=subprocess.PIPE
    ) as run:
        try:
            for k in range(len(marks)):
                data = run.stdout.read(cells + drift)
                if len(data) != cells + drift:
                    break
                liquid, u = data[:cells], np.frombuffer(data, "<f4", offset=cells)
                top = max(float(np.abs(u).max()), 1e-9)
                speed.append(top)
                packed = np.rint(u * (127 / top)).astype(np.int8).tobytes()
                parts.append(zlib.compress(liquid + packed, 1))
                progress((k + 1) / len(marks))
            extra = run.stdout.read(1)
            words = run.stderr.read().decode(errors="replace").strip()
        except BaseException:
            run.kill()
            raise
    if run.returncode or extra or len(parts) != len(marks):
        raise RuntimeError(words[-200:] or "水面の再生データを作れません。")
    with np.load(folder / "fields.npz", allow_pickle=False) as saved:
        final = np.clip(saved["liquid"], 0, 1).ravel()
    gap = float(np.abs(np.frombuffer(liquid, np.uint8) / 255.0 - final).max())
    if gap > 1.5 / 255:
        raise RuntimeError("再計算した水面が保存した結果と一致しません。")
    offsets = np.cumsum([0, *map(len, parts)]).tolist()
    head = {
        "size": [len(marks), n, n // 4, n],
        "time": (np.array(marks) * (case["parameters"]["duration"] / steps)).tolist(),
        "speed": speed,  # m/s at the largest byte of each time
        "gap": gap,
        "parts": offsets,
    }
    part = folder / (NAME + ".part")
    with part.open("wb") as f:
        f.write(json.dumps(head).encode() + b"\n")
        f.writelines(parts)
    os.replace(part, folder / NAME)
    (folder / EARLIER).unlink(missing_ok=True)


def missing():
    return None if BINARY.is_file() else "再生用のプログラムがありません。"


class Films:
    """At most one film is prepared at a time. Failures stay in memory.

    A maker is a module with NAME, build(folder, progress) and head(folder).
    """

    def __init__(self):
        self.lock = threading.Lock()
        self.busy = None
        self.share = 0
        self.failed = {}

    def request(self, folder, maker):
        folder = Path(folder)
        if (folder / maker.NAME).is_file():
            return {"state": "ready", **maker.head(folder)}
        trouble = getattr(maker, "missing", lambda: None)()
        if trouble:
            return {"state": "failed", "message": trouble}
        with self.lock:
            if folder.name in self.failed:
                return {"state": "failed", "message": self.failed[folder.name]}
            if self.busy is None:
                self.busy, self.share = folder.name, 0
                threading.Thread(
                    target=self._run, args=(folder, maker), daemon=True
                ).start()
            return {
                "state": "preparing",
                "share": self.share if self.busy == folder.name else 0,
            }

    def _run(self, folder, maker):
        def progress(share):
            self.share = share

        try:
            maker.build(folder, progress)
        except (OSError, ValueError, RuntimeError, KeyError, subprocess.SubprocessError) as e:
            self.failed[folder.name] = str(e)[:200]
        finally:
            with self.lock:
                self.busy = None


def head(folder):
    with (Path(folder) / NAME).open("rb") as f:
        found = json.loads(f.readline())
    found.pop("parts")
    return found


def frame(folder, k):
    """One stored time: the liquid bytes, then the signed velocity bytes."""
    with (Path(folder) / NAME).open("rb") as f:
        parts = json.loads(f.readline())["parts"]
        if not 0 <= k < len(parts) - 1:
            raise ValueError("時刻の番号が範囲の外です。")
        f.seek(parts[k], os.SEEK_CUR)
        return zlib.decompress(f.read(parts[k + 1] - parts[k]))
