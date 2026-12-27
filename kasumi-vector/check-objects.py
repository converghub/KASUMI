"""End-to-end checks for actual Metal output. Run from kasumi-vector."""
import csv
import hashlib
import io
from pathlib import Path
import subprocess
import tempfile


def flow(name):
    result = subprocess.check_output(
        ["build/check-walls", name, "128", "160", "300"], text=True)
    return {int(row["tick"]): row for row in csv.DictReader(io.StringIO(result))}


def image(*args):
    opts = ["build/capture", "--grid", "128", "--tracer", "160", "--solver", "lift",
            "--quality", "7", "--detail", ".5", "--sparse", "--interactive", "--frames", "1",
            "--warmup", "250", "--width", "1280", "--height", "720"]
    raw = subprocess.check_output(opts + list(args))
    if len(raw) != 1280 * 720 * 4 or len(set(raw[1::4])) < 100:
        raise ValueError("blank or short frame")
    return hashlib.sha256(raw).hexdigest()


def check():
    original, reflected = flow("vanes"), flow("mirror")
    for tick in range(90, 301, 30):
        a, b = original[tick], reflected[tick]
        if a["solid_cells"] != b["solid_cells"] or a["closed_faces"] != b["closed_faces"]:
            raise ValueError("unequal mirrored masks", tick)
        s, t = float(a["spin_y"]), float(b["spin_y"])
        if not s < 0 < t:
            raise ValueError("rotation direction", tick, s, t)
        print("spin_y", tick, s, t)
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "copy.kasumi"
        preset = image("--preset", "2", "--save-layout", path)
        if preset != image("--layout", path) or preset != image("--layout", "examples/fork.kasumi"):
            raise ValueError("non-reproducible experiment")
        mesh = image("--model", "examples/vanes.obj", "--save-layout", path)
        if mesh == preset or mesh != image("--layout", path):
            raise ValueError("non-reproducible mesh")
        fail = subprocess.run(["build/capture", "--layout", path, "--trace", str(path)+".csv"],
                              stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True)
        if not fail.returncode or "Rectangular pressure" not in fail.stderr:
            raise ValueError("unexpected pressure trace")
    print("PASS: vane handedness, byte-identical replay of preset and imported model, trace guard", preset, mesh)


if __name__ == "__main__":
    check()
