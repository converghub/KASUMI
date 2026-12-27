"""Build one pressure kernel in a fresh directory, keeping the WP11 sources intact."""
import argparse
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / "pressure-correction"
GRID = BASE / "grid"
SHIFTS = {"peak": (True, 1.), "least": (False, 1.), "half": (False, .5), "small": (False, .0625)}
METHODS = ("legacy", "scaled", *SHIFTS)
PATCHES = {
    "scaled": "1e2a2218b70d5fcf4ce3734b9395c27c1d5d2b3a977ecfcbc4bf7df4057820e1",
    "response": "17df9f2ee081493575dc1626e82a3f9cac72eb81995945c300f38fa4cc5e9509",
}
CHANGES = {
    "scaled": {
        "cascade_band.cpp": "acb070a2eaf97cedfdadb1e59aa58558a5cd468a421fae078016b8049560b7ee",
        "cascade_band_jump.hpp": "93b0b96d028db2ea511a6c646bcc985adaaa06e17a8b8d153b28dbaf8d7361a4",
        "cascade_band_modal.hpp": "92ccc3ef0086df1ff3a72f769e9660ad43e7bbbb80c393ce9db081388ade956d",
    },
    "response": {
        "cascade_band_jump.hpp": "f9cfc14a5068a8f70dd18efa5362faf60a44439af957c49c2542887f59a068bf",
        "cascade_band_modal.hpp": "9848fb13fd3c194ca99817bfae7262a3366563d948c07a2af80baa10af2eab16",
    },
}


def check(path, expected):
    if sha256(path.read_bytes()).hexdigest() != expected:
        raise ValueError(f"File differs from the expected source: {path.name}")


def verify_sources():
    hashes = json.loads((BASE / "data/configuration.json").read_text())["sha256"]
    for name, value in hashes.items():
        check(GRID / name, value)
    for family, value in PATCHES.items():
        check(HERE / (family + ".diff"), value)
    return hashes


def stage(dest, method):
    """Only strip_dc and full_dc change. Pass a new directory per method."""
    if method not in METHODS:
        raise ValueError(method)
    hashes = verify_sources()
    dest.mkdir(parents=True)
    for name in hashes:
        if name.endswith((".hpp", ".cpp")) or name == "cascade_band.py":
            shutil.copyfile(GRID / name, dest / name)
    if method == "legacy":
        return
    family = "scaled" if method == "scaled" else "response"
    subprocess.run(["patch", "-p1", "-i", HERE / (family + ".diff")],
                   cwd=dest, stdin=subprocess.DEVNULL, check=True)
    for name, value in CHANGES[family].items():
        check(dest / name, value)
    if method in SHIFTS:
        peak, gamma = SHIFTS[method]
        path = dest / "cascade_band.cpp"
        path.write_text(f"#define KASUMI_PEAK {str(peak).lower()}\n"
                        f"#define KASUMI_MARGIN {gamma}\n" + path.read_text())


def build(dest, method="least", portable=False):
    """Return a WP11-compatible solver library with its original Python interface."""
    dest = Path(dest).resolve()
    stage(dest, method)
    spec = spec_from_file_location("staged_band", dest / "cascade_band.py")
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module.compile_lib(dest, portable=portable)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("method", choices=METHODS)
    parser.add_argument("new_dir", type=Path)
    parser.add_argument("--portable", action="store_true")
    args = parser.parse_args()
    build(args.new_dir, args.method, args.portable)
