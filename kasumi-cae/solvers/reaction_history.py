"""Replay the receiver certificates without Newton or CG.

The gzip stream contains a version tag, face/cell counts and fixed-size
pairs of little-endian int64 midpoints and float64 endpoint cell energies.
The SHA-256 in summary.json covers the uncompressed stream. This checks
internal consistency, not authorship. The bounds concern the recorded
step starts, aggregate energy defects and the shared-state intervention.
Diagnostic trajectories, plots and floating iteration logs are excluded.
"""

import argparse
import gzip
import json
import math
import zipfile
import zlib
from contextlib import ExitStack
from decimal import Decimal, InvalidOperation
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from struct import Struct

import numpy as np

import project

from .reaction_grid import SCALE, assemble
from .reaction_pair import replay
from .receiver import Monitor

_HEADER = Struct("<8sII")
_TAG = b"KSMIRX01"
_LIMIT = 1 << 52


def _vector(values, dtype):
    if values.dtype != dtype or values.ndim != 1 or not values.size:
        raise ValueError("invalid trajectory vector")
    if dtype == np.int64:
        # Direct comparisons also reject the most negative int64.
        if values.min() <= -_LIMIT or values.max() >= _LIMIT:
            raise ValueError("outside fixed-point storage range")
    elif not np.isfinite(values).all() or values.min() < 0 or values.max() > 4096:
        raise ValueError("invalid cell heating")


class Recorder:
    """Write one step at a time, with a constant gzip timestamp and no filename."""

    def __init__(self, path):
        self.path = Path(path)
        self.digest = sha256()
        self.shape = None

    def __enter__(self):
        with ExitStack() as stack:
            f = stack.enter_context(self.path.open("xb"))
            self.stream = stack.enter_context(
                gzip.GzipFile(
                    filename="", fileobj=f, mode="wb", mtime=0, compresslevel=6
                )
            )
            self.stack = stack.pop_all()
        return self

    def _write(self, data):
        self.digest.update(data)
        self.stream.write(data)

    def __call__(self, mid, thermal):
        _vector(mid, np.int64)
        _vector(thermal, np.float64)
        shape = (mid.size, thermal.size)
        if self.shape is None:
            self.shape = shape
            self._write(_HEADER.pack(_TAG, *shape))
        elif self.shape != shape:
            raise ValueError("trajectory dimensions changed")
        self._write(mid.astype("<i8", copy=False).tobytes())
        self._write(thermal.astype("<f8", copy=False).tobytes())

    def hexdigest(self):
        return self.digest.hexdigest()

    def __exit__(self, *_):
        self.stack.close()


def _records(path, faces, cells, steps, digest):
    def read(length):
        data = body.read(length)
        if len(data) != length:
            raise ValueError("truncated trajectory")
        digest.update(data)
        return data

    with gzip.open(path, "rb") as body:
        if read(_HEADER.size) != _HEADER.pack(_TAG, faces, cells):
            raise ValueError("trajectory header mismatch")
        for _ in range(steps):
            mid = np.frombuffer(read(faces * 8), "<i8").astype(np.int64, copy=False)
            thermal = np.frombuffer(read(cells * 8), "<f8").astype(
                np.float64, copy=False
            )
            _vector(mid, np.int64)
            _vector(thermal, np.float64)
            yield mid, thermal
        if body.read(1):
            raise ValueError("extra trajectory data")


def _bounded(path, limit):
    if path.is_symlink() or not path.is_file() or path.stat().st_size > limit:
        raise ValueError(f"invalid file size or type for {path.name}")
    with path.open("rb") as stream:
        data = stream.read(limit + 1)
        if len(data) > limit:
            raise ValueError(f"file too large: {path.name}")
        return data


def _json(path):
    def unique(items):
        data = dict(items)
        if len(items) != len(data):
            raise ValueError("duplicate JSON key")
        return data

    def number(token):
        value = float(token)
        if not math.isfinite(value):
            raise ValueError("nonfinite JSON value")
        # Enclosures are outward in both binary64 and the printed decimal.
        # Reject a narrower decimal that rounds to the same binary value.
        if path.name == "summary.json":
            try:
                if Decimal(token) != Decimal(str(value)):
                    raise ValueError("inexact summary decimal")
            except InvalidOperation as exc:
                raise ValueError("invalid summary decimal") from exc
        return value

    return json.loads(
        _bounded(path, 1 << 20),
        object_pairs_hook=unique,
        parse_constant=number,
        parse_float=number,
    )


def _match(expected, received, name):
    # Distinguish values which compare equal in Python, e.g. True and 1.
    if json.dumps(expected, sort_keys=True, allow_nan=False) != json.dumps(
        received, sort_keys=True, allow_nan=False
    ):
        raise ValueError(f"{name} mismatch")


def _parameters(doc, case):
    p = project.checked("coupled", doc["parameters"])
    if case is not None:
        case = Path(case)
        src = _json(case / "case.json")
        if src["version"] != 1 or src["model"] != "coupled":
            raise ValueError("expected a coupled case v1")
        _match(p, project.checked("coupled", src["parameters"]), "case parameters")
        name = project.geometry(p, *project.read_geometry(case, src))
        if name:
            _match(doc["geometry_sha256"], src["geometry_sha256"], "CAD digest")
            p["_geometry"] = str(case / name)
    if p["shape"] in project.EXTENSIONS and "_geometry" not in p:
        raise ValueError("CAD replay requires --case")
    if "_geometry" not in p and "geometry_sha256" in doc:
        raise ValueError("unexpected geometry digest")
    return p


def _witness(path, p, gain, x, v, thermal, mid):
    # Validate archive and NPY dimensions before NumPy allocates any arrays.
    values = {"x": x, "v": v, "thermal": thermal, "w": mid, "w0": None}
    data = _bounded(path, 8 * (4 * x.size + thermal.size) + 16384)
    with zipfile.ZipFile(BytesIO(data)) as archive:
        if sorted(archive.namelist()) != sorted(k + ".npy" for k in values):
            raise ValueError("invalid witness keys")
        for name, expected in values.items():
            size = thermal.size if name == "thermal" else x.size
            dtype = np.float64 if name == "thermal" else np.int64
            info = archive.getinfo(name + ".npy")
            if info.file_size > 8 * size + 1024:
                raise ValueError("oversized witness")
            with archive.open(info) as stream:
                if np.lib.format.read_magic(stream) != (1, 0):
                    raise ValueError("unsupported witness version")
                shape, _, stored = np.lib.format.read_array_header_1_0(stream)
                if (
                    shape != (size,)
                    or stored != dtype
                    or stream.tell() + size * 8 != info.file_size
                ):
                    raise ValueError("witness dimensions or dtype mismatch")
                arr = np.frombuffer(stream.read(size * 8), dtype=dtype)
                _vector(arr, dtype)
                if expected is not None and not np.array_equal(arr, expected):
                    raise ValueError(f"common start mismatch: {name}")
    return replay(p, gain, BytesIO(data))


def verify(folder, case=None):
    """Return the checked subset of summary.json. Supply the source case for CAD."""
    folder = Path(folder)
    doc = _json(folder / "summary.json")
    p = _parameters(doc, case)
    primary = doc["primary"]
    gain, periods = doc["gain"], doc["periods"]
    if type(periods) is not int or not 1 <= periods <= 32:
        raise ValueError("invalid duration")
    steps = p["steps"] * periods
    a = assemble(p, gain=gain)
    g = a.grid
    sizes = {
        "cells": g.cells,
        "faces": a.initial.size,
        "rows": a.B.shape[0],
        "ports": a.ports.size,
        "solid": int(g.solids.sum()),
        "surface_faces": g.surface.size,
        "h": 1 / g.tick,
        "steps": steps,
    }
    _match(sizes, {key: primary[key] for key in sizes}, "grid and time")
    paired = "common_start" in doc
    witness = folder / "witness.npz"
    if paired != ("comparisons" in doc) or paired != witness.exists():
        raise ValueError("inconsistent comparison records")
    pair_step = (steps * 2) // 3
    if paired:
        _match(pair_step, doc["common_start"]["step_index"], "comparison index")

    x, v = np.zeros_like(a.initial), a.initial.copy()
    thermal = np.zeros(g.cells)
    monitor = Monitor(a)
    digest = sha256()
    result = {"steps": steps}
    path = folder / "trajectory.gz"
    # The supplied grid fixes the size of each record. The extra allowance
    # covers gzip headers and deflate overhead for incompressible vectors.
    length = _HEADER.size + steps * 8 * (v.size + g.cells)
    if (
        path.is_symlink()
        or not path.is_file()
        or path.stat().st_size > length * 2 + 1024
    ):
        raise ValueError("invalid compressed trajectory")
    for index, (mid, after) in enumerate(
        _records(path, v.size, g.cells, steps, digest)
    ):
        if np.any(after < thermal):
            raise ValueError(f"heating decreased at step {index + 1}")
        if paired and index == pair_step:
            result["common_start"] = {
                "step_index": index,
                "comparison": _witness(witness, p, gain, x, v, thermal, mid),
            }
            _match(
                result["common_start"], doc["common_start"], "shared-state comparison"
            )
        monitor.check(a.damping(thermal), x, v, mid)
        x, v = x + mid, 2 * mid - v
        _vector(x, np.int64)
        _vector(v, np.int64)
        # At most six entries per divergence row and n <= 24.
        if (a.B[: g.cells] @ x).min() * g.n + g.tick * SCALE <= 0:
            raise ValueError(f"nonpositive linearized volume at step {index + 1}")
        thermal = after

    result["trajectory_sha256"] = digest.hexdigest()
    _match(result["trajectory_sha256"], doc["trajectory_sha256"], "trajectory digest")
    result["restart_bounds"] = monitor.result()
    result["budget"] = monitor.energy_budget(steps, x, v, thermal)
    for key in ("restart_bounds", "budget"):
        _match(result[key], primary[key], key)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    parser.add_argument("--case", type=Path, help="original case directory for CAD")
    args = parser.parse_args()
    try:
        report = verify(args.folder, args.case)
    except (
        OSError,
        ValueError,
        ArithmeticError,
        KeyError,
        TypeError,
        EOFError,
        zipfile.BadZipFile,
        zlib.error,
    ) as error:
        parser.error(str(error))
    print(json.dumps(report, indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
