# /// script
# requires-python = ">=3.12"
# dependencies = ["numpy==2.2.6", "scipy==1.18.1"]
# ///
"""Generate pressure and minimum-residual directions at all fine column centres."""
import sys
sys.dont_write_bytecode = True

from hashlib import sha256
from math import prod
from pathlib import Path
from time import perf_counter
import numpy as np

from audit_pressure import AXES, SHAPE, laplace, lut, peak, solve
from fine_check import FINE, HEIGHT, forward, product, reverse


def validate(sol, rhs):
    # The right-hand side is orthogonal to constants in exact arithmetic.
    err, value = peak(laplace(sol)-rhs), peak(sol.mean(axis=AXES))
    if not np.isfinite(sol).all() or max(err, value) > 1e-12:
        raise ArithmeticError(f"Neumann solve failed: {err} {value}")
    return err


def generate():
    start = perf_counter()
    out = Path("build")
    out.mkdir(exist_ok=True)
    coarse, _ = lut()
    coarse2 = solve(coarse)
    err0 = validate(coarse2, coarse)
    # Sample every (x,z) cell centre. Columns are contiguous coarse volumes
    # in x-fast order. Materialize only a batch of sparse transfer rows at once.
    total = FINE[0]*FINE[2]
    z, x = np.divmod(np.arange(total), FINE[2])
    t = np.empty(total, dtype=[("x","f8"),("z","f8")])
    t["x"] = (x + .5) / HEIGHT - .75
    t["z"] = (z + .5) / HEIGHT - .375
    # Independent dense forward check, all 18,432 locations including corners.
    source = np.random.default_rng(19212896).standard_normal(SHAPE)
    ref = forward(source, t)
    f1 = np.empty((total, *SHAPE), dtype="<f4")
    f2 = np.empty_like(f1)
    err1 = err2 = err3 = rounded1 = rounded2 = 0.
    for i in range(0, total, 128):
        batch = slice(i, i+128)
        j = reverse(t[batch])
        w = solve(j)
        w2 = solve(w)  # Stay in FP64 until both solves have completed.
        err1 = max(err1, validate(w, j))
        err2 = max(err2, validate(w2, w))
        err3 = max(err3, peak(product(j, source) - ref[batch]))
        f1[batch] = w
        f2[batch] = w2
        rounded1 = max(rounded1, peak(laplace(f1[batch].astype("f8"))-j))
        rounded2 = max(rounded2, peak(laplace(f2[batch].astype("f8"))-w))
    if err3 > 1e-12:
        raise ArithmeticError(f"Forward check failed: {err3}")
    print("max_abs_FP64_error", {"L_coarse2":err0, "L_fine":err1,
                                "L_fine2":err2, "forward":err3})
    print("max_abs_FP32_cast_error", {"L_fine":rounded1, "L_fine2":rounded2,
           "L_coarse2":peak(laplace(coarse2.astype("f4").astype("f8")) - coarse)})
    for name, table in (("coarse2", coarse2), ("fine2", f2), ("fine", f1)):
        path = out / (name + ".f32")
        encoded = table.astype("<f4", copy=False)
        encoded.tofile(path)
        if path.stat().st_size != len(table)*prod(SHAPE)*4:
            raise IOError(f"Invalid byte count for {path}")
        with path.open("rb") as stream:
            disk = sha256()
            while chunk := stream.read(1<<20):
                disk.update(chunk)
        if sha256(encoded).digest() != disk.digest():
            raise IOError(f"Readback mismatch for {path}")
        print(path, path.stat().st_size, disk.hexdigest())
    print(f"Elapsed {perf_counter() - start:.3f} s")


if __name__ == "__main__":
    generate()
