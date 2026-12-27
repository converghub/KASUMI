"""Solve one stored pressure step, or independently replay its integer certificate."""
import argparse
import json
import os
from pathlib import Path
import sys
import tempfile

from variants import GRID, METHODS, build, verify_sources

for key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ[key] = "1"

verify_sources()
sys.path.insert(0, str(GRID))
import numpy as np
from cascade_band import require
from cascade_band_certify import fields
from cascade_adaptive import PressureStep, compile_adaptive
from cascade_adaptive_certify import claim, replay
from cases import Pole


def run(library, verifier, data, width, first=None, system="strip_dc", workers=8, save=None):
    """The two band edges and both exteriors must be constant on each transverse plane."""
    rho, storage, u = data
    require(rho.ndim == 3 and storage.shape == rho.shape and u.shape == (3, *rho.shape))
    require(all(v.dtype == np.float64 and v.flags.c_contiguous and v.flags.aligned for v in data))
    first = (rho.shape[0] - width) // 2 if first is None else first
    end = first + width - 1
    require(1 <= first < end < rho.shape[0] - 1)
    contrast = float(rho[end, 0, 0])
    sigma = float(storage[first, 0, 0])
    layers = tuple(v[:, 0, 0].copy() for v in (rho, storage))
    step = PressureStep(library, verifier, rho.shape, width, contrast, sigma, first, layers,
                        workers=workers, fixed=system)
    try:
        obj, proof, bounds, details = step.solve(data)
        values = claim(proof, bounds)
        if save is not None:
            with Path(save).open("xb") as f:
                # This is the pre-existing WP11 replay format. The independent
                # verifier reads only input, output, face witness and claims.
                np.savez_compressed(f, rho=rho, storage=storage, u=u, p=obj.p, f=obj.f, h=proof.h,
                                    contrast=contrast, middle=details["middle"],
                                    claim=json.dumps(values, sort_keys=True))
        return dict(iterations=int(details["its"]), **values)
    finally:
        step.close()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--input", type=Path, help="npz with rho, storage and u")
    source.add_argument("--verify", type=Path, help="check a saved witness without a pressure solve")
    parser.add_argument("--original", type=Path, help="also require equality with these original inputs")
    parser.add_argument("--controls", action="store_true", help="require rejection of three altered archives")
    parser.add_argument("--method", default="half", choices=METHODS)
    parser.add_argument("--system", choices=("strip_dc", "full_dc"), default="strip_dc")
    parser.add_argument("--width", type=int)
    parser.add_argument("--first", type=int)
    parser.add_argument("--portable", action="store_true")
    parser.add_argument("--workers", type=int, default=8, choices=range(1, 65), metavar="N")
    parser.add_argument("--save", type=Path, help="save a new npz including p and f")
    args = parser.parse_args()
    if args.verify is not None:
        if args.save or args.width is not None or args.first is not None:
            parser.error("verification reads the stored fields directly")
    elif args.controls or args.original:
        parser.error("--controls and --original require --verify")
    elif args.input is None and (args.width is not None or args.first is not None):
        parser.error("the built-in example uses fixed edges")
    elif args.input is not None and args.width is None:
        parser.error("supply --width for your field")
    with tempfile.TemporaryDirectory(prefix="scaled-pressure-") as temp:
        folder = Path(temp)
        verifier = compile_adaptive(folder / "proof")
        if args.verify:
            values = replay(verifier, args.verify, args.workers, args.original, args.controls)
        else:
            data = fields(args.input) if args.input else Pole("unit").data(0)
            width = args.width if args.input else 3
            solver = build(folder / "solver", args.method, args.portable)
            values = run(solver, verifier, data, width, args.first, args.system, args.workers, args.save)
        print(json.dumps(values, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
