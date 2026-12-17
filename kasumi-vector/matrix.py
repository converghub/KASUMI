# /// script
# requires-python = ">=3.12"
# dependencies = ["numpy==2.2.6"]
# ///
"""Frame-aligned quality matrix for KASUMI. Methods and units in transport.md."""
import argparse
import csv
from functools import lru_cache
import json
import math
from pathlib import Path
import platform
import re
import subprocess
import tempfile

import numpy as np

import compare as c

ANGLES = np.arange(32) * np.pi / 32
ODD = list(range(c.FPS, c.COUNT, 2 * c.FPS))
# Wavelengths in original 4K pixels, short end excluded, long end included.
BANDS = {"coarse": (64, 256), "medium": (16, 64), "fine": (4, 16)}
Y, X = np.nonzero(c.CENTRE)
BOX = [int(i) for i in (X.min(), Y.min(), X.max() + 1, Y.max() + 1)]
X0, Y0, X1, Y1 = (i * c.BLOCK for i in BOX)
CROP = np.s_[Y0:Y1, X0:X1]


@lru_cache(maxsize=1)
def projection_geometry():
    # Fixed positions permit the same sort order for every film and time.
    pos = c.BLOCK * (np.cos(ANGLES[:, None]) * X + np.sin(ANGLES[:, None]) * Y)
    order = np.argsort(pos, axis=1)
    return order, np.diff(np.take_along_axis(pos, order, axis=1), axis=1)


def sliced_w1(a, b):
    """Inputs are normalized 480 x 270 luma. Return SW1 in 4K px and both masses."""
    ma, mb = (np.maximum(image[c.CENTRE] - c.THRESHOLD, 0.0) for image in (a, b))
    sa, sb = float(ma.sum()), float(mb.sum())
    if not (sa > 0 and sb > 0 and math.isfinite(sa + sb)):
        raise ValueError("empty or nonfinite projected luma mass")
    order, dx = projection_geometry()
    diff = (ma / sa - mb / sb)[order]
    np.cumsum(diff, axis=1, out=diff)
    # Integrate the absolute CDF discrepancy across nonuniform support gaps.
    # Tied locations have zero width and the final CDF gap is exactly zero.
    distances = (np.abs(diff[:, :-1]) * dx).sum(axis=1)
    return float(distances.mean()), sa, sb


@lru_cache(maxsize=1)
def spectrum_geometry():
    h, w = Y1 - Y0, X1 - X0
    window = np.hanning(h)[:, None] * np.hanning(w)[None, :]
    freq = np.hypot(np.fft.fftfreq(h)[:, None], np.fft.rfftfreq(w)[None, :])
    # rfft2 stores only nonnegative horizontal frequencies. Account for
    # conjugates off the zero / Nyquist columns before summing shell power.
    mult = np.full(freq.shape[1], 2.)
    mult[0] = mult[-1] = 1.
    shells = [(freq >= 1 / hi) & (freq < 1 / lo) for lo, hi in BANDS.values()]
    return window, mult, shells


def band_fractions(crop):
    """Three radial power fractions on the 4K crop, without thresholding."""
    window, mult, shells = spectrum_geometry()
    centered = crop - np.sum(crop * window) / window.sum()
    power = np.abs(np.fft.rfft2(centered * window)) ** 2 * mult
    energies = np.array([power[mask].sum() for mask in shells])
    if not (np.isfinite(energies).all() and np.all(energies > 0)):
        raise ValueError("undefined band energy ratios")
    return energies / energies.sum()


def descriptors(source):
    spatial, temporal, scale = source
    return {frame: (c.normalized(temporal[frame], scale),
                    band_fractions(c.normalized(spatial[pos][CROP], scale)))
            for pos, frame in enumerate(c.SAMPLES)}


def transport_rows(ref, cand):
    for frame in c.SAMPLES:
        a, sa = ref[frame]
        b, sb = cand[frame]
        w1, ma, mb = sliced_w1(a, b)
        db = 10 * np.log10(sb / sa)
        row = dict(frame=frame, seconds=frame / c.FPS, sw1_px=w1,
                   ref_mass=ma, candidate_mass=mb, mass_error=mb / ma - 1,
                   spectral_error_db=float(np.abs(db).mean()))
        for i, name in enumerate(BANDS):
            row[f"ref_{name}"] = float(sa[i])
            row[f"candidate_{name}"] = float(sb[i])
            row[f"{name}_db"] = float(db[i])
        yield row


def mean(rows, key):
    return float(np.mean([r[key] for r in rows]))


def summarize_transport(rows):
    worst = max(rows, key=lambda r: r["sw1_px"])
    return dict(frames=len(rows), mean_sw1_px=mean(rows, "sw1_px"),
                max_sw1_px=worst["sw1_px"], max_sw1_frame=worst["frame"],
                mean_abs_mass_error=float(np.mean([abs(r["mass_error"]) for r in rows])),
                mean_mass_error=mean(rows, "mass_error"),
                mean_spectral_error_db=mean(rows, "spectral_error_db"),
                **{f"mean_{band}_db": mean(rows, band + "_db") for band in BANDS})


def summarize_pair(spatial, temporal, transport):
    result = {"transport": summarize_transport(transport)}
    odd = {"transport": summarize_transport([r for r in transport if r["frame"] in ODD])}
    for region in ("full", "smoke"):
        result[region] = c.summarize(spatial, temporal, region)
        rows = [r for r in spatial if r["frame"] in ODD and r["region"] == region]
        if [r["frame"] for r in rows] != ODD:
            raise ValueError("unexpected odd-second sample set")
        odd[region] = dict(spatial_frames=len(rows), mean_ssim=mean(rows, "ssim"),
                           psnr_db=c.psnr(mean(rows, "mse")))
    return {**result, "odd_seconds": odd}


def evaluate(paths, out, timeout):
    # film.sh atomically moves each completed encode to its final path.
    # Let CPU-only analysis of earlier films overlap later GPU captures.
    import time
    deadline = time.monotonic() + timeout
    meta = {}
    report = dict(
        sources=meta,
        samples=c.SAMPLES, odd_second_frames=ODD, smoke_block_box_xyxy=BOX,
        smoke_threshold=c.THRESHOLD, directions=len(ANGLES), wavelength_px=BANDS,
        matrix_sha256=c.sha256(Path(__file__)), compare_sha256=c.sha256(Path(c.__file__)),
        python=platform.python_version(), numpy=np.__version__,
        ffmpeg=subprocess.check_output(["ffmpeg", "-version"], text=True).splitlines()[0],
        pairs={},
    )
    pairs = [("prism", k) for k in paths if k != "prism"]
    if "vector" in paths:
        pairs.extend((k, "vector") for k in ("control", "live", "norm", "baseline", "projection") if k in paths)
    tables = {"spatial": [], "temporal": [], "transport": []}
    if "optics" in paths and "control" in paths:
        pairs.append(("control", "optics"))
    with tempfile.TemporaryDirectory(prefix="kasumi-matrix-") as scratch:
        sources, features = {}, {}
        def compare_pair(a, b):
            key = f"{a}_vs_{b}"
            print("Comparing", key, flush=True)
            spatial = list(c.spatial_rows(sources[a], sources[b]))
            temporal = list(c.temporal_rows(sources[a], sources[b]))
            transport = list(transport_rows(features[a], features[b]))
            report["pairs"][key] = summarize_pair(spatial, temporal, transport)
            for table, rows in zip(tables.values(), (spatial, temporal, transport), strict=True):
                table.extend(dict(reference=a, candidate=b, **r) for r in rows)
        for name, path in paths.items():
            while not path.is_file() and time.monotonic() < deadline:
                time.sleep(1)
            print("Decoding", name, flush=True)
            meta[name] = c.probe(path)
            sources[name] = c.decode(path, meta[name], Path(scratch) / name)
            features[name] = descriptors(sources[name])
            for a, b in pairs:
                if name in (a, b) and a in sources and b in sources:
                    compare_pair(a, b)
        report["reference_is_prism"] = meta["prism"]["sha256"] == c.PRISM
        assert len(report['pairs']) == len(pairs)
        sources.clear()
    result = json.dumps(report, indent=2, allow_nan=False)
    out.mkdir(parents=True, exist_ok=True)
    for name, rows in tables.items():
        with (out / f"{name}.csv").open("x", newline="") as f:
            writer = csv.DictWriter(f, fieldnames=rows[0].keys())
            writer.writeheader()
            writer.writerows(rows)
    with (out / "summary.json").open("x") as f:
        f.write(result + "\n")
    print(out / "summary.json")


def self_test():
    a = np.zeros(c.CENTRE.shape)
    a[90:95, 150:170] = .80
    b = np.roll(a, (4, -3), axis=(0, 1))
    expected = c.BLOCK * np.mean(np.abs(4 * np.sin(ANGLES) - 3 * np.cos(ANGLES)))
    np.testing.assert_allclose(sliced_w1(a, b), (expected, 38., 38.), atol=1e-10)
    np.testing.assert_allclose(sliced_w1(b, a), sliced_w1(a, b), atol=1e-10)
    np.testing.assert_allclose(sliced_w1(a, a), (0., 38., 38.), atol=1e-10)
    np.testing.assert_allclose(sliced_w1(a, np.where(a, .61, 0)), (0., 38., 19.), atol=1e-10)
    try:
        sliced_w1(a, a * 0)
    except ValueError:
        pass
    else:
        raise AssertionError("missing mass was accepted")
    x = np.arange(X1 - X0)
    for i, period in enumerate((128, 32, 8)):
        wave = np.sin(2 * np.pi * x / period)
        fractions = band_fractions(wave[None, :])
        np.testing.assert_allclose(fractions[i], 1, atol=1e-4)
    noise = np.random.default_rng(7).random((Y1 - Y0, X1 - X0))
    np.testing.assert_allclose(band_fractions(noise), band_fractions(.5 * noise + .3), atol=1e-12)
    print("Passed translation, symmetry, identity, mass scaling, empty mass, bands and contrast")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path)
    parser.add_argument("--wait", type=int, default=0, help="seconds to wait for atomic film.sh outputs")
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("movies", nargs="*", metavar="name=file.mp4")
    args = parser.parse_args()
    if args.self_test:
        self_test()
        if not args.movies:
            return
    if not args.out or (args.out.exists() and (not args.out.is_dir() or any(args.out.iterdir()))):
        parser.error("choose an empty or new directory with --out")
    paths = {}
    for spec in args.movies:
        name, sep, file = spec.partition("=")
        if not sep or not re.fullmatch(r"[a-z][a-z0-9_-]*", name) or name in paths or "_vs_" in name:
            parser.error(f"invalid or duplicate movie label in {spec}")
        path = Path(file).resolve()
        if args.wait<=0 and not path.is_file():
            parser.error(f"no such file {path}")
        paths[name] = path
    if "prism" not in paths or len(paths) < 2:
        parser.error("supply prism=... plus at least one candidate")
    evaluate(paths, args.out, args.wait)


if __name__ == "__main__":
    main()
