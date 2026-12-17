# /// script
# requires-python = ">=3.12"
# dependencies = ["numpy==2.2.6"]
# ///
"""Compare frame-aligned KASUMI 4K60 films. See quality-method.md."""
import argparse
import csv
import hashlib
import json
import math
from fractions import Fraction
from pathlib import Path
import platform
import re
import subprocess
import tempfile

import numpy as np

WIDTH, HEIGHT, FPS, COUNT = 3840, 2160, 60, 1200
BLOCK = 8
STILLS = (24, 399, 735, 1092)
MACRO = (534, 570, 621)  # plateau of the cinema camera's close-up
EXTRA = (*STILLS, *MACRO, COUNT - 1)
SAMPLES = sorted({*range(0, COUNT, FPS), *EXTRA})
PRISM = "c49088c8540c881e296b9e07f395d1cf86425610761f73ad9c1d9658e0a93fa4"
Y, X = np.ogrid[:HEIGHT // BLOCK, :WIDTH // BLOCK]
CENTRE = (X >= 140) & (X < 340) & (Y >= 60) & (Y < 151)
THRESHOLD = 0.42


def sha256(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def probe(path):
    fields = ("width,height,codec_name,pix_fmt,color_range,color_space,time_base,"
              "start_pts,duration_ts,r_frame_rate,avg_frame_rate,nb_frames")
    raw = subprocess.check_output([
        "ffprobe", "-v", "error", "-select_streams", "v:0", "-of", "json",
        "-show_entries", f"stream={fields}", str(path),
    ])
    stream, = json.loads(raw)["streams"]
    if ((stream["width"], stream["height"]) != (WIDTH, HEIGHT)
            or int(stream["nb_frames"]) != COUNT or int(stream["start_pts"]) != 0
            or Fraction(stream["time_base"]) * int(stream["duration_ts"]) != COUNT // FPS
            or any(Fraction(stream[k]) != FPS for k in ("r_frame_rate", "avg_frame_rate"))):
        raise ValueError(f"{path} requires 3840×2160, 1200 frames at 60 fps from 0 to 20 s: {stream}")
    if (stream["pix_fmt"] not in ("yuv420p", "yuv420p10le")
            or stream.get("color_range") != "tv" or stream.get("color_space") != "bt709"):
        raise ValueError(f"{path} requires limited-range BT.709 YUV420, 8 or 10 bits: {stream}")
    return dict(name=path.name, sha256=sha256(path), **stream)


def check_timing(log):
    # Read decoded presentation order before either branch is filtered.
    timebase, = re.findall(r"config in time_base:\s*(\d+/\d+)", log)
    step = Fraction(1, FPS) / Fraction(timebase)
    frames = re.findall(r"\bn:\s*(\d+)\s+pts:\s*(-?\d+).*?\bduration:\s*(\d+)", log)
    if len(frames) != COUNT:
        raise ValueError(f"expected {COUNT} decoded frame timestamps and durations, got {len(frames)}")
    for i, frame in enumerate(frames):
        if tuple(map(int, frame)) != (i, i * step, step):
            raise ValueError(f"bad presentation timestamp or duration at frame {i}: {frame} in {timebase}")
    return dict(decoded_frames=len(frames), decoded_time_base=timebase,
                verified_pts="n/60", verified_duration="1/60")


def decode(path, meta, dest):
    temporal, spatial = dest.with_suffix(".time"), dest.with_suffix(".space")
    select = "+".join([f"not(mod(n,{FPS}))", *(f"eq(n,{n})" for n in EXTRA)])
    graph = ("[0:v:0]extractplanes=y,showinfo=checksum=0,split=2[a][b];"
             "[a]scale=480:270:flags=area:in_range=full:out_range=full[t];"
             f"[b]select='{select}'[s]")
    command = [
        "ffmpeg", "-nostdin", "-nostats", "-xerror", "-v", "info", "-copyts",
        "-threads", "4", "-filter_complex_threads", "1", "-hwaccel", "none",
        "-i", str(path), "-filter_complex", graph,
        "-map", "[t]", "-fps_mode", "passthrough", "-f", "rawvideo", str(temporal),
        "-map", "[s]", "-fps_mode", "passthrough", "-f", "rawvideo", str(spatial),
    ]
    job = subprocess.run(command, stderr=subprocess.PIPE, text=True)
    if job.returncode != 0:
        raise RuntimeError(f"decode failed for {path}\n{job.stderr[-2000:]}")
    meta.update(check_timing(job.stderr))
    scale = 4 if meta["pix_fmt"] == "yuv420p10le" else 1
    dtype = "<u2" if scale == 4 else "u1"

    def read(file, n, factor):
        return np.memmap(file, dtype=dtype, mode="r").reshape(n, HEIGHT // factor, WIDTH // factor)

    return (read(spatial, len(SAMPLES), 1), read(temporal, COUNT, BLOCK), scale)


def normalized(y, scale):
    return (y.astype(np.float64) - 16 * scale) / (219 * scale)


def block_mean(x):
    return x.reshape(HEIGHT // BLOCK, BLOCK, WIDTH // BLOCK, BLOCK).mean(axis=(1, 3))


def psnr(mse):
    return -10 * math.log10(mse) if mse > 0 else "inf"


def spatial_rows(ref, cand):
    for pos, frame in enumerate(SAMPLES):
        a, b = (normalized(source[0][pos], source[2]) for source in (ref, cand))
        ma, mb = block_mean(a), block_mean(b)
        # Guard against accidental range conversions or a shifted sample schedule.
        for source, mean in ((ref, ma), (cand, mb)):
            reduced = normalized(source[1][frame], source[2])
            if np.max(np.abs(mean - reduced)) > 0.501 / (219 * source[2]):
                raise ValueError(f"area reduction or sample alignment failed at {frame}")
        va = block_mean(a * a) - ma * ma
        vb = block_mean(b * b) - mb * mb
        cov = block_mean(a * b) - ma * mb
        ssim = ((2 * ma * mb + 0.01**2) * (2 * cov + 0.03**2)
                / ((ma * ma + mb * mb + 0.01**2) * (va + vb + 0.03**2)))
        squared = block_mean(np.square(a - b))
        smoke = CENTRE & (ma > THRESHOLD)
        for region, mask in (("full", slice(None)), ("smoke", smoke)):
            n = squared[mask].size
            if not n:
                raise ValueError(f"empty smoke mask in frame {frame}")
            mse = float(squared[mask].mean())
            yield dict(frame=frame, seconds=frame / FPS, region=region, blocks=n,
                       ssim=float(ssim[mask].mean()), mse=mse, psnr_db=psnr(mse))


def temporal_rows(ref, cand):
    for frame in range(COUNT):
        a, b = (normalized(source[1][frame], source[2]) for source in (ref, cand))
        smoke = CENTRE & (a > THRESHOLD)
        if frame:
            da, db = a - prev_a, b - prev_b
            error = np.abs(da - db)
            for region, mask in (("full", slice(None)), ("smoke", smoke | prev_smoke)):
                n = error[mask].size
                if not n:
                    raise ValueError(f"empty smoke mask at interval ending in frame {frame}")
                yield dict(frame=frame, seconds=frame / FPS, region=region, blocks=n,
                           ref_change=float(np.abs(da[mask]).mean()),
                           candidate_change=float(np.abs(db[mask]).mean()),
                           change_mae=float(error[mask].mean()))
        prev_a, prev_b, prev_smoke = a, b, smoke


def summarize(spatial, temporal, region):
    s = [row for row in spatial if row["region"] == region]
    t = [row for row in temporal if row["region"] == region]
    worst_s = min(s, key=lambda x: x["ssim"])
    worst_t = max(t, key=lambda x: x["change_mae"])
    return dict(
        spatial_frames=len(s),
        min_spatial_blocks=min(x["blocks"] for x in s),
        mean_ssim=float(np.mean([x["ssim"] for x in s])),
        min_ssim=worst_s["ssim"], min_ssim_frame=worst_s["frame"],
        psnr_db=psnr(np.mean([x["mse"] for x in s])),
        temporal_intervals=len(t),
        mean_ref_change=float(np.mean([x["ref_change"] for x in t])),
        mean_candidate_change=float(np.mean([x["candidate_change"] for x in t])),
        mean_change_mae=float(np.mean([x["change_mae"] for x in t])),
        p95_change_mae=float(np.percentile([x["change_mae"] for x in t], 95)),
        max_change_mae=worst_t["change_mae"], max_change_frame=worst_t["frame"],
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--out", required=True, type=Path)
    args = parser.parse_args()
    if args.out.exists() and any(args.out.iterdir()):
        parser.error(f"choose an empty directory for --out: {args.out}")
    ref_path, cand_path = args.reference.resolve(), args.candidate.resolve()
    ref_meta, cand_meta = probe(ref_path), probe(cand_path)
    with tempfile.TemporaryDirectory(prefix="kasumi-quality-") as scratch:
        ref = decode(ref_path, ref_meta, Path(scratch) / "ref")
        cand = decode(cand_path, cand_meta, Path(scratch) / "candidate")
        spatial = list(spatial_rows(ref, cand))
        temporal = list(temporal_rows(ref, cand))
        del ref, cand
    report = dict(
        reference=ref_meta, candidate=cand_meta, reference_is_prism=ref_meta["sha256"] == PRISM,
        samples=SAMPLES, smoke_block_box_xyxy=[140, 60, 340, 151], smoke_threshold=THRESHOLD,
        full=summarize(spatial, temporal, "full"), smoke=summarize(spatial, temporal, "smoke"),
        method_sha256=sha256(Path(__file__)), python=platform.python_version(), numpy=np.__version__,
        ffmpeg=subprocess.check_output(["ffmpeg", "-version"], text=True).splitlines()[0],
    )
    args.out.mkdir(parents=True, exist_ok=True)
    for name, rows in (("spatial", spatial), ("temporal", temporal)):
        with (args.out / f"{name}.csv").open("x", newline="") as f:
            writer = csv.DictWriter(f, fieldnames=rows[0].keys())
            writer.writeheader()
            writer.writerows(rows)
    result = json.dumps(report, indent=2, allow_nan=False)
    with (args.out / "summary.json").open("x") as f:
        f.write(result + "\n")
    print(result)


if __name__ == "__main__":
    main()
