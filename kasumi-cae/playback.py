"""Export a verified three-phase run to a self-contained HTML viewer."""

import argparse
import base64
import gzip
import hashlib
import io
import json
from pathlib import Path

import numpy as np

import project
from local_server import _volume

WEB = Path(__file__).resolve().parent / "web"


def _b64(data):
    return base64.b64encode(data).decode("ascii")


def _module():
    """Bundle the existing renderer and its local ES module imports in order."""
    modules = {}
    for name in ("util", "scene", "coupled_scene", "encounter", "playback"):
        source = (WEB / f"{name}.js").read_text(encoding="utf-8")
        for key, url in modules.items():
            for quote in ("'", '"'):
                source = source.replace(
                    f"{quote}./{key}.js{quote}", f"{quote}{url}{quote}"
                )
        if name == "playback":
            return source
        modules[name] = "data:text/javascript;base64," + _b64(source.encode())


def _sha(data):
    return _b64(hashlib.sha256(data.encode()).digest())


def _record(folder):
    receipt = project.load(folder / "receipt.json")
    result = project.verify(folder)
    if not result.get("coupled"):
        raise ValueError("三相格子の計算を選択してください。")
    if project.load(folder / "receipt.json") != receipt:
        raise ValueError("照合中に記録が変更されました。")

    def read(name):
        data = (folder / name).read_bytes()
        if hashlib.sha256(data).hexdigest() != receipt["files"][name]:
            raise ValueError("照合後に結果ファイルが変更されました。")
        return data

    report = json.loads(read("report.json"))
    params = json.loads(read("case.json"))["parameters"]
    grid = report["coupled"]
    keys = [
        "vorticity",
        "strain",
        "velocity_bound",
        "displacement_bound",
        *[k for k, _ in grid["channels"]],
    ]
    fields = {k: label for k, label, _ in report["fields"]}
    # One lossless geometry packet and a stack of binary64 scalar fields per
    # frame. Selecting a different field never fetches or reloads the mesh.
    frames = []
    for i, (name, _) in enumerate(report["frames"]):
        with np.load(io.BytesIO(read(name)), allow_pickle=False) as data:
            packet = _volume(data, report, "overview", i)
            values = b"".join(np.asarray(data[k], dtype="<f8").tobytes() for k in keys)
            frames.append(
                _b64(gzip.compress(packet + values, compresslevel=5, mtime=0))
            )
    contact = None
    if grid.get("encounter"):
        with np.load(
            io.BytesIO(read("coupled-contact.npz")), allow_pickle=False
        ) as data:
            sig = _volume(
                data, report, "overview", None, instant=grid["encounter"]["time"]
            )
            contact = _b64(gzip.compress(sig, compresslevel=5, mtime=0))
    return {
        "grid": grid,
        "contact": contact,
        "mach": params["shock_mach"],
        "swirl": params["swirl"],
        "fields": [[k, fields[k]] for k in keys],
        "frames": frames,
        "scope": report["scope"],
        "notes": report["notes"],
        "quality": report["quality"],
        "sourceMatch": result["same_sources"],
        "digest": receipt["files"]["coupled-grid.txt"],
    }


def export(folder, output):
    output = Path(output)
    if output.suffix.lower() != ".html":
        raise ValueError("保存先は新規の .html ファイルを指定してください。")
    if output.exists():
        raise FileExistsError("保存先のファイルはすでに存在します。")
    # Results are inert JSON, never interpolated into executable source or
    # markup. Escape every tag opener, including the end tag of the data block.
    record = json.dumps(_record(Path(folder)), allow_nan=False, separators=(",", ":"))
    script = _module()
    style = "\n".join(
        (WEB / name).read_text(encoding="utf-8")
        for name in ("playback.css", "encounter.css")
    )
    page = (
        (WEB / "playback.html")
        .read_text(encoding="utf-8")
        .replace("SCRIPT_SHA256", _sha(script))
        .replace("STYLE_SHA256", _sha(style))
        .replace("/* SCRIPT */", script)
        .replace("/* STYLE */", style)
        .replace("/* RECORD */", record.replace("<", r"\u003c"))
    )
    with output.open("x", encoding="utf-8") as file:
        file.write(page)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path, help="三相格子の計算結果フォルダ")
    parser.add_argument("output", type=Path, help="新規の HTML ファイル")
    args = parser.parse_args()
    try:
        export(args.folder, args.output)
    except (OSError, ValueError, RuntimeError, KeyError) as exc:
        parser.exit(1, f"出力できません。{exc}\n")
    print(args.output)
