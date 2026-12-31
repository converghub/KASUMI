"""Replay normal-shock estimates from the exact input, never from executable text."""

import io
import json
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

from .cubic_flux import evaluate, rational
from .cubic_lean import module
from .survey_archive import read
from .thermo_case import strict_json

CASE_BYTES = 4096
_NAMES = ("input.json", "result.json", "Proof.lean")
_KEYS = {"gamma", "rho", "drop", "mach", "terms", "heat"}


def _text(obj):
    return (
        json.dumps(obj, allow_nan=False, ensure_ascii=False, indent=2) + "\n"
    ).encode()


def analyze(request):
    if type(request) is not dict or request.keys() != _KEYS:
        raise ValueError("加熱流束の計算条件を確認してください。")

    def optional(key):
        return None if request[key] is None else rational(request[key])

    result = evaluate(
        rational(request["gamma"]),
        rational(request["rho"]),
        rational(request["drop"]),
        optional("mach"),
        request["terms"],
        optional("heat"),
    )
    return result, {
        "input.json": _text(result["input"]),
        "result.json": _text(result),
        "Proof.lean": module(result).encode(),
    }


def archive(files):
    buf = io.BytesIO()
    with ZipFile(buf, "w") as z:
        for name in _NAMES:
            z.writestr(ZipInfo(name), files[name], compress_type=ZIP_DEFLATED)
    return buf.getvalue()


def save(folder, files):
    folder.mkdir(mode=0o700, parents=True, exist_ok=False)
    for name in _NAMES:
        with (folder / name).open("xb") as stream:
            stream.write(files[name])


def verify(folder):
    if (
        folder.is_symlink()
        or not folder.is_dir()
        or {p.name for p in folder.iterdir()} != set(_NAMES)
    ):
        raise ValueError("入力・結果・証明の3ファイルを指定してください。")
    result, files = analyze(strict_json(read(folder / "input.json", CASE_BYTES)))
    for name, expected in files.items():
        if read(folder / name, len(expected)) != expected:
            raise ValueError(f"{name} が再計算の結果と一致しません。")
    return result
