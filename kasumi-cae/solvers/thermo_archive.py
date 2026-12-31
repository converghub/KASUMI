"""Replayable shock-heating calculation with a small algebraic certificate.

Verification parses the input, checks the certificate without solving an
optimization problem, and reconstructs all file bytes. It never executes
the supplied Lean text. Run Lean separately for kernel verification.
"""

import io
import json
import re
from fractions import Fraction as Q
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

from .thermo_bounds import Bound
from .thermo_capped import Capped, Limit, Obstruction
from .thermo_case import CASE_BYTES, Experiment, Measured, parse, solve, strict_json
from .thermo_lean import module
from .thermo_report import bounds_csv, summary
from .thermo_surd import Surd

_NAMES = (
    "input.csv",
    "options.json",
    "certificate.json",
    "bounds.csv",
    "result.json",
    "Proof.lean",
)
_MAX = 1024 * 1024


def _json(x):
    return json.dumps(x, ensure_ascii=False, allow_nan=False, indent=2) + "\n"


def _write_surd(x):
    return [str(x.a), str(x.b), str(x.d)]


def _write_limit(x):
    return {
        "energy": _write_surd(x.energy),
        "pressure": _write_surd(x.pressure),
        "temperature": _write_surd(x.temperature),
        "weights": [[i, _write_surd(w)] for i, w in x.weights],
    }


def encode(proof):
    if type(proof) is Measured:
        return {"kind": "measured", "index": proof.index}
    if type(proof) is Bound:
        return {
            "kind": "plane",
            "lower": str(proof.lower),
            "upper": str(proof.upper),
            "price": str(proof.price),
            "thermal": str(proof.thermal),
            "tangent": proof.tangent,
            "weights": [[i, str(w)] for i, w in proof.weights],
        }
    if type(proof) is Capped:
        return {
            "kind": "capped",
            "lower": _write_limit(proof.lower),
            "upper": _write_limit(proof.upper),
        }
    if type(proof) is Obstruction:
        return {
            "kind": "obstruction",
            "weights": [[i, str(w)] for i, w in proof.weights],
        }
    raise ValueError("証明書の型を確認してください。")


def _fraction(x):
    if type(x) is not str or not re.fullmatch(r"-?[0-9]{1,4096}(?:/[0-9]{1,4096})?", x):
        raise ValueError
    return Q(x)


def _surd(x):
    if type(x) is not list or len(x) != 3:
        raise ValueError
    return Surd(*map(_fraction, x))


def _pairs(data, f):
    if type(data) is not list or not 1 <= len(data) <= 3:
        raise ValueError
    return tuple((i, f(x)) for i, x in data)


def _limit(x):
    return Limit(
        _surd(x["energy"]),
        _surd(x["pressure"]),
        _surd(x["temperature"]),
        _pairs(x["weights"], _surd),
    )


def decode(obj):
    try:
        kind = obj["kind"]
        if kind == "measured":
            return Measured(obj["index"])
        if kind == "plane":
            return Bound(
                *(_fraction(obj[k]) for k in ("lower", "upper", "price", "thermal")),
                obj["tangent"],
                _pairs(obj["weights"], _fraction),
            )
        if kind == "capped":
            return Capped(_limit(obj["lower"]), _limit(obj["upper"]))
        if kind == "obstruction":
            return Obstruction(_pairs(obj["weights"], _fraction))
    except (KeyError, TypeError, ArithmeticError, ValueError) as exc:
        raise ValueError("証明書の項目または数値が不正です。") from exc
    raise ValueError("未対応の証明書です。")


def assemble(c: Experiment, proof):
    result = summary(c, proof)
    documents = (
        c.csv(),
        _json(c.options()),
        _json(encode(proof)),
        bounds_csv(result),
        _json(result),
        module(c, proof),
    )
    files = {
        name: value.encode("utf-8")
        for name, value in zip(_NAMES, documents, strict=True)
    }
    if (
        any(len(b) > _MAX for b in files.values())
        or len(files["input.csv"]) > CASE_BYTES
    ):
        raise ValueError(
            "記録ファイルの上限を超えました。物性表の点数か分母を小さくしてください。"
        )
    return result, files


def analyze(request):
    c = parse(request)
    return assemble(c, solve(c))


def archive(files):
    buffer = io.BytesIO()
    with ZipFile(buffer, "w") as z:
        for name in _NAMES:
            z.writestr(ZipInfo(name), files[name], compress_type=ZIP_DEFLATED)
    return buffer.getvalue()


def save(folder, files):
    folder.mkdir(parents=True, exist_ok=False)
    for name in _NAMES:
        with (folder / name).open("xb") as stream:
            stream.write(files[name])


def read(path, limit):
    if path.is_symlink() or not path.is_file():
        raise ValueError(f"通常のファイルを指定してください。{path.name}")
    with path.open("rb") as stream:
        raw = stream.read(limit + 1)
    if len(raw) > limit:
        raise ValueError(f"ファイルが大きすぎます。{path.name}")
    return raw


def verify(folder):
    if (
        folder.is_symlink()
        or not folder.is_dir()
        or {p.name for p in folder.iterdir()} != set(_NAMES)
    ):
        raise ValueError("計算記録には指定の6ファイルのみを入れてください。")
    files = {key: read(folder / key, _MAX) for key in _NAMES}
    cfg = strict_json(files["options.json"])
    if type(cfg) is not dict or "table" in cfg:
        raise ValueError("計算条件を確認してください。")
    c = parse({**cfg, "table": files["input.csv"].decode("utf-8")})
    proof = decode(strict_json(files["certificate.json"]))
    result, expected = assemble(c, proof)
    for name in _NAMES:
        if files[name] != expected[name]:
            raise ValueError(f"{name} が入力と証明書から復元した内容と一致しません。")
    return result
