"""Opt-in CAE refinement. Every trial has an independent case and receipt."""

import math

import project as pr
from solvers import refine_shock, refine_water, steady

# These two limits are absolute forces derived from a fixed relative criterion.
LOADS = {
    "最終圧力補正の荷重誤差上限（荷重の 0.5 %）": "wall",
    "最大荷重の圧力補正誤差上限（最大の 0.5 %）": "wall_peak",
}
NUMERICAL = {
    "shock": {"nx", "scheme"},
    "water": {"mesh", "substeps"},
    **{
        key: {"resolution", "levels", "surface_refine", "edge_refine"}
        for key in steady.SPECS
    },
}


def steady_trials(p):
    r = p["resolution"]
    if p["shape"] in {"cuboid", "solid"}:
        # Spend the near-wall budget on edges. The nominal face and edge
        # counts are proportional to r*face and r*face*edge, respectively.
        if p["surface_refine"] == 5 and p["edge_refine"] == 1:
            yield {"edge_refine": 1.25}
        face = max(1.0, math.ceil(24 / r) / 4)
        yield {"surface_refine": face, "edge_refine": 3.0}
        yield {"surface_refine": max(1.0, face - 0.25), "edge_refine": 4.0}
    elif p["shape"] == "sphere":
        for factor in (2.0, 3.0, 4.0, 5.0):
            if factor > p["surface_refine"]:
                yield {"surface_refine": factor}
    elif p["shape"] in {"circle", "profile", "plate"}:
        for n in range(p["levels"] + 1, 4):
            yield {"levels": n}
    else:
        for _ in range(2):
            if r >= 40:
                break
            r = min(40, 2 * r)
            yield {"resolution": r}


def candidates(key, p):
    """Return only changes to the original (never to the previous attempt)."""
    if key not in NUMERICAL:
        raise ValueError("自動再計算の対象は定常流・配管・伝熱・衝撃波・水槽です。")
    base = pr.checked(key, p)
    propose = {"shock": refine_shock.candidates, "water": refine_water.candidates}.get(
        key, steady_trials
    )
    seen = set()
    for override in propose(base.copy()):
        if not override.keys() <= NUMERICAL[key]:
            raise ValueError("再計算中に物理条件が変更されました。")
        updated = pr.checked(key, base | override)
        change = {k: v for k, v in updated.items() if v != base[k]}
        token = tuple(change.items())
        if change and token not in seen:
            seen.add(token)
            yield change


def criteria(key, report):
    """Represent the actual criterion, including relative-to-load tolerances."""
    metrics = report["metrics"]
    values = (
        {row[0]: row[-1] for row in metrics} if isinstance(metrics, list) else metrics
    )
    rules = {}
    for name, value, op, limit, unit in report["checks"]:
        if name in rules or not math.isfinite(limit):
            raise ValueError(f"検査項目の重複または上限の異常  {name}")
        pr.acceptable((name, value, op, limit, unit))
        if key == "water" and name in LOADS:
            field = LOADS[name]
            if limit != 0.005 * abs(values[field]):
                raise ValueError(f"荷重に比例する上限が一致しません  {name}")
            limit = ("relative", field, 0.005)
        rules[name] = (op, limit, unit)
    if not rules:
        raise ValueError("検査項目がありません。")
    return rules


def require_preserved(previous, current):
    if not previous.items() <= current.items():
        raise ValueError("元の検査項目、単位または判定条件が失われました。")


def _walk(root, base, solve=None):
    key, p = base["model"], base["parameters"]
    source = pr.source_info()
    preserved, attempts = {}, []
    same = True
    options = iter(candidates(key, p))
    change = {}
    while True:
        folder = root / f"attempt-{len(attempts):02}"
        if solve:
            solve(folder, p | change)
        if folder.is_symlink():
            raise ValueError("試行ディレクトリが不正です。")
        case = pr.load(folder / "case.json")
        if (
            case["model"] != key
            or case["parameters"] != p | change
            or case.get("geometry_sha256") != base.get("geometry_sha256")
            or case["geometry"] != base["geometry"]
        ):
            raise ValueError("再計算の条件または形状が一致しません。")
        status = pr.verify(folder)
        same &= status["same_sources"]
        current = criteria(key, pr.load(folder / "report.json"))
        require_preserved(preserved, current)
        preserved = current
        attempts.append(
            {
                "folder": folder.name,
                "override": change,
                "receipt": pr.digest(folder / "receipt.json"),
                "missed": status["missed"],
            }
        )
        if status["passed"]:
            break
        change = next(options, None)
        if change is None:
            break
    if {p.name for p in root.glob("attempt-*")} != {a["folder"] for a in attempts}:
        raise ValueError("試行回数が一致しません。")
    if solve and (not same or pr.source_info() != source):
        raise ValueError("再計算中にソースが変更されました。")
    return {
        "model": key,
        "attempts": attempts,
        "final": folder.name,
        "passed": status["passed"],
    }, same


def run(root, key, p, label, suffix, payload, calculate):
    if key not in NUMERICAL:
        raise ValueError("このモデルでは自動再計算に対応していません。")
    p = pr.checked(key, p)
    file = pr.geometry(p, suffix, payload)
    pr.check_label(label)
    base = {"model": key, "parameters": p, "geometry": file}
    if file:
        import hashlib

        base["geometry_sha256"] = hashlib.sha256(payload).hexdigest()
    root.mkdir(mode=0o700, parents=True)

    def solve(folder, params):
        pr.create(folder, key, params, label, suffix, payload)
        if calculate(folder, quiet=True) == 2:
            raise RuntimeError(
                f"{folder.name} の計算に失敗しました。progress.json を確認してください。"
            )

    record, _ = _walk(root, base, solve)
    pr.store(root / "refinement.json", record)
    return record


def verify(root):
    base = pr.load(root / "attempt-00" / "case.json")
    record, same = _walk(root, base)
    if record != pr.load(root / "refinement.json"):
        raise ValueError("再計算の履歴と保存された記録が一致しません。")
    return record | {"same_sources": same}
