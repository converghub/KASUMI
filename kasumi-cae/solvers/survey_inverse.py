"""Reference-free inverse maps. No material constants or fields enter here.

Inputs are only duration, mesh, instrument integrals or comparison
increments, and deterministic absolute error budgets. Coefficients are
evaluated on unit vectors to bound all box perturbations, including
any dependence across samples. The centers can be noisy.
"""

from dataclasses import dataclass
from fractions import Fraction as Q

from .impact_core import ONE, ZERO, Resolution, positive
from .impact_interval import I
from .impact_report import printed
from .survey_cone import check as consistency
from .survey_grid import cut, deviations, factors, probes, replays

HEATS = ("shock", "drag", "viscous", "solid", "slip")
DEFECTS = ("space", "time", "iteration")
EIGHT = HEATS + DEFECTS
THERMAL = ("flat", "wide", "inner", "outer", "lower")
MIXED = ("flat", "wide", "run", "hold", "replay")
STOPS = ("target", "frozen", "half")
LAYOUTS = {"thermal": THERMAL, "mixed": MIXED, "stops": STOPS}
LABELS = dict(
    zip(
        EIGHT,
        (
            "衝撃加熱",
            "成分間の抵抗加熱",
            "液体の粘性加熱",
            "固体の粘性加熱",
            "界面の滑り加熱",
            "空間誤差",
            "時間誤差",
            "反復誤差",
        ),
        strict=True,
    )
)

# ImpactLensExact.broadRows. The common denominator 3 is the width
# increment. No numerical matrix factorization or condition test.
BROAD = tuple(
    tuple(I(Q(item) / 3) for item in line.split())
    for line in (
        "4 -1 0 0 0",
        "-686936/7237917 0 932024/380943 -98536/42327 -19096/804213",
        "-8048000/7237917 0 -515500/380943 54500/42327 947000/804213",
        "-6328000/6476031 0 -1074500/6476031 1550500/719559 -728000/719559",
        "48560441/41014863 1 -2002136/2158677 -267296/239853 -647456/4557207",
    )
)


@dataclass(frozen=True)
class Sample:
    value: Q
    error: Q

    def __post_init__(self):
        if type(self.value) is not Q or type(self.error) is not Q or self.error < 0:
            raise ValueError("読みと非負の絶対誤差は有理数で指定してください。")


def schedule(T, d, mode):
    if mode == "thermal":
        return (None,) * 5
    if mode == "mixed":
        return None, None, *replays(T)
    if mode == "stops":
        return probes(d)
    raise ValueError("未知の観測方式です。")


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def mixed_coefficients(T):
    a, _, d = replays(T)
    coarse = factors(T, a)
    v = I(Q(d.n + 1, 28 * d.n))
    u = I(Q(d.n - 1, 4 * d.n))
    z = factors(T, d)["net"] if d.j else -cut(I(T / d.n))
    c = coarse["cut"]
    b = positive(coarse["net"], "一段の正の係数")
    spread = b + c
    # Recheck the inequalities of ImpactDesignWeights.Stable.
    if not (
        spread.lo >= Q(1, 4)
        and (-14 * (u - v) * b).hi <= (u + z).lo
        and (u + z).hi <= (14 * (u - v) * c).lo
        and (1 + 14 * v + 2 * abs(z) / spread).hi <= (16 * u).lo
    ):
        raise Resolution("比較計算の復元係数の上限を確認できません。")
    return spread, c, u, v, z


def mixed(coeff, y):
    spread, c, u, v, z = coeff
    total, wide, run, hold, replay = y
    moving = (wide - total) / 3
    drag = (run - hold) / spread
    solid = -14 * (hold + c * drag)
    liquid = (z * drag - replay - v * solid) / u
    return total - moving, drag, liquid, solid, moving - drag - liquid - solid


def triple(g, bridge, y):
    trial, hold, half = y
    drag = (trial - hold) / g["gain"]
    return (
        2 * half - hold + bridge * drag,
        2 * (hold - half) + (g["exact"] - bridge) * drag,
        g["damping"] * drag,
    )


def rows(T, d, mode, g):
    """Return the full rows, after composing the recovery and error maps."""
    if mode == "stops":
        bridge = 2 * cut(I(T / (2 * d.n))) - g["cut"]

        def apply(y):
            return triple(g, bridge, y)
    else:
        coeff = mixed_coefficients(T) if mode == "mixed" else None

        def apply(y):
            x = (
                tuple(dot(row, y) for row in BROAD)
                if coeff is None
                else mixed(coeff, y)
            )
            return *x, *deviations(d, g, *x[1:4])

    n = len(LAYOUTS[mode])
    columns = [apply([ONE if i == j else ZERO for i in range(n)]) for j in range(n)]
    return tuple(zip(*columns, strict=True))


def recover(row, values, errors):
    """Bound the box image around the printed center, with rounding accounted for."""
    center = dot(row, values)
    allowance = dot(tuple(map(abs, row)), errors)
    saved = printed(center, allowance)
    band = center + I(-allowance.hi, allowance.hi)
    return {
        "value": saved["value"],
        "radius": saved["radius"],
        "bounds": band,
        "noise": allowance,
        "rounding": saved["allowance"],
    }


def contradiction(fields):
    """Necessary tests only. Passing them cannot establish realizability."""
    issues = []
    for k, v in fields.items():
        box = v["bounds"]
        if (k in (*HEATS, "time") and box.hi <= 0) or (
            k in ("space", "iteration") and box.lo >= 0
        ):
            issues.append(LABELS[k] + "の符号")
    if "viscous" in fields:
        F, S = (fields[k]["bounds"] for k in ("viscous", "solid"))
        if 2 * S.hi < 7 * F.lo or S.lo >= 7 * F.hi:
            issues.append("固体と液体の粘性加熱の比")
    return issues


def decode(T, d, mode, readings, g=None):
    keys = LAYOUTS[mode]
    if set(readings) != set(keys):
        raise ValueError("測定値の種類が観測方式と一致しません。")
    values = [I(readings[k].value) for k in keys]
    errors = [I(readings[k].error) for k in keys]
    g = g or factors(T, d)
    matrix = rows(T, d, mode, g)
    names = DEFECTS if mode == "stops" else EIGHT
    fields = {
        name: recover(row, values, errors)
        for name, row in zip(names, matrix, strict=True)
    }
    if mode == "stops":
        flat = max(x.hi for x in errors)
        # Exact maximum row mass at this step. The uniform theorem
        # 3+64/(7e) needs eps≤1/2 and is independent of this check.
        ceiling = max(sum(abs(c) for c in row).hi for row in matrix) * flat
        combined = values[0] + I(-errors[0].hi, errors[0].hi)
    else:
        if mode == "mixed":
            t = max(x.hi for x in errors[:2])
            r = max(x.hi for x in errors[2:])
            ceiling = max(t + 2 * t / 3, 2 * t / 3 + 16 * r)
        else:
            ceiling = 5 * max(x.hi for x in errors) / 3
        joint = [sum(row) for row in zip(*matrix[-3:], strict=True)]
        combined = recover(joint, values, errors)["bounds"]
    compatible = consistency(T, d, mode, tuple(readings[k] for k in keys), g)
    issues = contradiction(fields)
    if compatible["kind"] == "excluded":
        compatible["channels"] = list(keys)
        issues.append("測定区間と加熱条件の同時成立")
    if issues and compatible["kind"] == "compatible":
        raise ArithmeticError("符号条件と同時検査が矛盾しました。")
    return {
        "estimates": fields,
        "inconsistent": issues,
        "compatibility": compatible,
        "increment": combined,
        "analytic_limit": I(ceiling),
        "saved_limit": I(max(x["radius"].hi for x in fields.values())),
    }
