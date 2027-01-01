"""三次元材料の強楕円性と、せん断を見分けられる計測条件を調べます。

material は入力した軸対称伸長の判定と単純せん断による較正値です。
benchmark は固定材料での静的な二解、局所材料試験、別の圧力での強制運動です。
数値はすべて有理数の文字列で返します。
"""

import argparse
import json
from fractions import Fraction as Q
from inspect import signature

from .cubic_flux import rational


def _material(a, b, k, p, d):
    """The two distinct shear wells exist only for a > 2b."""
    minimum = 2 * k / 3 * (4 * b**2 - a**2)
    well_squared = (a**2 - 4 * b**2) / 2
    # On the zero-shear-traction branch the current area factor is a*b.
    normal = -2 * k * b**3 - p / (a * b**3)
    return {
        "minimum": str(minimum),
        "strongly_elliptic": minimum > 0,
        "well_squared": str(well_squared) if well_squared > 0 else None,
        "fluid_pressure": str(-normal / (a * b)) if well_squared > 0 else None,
        "normal_difference": str(4 * k * d**2 / 3),
        "quartic_difference": str(2 * k * d**2 / 3),
        "scope": (
            "面圧は異なる二つのせん断極小点がある場合だけ表示します。"
            "法線力差は a=b=1、せん断量 probe での値です。"
            "現行則から、normal_difference は第一の代替則、"
            "quartic_difference は4次同次の弾性項を保つ改良則の値を引きます。"
        ),
    }


def _tent(h):
    # One period of the oscillation, on the solid side. Every lattice
    # point has zero displacement and each half-cell has slope ±4.
    samples = []
    for i in range(9):
        z = h * (Q(i, 8) - 1)
        w = 4 * min(z + h, -z)
        samples.append({"z": str(z), "plus": str(w), "minus": str(-w)})
    return {
        "samples": samples,
        "grid_difference": "0",
        "position_error": str(2 * h),
        "gradient_error": "4",
        "scope": "二解に対する最悪誤差の最小値。位置はセル中央、勾配は折れ点を除く固体内。",
    }


def _normal(s):
    """Normal component of the first Piola traction on the third face."""
    return Q(8, 9) * (s**2 - 16) - Q(3, 2)


def _probe(d, noise):
    plus, minus = _normal(4 + d), _normal(-4 + d)
    threshold = 64 * d / 9
    return {
        "plus": str(plus),
        "minus": str(minus),
        "plus_interval": [str(plus - noise), str(plus + noise)],
        "minus_interval": [str(minus - noise), str(minus + noise)],
        "noise_threshold": str(threshold),
        "separated": noise < threshold,
        "scope": "局所の傾き +4 と −4 に同じせん断増分を与える材料試験。流体の再平衡は扱いません。",
    }


def _pulse(n):
    # The clamped, forced pulse starts at shear zero. Its equilibrium
    # pressure differs from that of the two static corrugations.
    return {
        "frequency": str(n),
        "centre_speed": str((n + 2) / n**2),
        "integrated_force_bound": str(2048 / n**2),
        "ratio_lower": str((n + 2) / 2048),
        "fluid_pressure": str(-_normal(0) / 6),
        "scope": "別の圧力条件での強制運動。時刻1の中心速度と、体積力の時間積分の上限から得た比の下限。",
    }


def analyze(
    axial="6",
    lateral="1",
    stiffness="2/3",
    pressure="1",
    step="1/8",
    probe="1/16",
    noise="0",
    frequency="8192",
):
    """Evaluate the formulas in material_acoustic, material_repair,
    material_layer, material_minimax and material_pulse, using exact inputs.
    This independent Python evaluation is not verified Lean code.
    """
    a, b, k, p, h, d, eta, n = map(
        rational, (axial, lateral, stiffness, pressure, step, probe, noise, frequency)
    )
    if not a >= b > 0:
        raise ValueError("axial ≥ lateral > 0 が必要です。")
    if k <= 0 or p <= 0:
        raise ValueError("stiffness と pressure は正にしてください。")
    if h <= 0 or d <= 0 or eta < 0 or n < 1:
        raise ValueError("step > 0、probe > 0、noise ≥ 0、frequency ≥ 1 が必要です。")
    return {
        "input": {
            "axial": str(a),
            "lateral": str(b),
            "stiffness": str(k),
            "pressure": str(p),
            "step": str(h),
            "probe": str(d),
            "noise": str(eta),
            "frequency": str(n),
        },
        "material": _material(a, b, k, p, d),
        "benchmark": {
            "scope": (
                "軸伸長6、横伸長1、剛性2/3、圧力係数1に固定した例。"
                "観測値は静的な二解で共通です。エネルギーは単位参照体積あたり、"
                "固体圧力は体積項、密度は現配置の値です。"
            ),
            "axial": "6",
            "lateral": "1",
            "stiffness": "2/3",
            "pressure": "1",
            "tent": _tent(h),
            "observations": {
                "solid_jacobian": "6",
                "fluid_jacobian": "2",
                "liquid_density": "1",
                "gas_density": "1/2",
                "solid_pressure": "1/36",
                "fluid_pressure": "1/4",
                "normal_piola": str(_normal(4)),
                "solid_energy": "431/2",
                "fluid_energy": "1/2",
                "solid_cauchy_diagonal": ["5183/36", "-1/4", "-1/4"],
            },
            "probe": _probe(d, eta),
            "pulse": _pulse(n),
        },
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name, param in signature(analyze).parameters.items():
        default = param.default
        parser.add_argument("--" + name, default=default, help="既定値 " + default)
    try:
        result = analyze(**vars(parser.parse_args()))
    except ValueError as exc:
        parser.error(str(exc))
    print(json.dumps(result, ensure_ascii=False, indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
