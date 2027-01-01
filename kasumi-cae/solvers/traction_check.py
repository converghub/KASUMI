"""三相立方体の初速度を、固液境界または固体底面の必要条件で検査します。

各入力は整数・小数・分数を表す文字列です。約分後の分子・分母は各64桁以内です。
測定誤差と速度勾配の変動上限は入力側で保証してください。
"""

import argparse
import json
from pathlib import Path

from .cubic_flux import rational
from .thermo_case import strict_json

_CASE_BYTES = 4096
_KEYS = ("y0", "h", "ux0", "ux_y", "uy0", "uy_x", "epsilon", "Kx", "Ky")


def analyze(request):
    """Bound the absolute symmetric shear sum at the base point."""
    if type(request) is not dict or request.keys() != set(_KEYS):
        raise ValueError(f"必要な項目は {', '.join(_KEYS)} です。")
    data = {}
    for key in _KEYS:
        try:
            data[key] = rational(request[key])
        except ValueError as exc:
            raise ValueError(f"{key} の値を確認してください。{exc}") from exc
    y0, h = data["y0"], data["h"]
    if y0 not in (0, -1):
        raise ValueError("y0 は固液境界の 0 または固体底面の -1 を指定してください。")
    if not 0 < h <= 1:
        raise ValueError("刻み幅 h は 0 より大きく 1 以下にしてください。")
    if min(data["epsilon"], data["Kx"], data["Ky"]) < 0:
        raise ValueError("epsilon、Kx、Ky には非負の上限が必要です。")

    # Integrating each derivative deviation from 0 to h costs K*h²/2.
    # Four measured values occur with coefficients of absolute value one.
    increment = (data["ux_y"] - data["ux0"]) + (data["uy_x"] - data["uy0"])
    allowance = 4 * data["epsilon"] + (data["Kx"] + data["Ky"]) * h**2 / 2
    excess = abs(increment) - allowance
    return {
        "status": "incompatible" if excess > 0 else "inconclusive",
        "signed_increment": str(increment),
        "allowance": str(allowance),
        "excess": str(excess),
        "lower_bound": str(max(0, excess / h)),
        "upper_bound": str((abs(increment) + allowance) / h),
        "signed_interval": [
            str((increment - allowance) / h),
            str((increment + allowance) / h),
        ],
        "input": {k: str(v) for k, v in data.items()},
        "face": "固液境界" if y0 == 0 else "固体底面",
        "target": "|∂y ux(p) + ∂x uy(p)|",
        "interval_scope": "signed_interval は初速度の微分和の有符号区間。上下限はその絶対値。測定と変動条件だけから得た範囲です。",
        "assumptions": [
            "共通物質写像の Motion.Balance が正の時間区間で成立。圧力は 1/J²、外圧は 1/(1+ct)⁶。固体底面にも同じ外圧を課し、接線外力や粘性応力は含みません。",
            "KASUMI threePhase の立方体 [-1,1]³ で、固体 y≤0、水 0<y≤1/2、気体 y>1/2。",
            "初期配置は恒等写像。初速度は C¹ で、初期の正の時間区間で物質の位置が時空間に C² 延長できる解を対象とします。",
            "p=(0,y0,0)。ux0 と uy0 は p、ux_y は p+h e_y、uy_x は p+h e_x の初速度成分です。各測定の絶対誤差は epsilon 以下です。",
            "0≤s≤h で |∂y ux(p+s e_y)−∂y ux(p)| ≤ Kx s、|∂x uy(p+s e_x)−∂x uy(p)| ≤ Ky s。",
        ],
        "interpretation": (
            "上の仮定の下で下限が正となり、対象の解に必要なせん断微分和ゼロと矛盾します。"
            if excess > 0
            else "この測定では必要条件との矛盾を示せません。解の存在は未判定です。"
        ),
    }


def check(path):
    with Path(path).open("rb") as stream:
        raw = stream.read(_CASE_BYTES + 1)
    if len(raw) > _CASE_BYTES:
        raise ValueError("4 KiB 以下の入力ファイルを指定してください。")
    return analyze(strict_json(raw))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", type=Path, help="初速度の測定値と誤差上限の JSON")
    args = parser.parse_args()
    try:
        result = check(args.case)
    except (OSError, ValueError) as exc:
        parser.error(str(exc))
    print(json.dumps(result, ensure_ascii=False, indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
