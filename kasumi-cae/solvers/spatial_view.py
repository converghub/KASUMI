"""Offline view of the recorded spatial bounds. No numerical replay here."""

from decimal import ROUND_CEILING, ROUND_FLOOR, ROUND_HALF_EVEN, Context, Decimal
from fractions import Fraction
from html import escape
from math import ceil, floor, log10

HEATS = ("抗力", "流体", "固体", "滑り", "入口衝撃")
METRICS = (
    ("temporal", "有限成分"),
    ("spatial", "省略成分"),
    ("epsilon", "全残差"),
    ("state", "状態誤差"),
    ("labels", "各場の誤差"),
)


def _number(x, precision=4, rounding=ROUND_CEILING):
    ctx = Context(prec=precision, rounding=rounding)
    value = ctx.divide(Decimal(x.numerator), Decimal(x.denominator))
    return format(value, "E") if value.adjusted() <= -4 else str(value)


def _conditions(case):
    return escape(
        f"M₀ {case['mach']}　T {case['end']}　p {case['degree']}　n {case['steps']}"
    )


def _plot(a, b, low, high):
    # All rows use the same log axis. Omit a zero marker (the text remains).
    def x(value):
        return 24 + 264 * (value - low) / (high - low)

    ticks = []
    stride = max(1, ceil((high - low) / 5))
    for power in [*range(low, high - stride + 1, stride), high]:
        at = x(power)
        ticks.append(
            f'<path d="M{at:.2f} 2v26" stroke="#a7babb"/>'
            f'<text x="{at:.2f}" y="42" text-anchor="middle">1e{power}</text>'
        )
    if a:
        ticks.append(f'<circle cx="{x(log10(a)):.2f}" cy="8" r="5" fill="#006e68"/>')
    if b:
        ticks.append(f'<path d="M{x(log10(b)):.2f} 16l6 6-6 6-6-6Z" fill="#ab4824"/>')
    return '<svg viewBox="0 0 312 46" aria-hidden="true">' + "".join(ticks) + "</svg>"


def _comparison(i, case, ticks, low, high):
    values = [Fraction(case[key], ticks) for key, _ in METRICS]
    cells = "".join(
        f"<div><dt>{name}</dt><dd>{_number(v)}</dd></div>"
        for (_, name), v in zip(METRICS, values, strict=True)
    )
    return (
        f'<div class="run"><a href="#case{i}">{i:02}　{_conditions(case)}</a>'
        f"{_plot(*values[:2], low, high)}<dl>{cells}</dl></div>"
    )


def _heating(i, case, scale, ticks):
    peak = max([1, *map(abs, case["heats"])])
    rows = []
    for name, h, error in zip(HEATS, case["heats"], case["heat_errors"], strict=True):
        center = Fraction(h, scale)
        shown = _number(center, 9, ROUND_HALF_EVEN)
        bound = Fraction(error, ticks) + abs(center - Fraction(shown))
        rows.append(
            f'<tr><th scope="row">{name}'
            f'<span style="width:{100 * abs(h) / peak:.4f}%"></span></th>'
            f"<td>{shown}</td><td>{_number(bound)}</td></tr>"
        )

    def bounds(key):
        lo, hi = (Fraction(n, ticks) for n in case[key])
        return f"[{_number(lo, 7, ROUND_FLOOR)}, {_number(hi, 7)}]"

    lower = Fraction(case["jacobian_lower"], ticks)
    return (
        f'<article id="case{i}"><h3>{i:02}　{_conditions(case)}</h3>'
        "<table><thead><tr><th>熱経路</th><th>積算値</th><th>誤差上限</th></tr></thead>"
        f"<tbody>{''.join(rows)}</tbody></table>"
        f"<p>体積比 ≥ {_number(lower, 7, ROUND_FLOOR)}<br>"
        f"渦度 Z ∈ {bounds('curl')}<br>"
        f"水面の二階差分 ∈ {bounds('bend')}<br>"
        f"収支のずれ ∈ {bounds('balance')}</p></article>"
    )


def render(report: dict) -> str:
    """Render a spatial study using the integer scales of its JSON archive."""
    ticks, scale, cases = report["ticks"], report["scale"], report["cases"]
    powers = [
        log10(Fraction(case[key], ticks))
        for case in cases
        for key, _ in METRICS[:2]
        if case[key]
    ]
    low = floor(min(powers, default=-1))
    high = max(low + 1, ceil(max(powers, default=0)))
    runs = "".join(
        _comparison(i, case, ticks, low, high) for i, case in enumerate(cases, 1)
    )
    heats = "".join(_heating(i, case, scale, ticks) for i, case in enumerate(cases, 1))
    return HEADER + runs + HEAT_KEY + heats + FOOTER


HEADER = """<!doctype html>
<html lang="ja"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>せん断変形の誤差と加熱 | KASUMI</title>
<style>
*{box-sizing:border-box}
body{margin:auto;max-width:1200px;padding:26px;color:#16363b;background:#f6f8f6;
 font:15px/1.65 system-ui,sans-serif;font-variant-numeric:tabular-nums}
h1,h2,h3,p,dl,dd{margin:0}
header{border-bottom:2px solid;padding-bottom:12px}
header b{font-size:12px;letter-spacing:.12em;color:#006e68}
h1{font-size:clamp(22px,4vw,34px)}
h2{margin:24px 0 4px;font-size:19px}
p,dt{font-size:13px;color:#435e64}
.key{margin:8px 0;display:flex;gap:4px 20px;flex-wrap:wrap}
.key b:first-child,dl div:first-child dt{color:#006e68}
.key b:nth-child(2),dl div:nth-child(2) dt{color:#ab4824}
.run,article{background:white;break-inside:avoid;border:1px solid #cbd9d5;padding:12px}
.run{display:grid;align-items:center;grid-template-columns:1fr 1.2fr 2.4fr;gap:12px}
.run+.run{border-top:none}
a{color:#16363b;text-underline-offset:4px;font-size:14px;font-weight:600}
svg{display:block;width:100%;font:14px ui-monospace,monospace;fill:#435e64}
dl{display:grid;grid-template-columns:repeat(5,1fr);gap:8px;text-align:right}
dt{font-size:12px}
dd,td{font:14px/1.6 ui-monospace,monospace}
.grid{display:grid;grid-template-columns:repeat(2,1fr);gap:12px;margin:12px 0 20px}
article{padding:16px;scroll-margin:16px}
article:target{outline:2px solid #006e68}
h3{font-size:15px}
table{width:100%;border-collapse:collapse;margin:8px 0}
th,td{text-align:right;padding:6px 0;border-bottom:1px solid #d1deda}
th:first-child{text-align:left;width:26%}
th{font-size:13px}
thead{color:#435e64}
th span{display:block;border-top:3px solid #006e68;margin-top:2px}
footer{border-top:1px solid #718889;padding:12px 0}
@media(max-width:980px){.run{grid-template-columns:1fr 1fr}dl{grid-column:1/-1}dl dt{font-size:13px}}
@media(max-width:740px){body{padding:12px}.grid,.run{grid-template-columns:1fr}
 svg{max-width:380px;margin:auto}.run,article{padding:10px}
 dl{grid-template-columns:repeat(2,1fr);text-align:left}dl div:last-child{grid-column:1/-1}
 td{font-size:12px}th{font-size:12px}h3,a{font-size:13px}}
@media print{body{padding:0;background:white}h2{break-after:avoid}.grid{display:block}
article{margin-bottom:10px}a{text-decoration:none}svg{max-width:275px}}
</style></head>
<body><header><b>KASUMI　/　三次元材料モデル</b>
<h1>せん断変形の誤差と加熱</h1>
<p>初期の入口衝撃マッハ数 M₀、終了時刻 T、せん断の最高次数 p、時間分割数 n。各条件から終端の加熱量に移動できます。</p>
</header><main>
<h2>空間と時間の分解能を変えたときの上限</h2>
<p>伸縮と p 次までのせん断を計算します。全残差には、時間積分などで生じた有限成分の残差と、計算から省いた全方向の運動方程式の残差を含めます。
状態誤差は時間区間全体、各場の誤差は領域内の全物質点の位置・速度と各勾配の成分に適用します。</p>
<p class="key"><b>● 有限成分の残差（丸めを含む）</b><b>◆ 省略成分の残差</b>
<span>共通の対数軸で左ほど小さく、ゼロは数値のみ表示。1e−6 は 100 万分の 1</span></p>
"""

HEAT_KEY = """
<h2>終端の累積加熱</h2>
<p>棒は各条件で最大の積算値の絶対値を基準にしています。誤差上限には積算値の表示丸めを含みます。
体積比と渦度 Z は時間区間全体での評価です。水面の二階差分は奥行き 3/4、左右の座標 ±3/4 と中央で測った終端の高さから求めます。区間がゼロを含まなければ、3点が一直線に並ぶ可能性を除外できます。収支のずれは数値軌道のエネルギー変化と熱・可逆仕事の和から供給を引いた値です。すべて無次元量です。</p><div class="grid">
"""

FOOTER = """</div></main>
<footer><p>初期領域は [−1, 1]³、中心の一辺 1 の立方体が固体。残りは X₁ ≤ 0 が液体、その上が気体です。
全相が一つの変形写像を共有し、伸縮と無限個のせん断成分を持ちます。付加慣性は 1 です。
5 つの熱経路はモデルで指定し、衝撃は外部の入口から与えます。</p>
<p>Lean で証明した定理の条件を Python の区間演算で評価しています。数値記録の生成は Lean の検証範囲外です。
各相の独立運動、界面での相対滑り、内部を伝わる衝撃波を含む一般の流れとの差は誤差上限に含みません。</p>
</footer></body></html>
"""
