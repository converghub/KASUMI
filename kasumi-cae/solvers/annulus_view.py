"""Offline cross-section explorer and replayed power ledger for annulus.py."""

import argparse
import json
import math
from decimal import Decimal, localcontext
from pathlib import Path

from . import annulus
from .driven_view import _reading

NAMES = {
    "shock": "衝撃波の不可逆熱",
    "drag": "液体の抵抗",
    "liquid": "液体の粘性",
    "solid": "固体の粘性",
    "slip": "外筒の滑り",
    "alpha": "α　抵抗係数",
    "mu": "μ　液体粘性",
    "eta": "η　固体粘性",
    "beta": "β　滑り摩擦",
    "det": "液体の行列式",
    "T0": "T₀　気液面",
    "Tm": "Tₘ　液体の等面積点",
    "TL": "Tʟ　液固面",
    "TO": "Tᴏ　外筒",
    "gamma": "γ　軸力",
    "s": "s　相対滑り速度",
    "rev": "衝撃面の可逆圧縮",
    "compression": "下流の圧縮仕事",
    "kinetic": "気体の法線運動",
    "internal": "気体の内部エネルギー",
    "liquidWork": "液体の運動",
    "solidWork": "固体の半径運動と弾性",
    "axialWork": "固体の軸運動",
    "incoming": "気体の流入",
    "outerPower": "外筒の半径仕事",
    "sleevePower": "外筒の軸仕事",
    "gasResidual": "気体の収支",
    "internalResidual": "内部エネルギーの収支",
    "receiverResidual": "液体と固体の収支",
    "splitResidual": "5熱分離の収支",
    "totalResidual": "全エネルギーの収支",
}


def _table(source, keys, heat=False):
    rows = []
    if heat:
        peak = max(source[k]["rk"] for k in keys)
    for k in keys:
        value, error = _reading(source[k])
        bar = ""
        if heat and peak > 0:
            width = 100 * max(source[k]["rk"] / peak, 0)
            bar = f'<span class="bar" style="width:{width:.5g}%"></span>'
        rows.append(
            f'<tr><th scope="row">{NAMES[k]}{bar}</th><td>{value}</td><td>{error}</td></tr>'
        )
    return (
        '<table><thead><tr><th scope="col">項目</th><th scope="col">表示値</th>'
        '<th scope="col">絶対誤差上限</th></tr></thead><tbody>'
        + "".join(rows)
        + "</tbody></table>"
    )


def _section(budget):
    """An equal-scale transverse section. The upstream core is uncomputed."""
    outer = budget["rO"]["rk"]
    radii = {k: 164 * budget[k]["rk"] / outer for k in ("front", "q", "rm", "rL", "rO")}
    marks = []
    for j in range(60):
        start = 171 if j % 5 == 0 else 175
        marks.append(
            f'<path d="M0 -{start}V-179" transform="rotate({6 * j})" stroke="#719295"/>'
        )
    for k, fill in (
        ("rO", "#a28c68"),
        ("rO", "url(#hatch)"),
        ("rL", "#127c93"),
        ("rL", "url(#drops)"),
        ("q", "#6ebda4"),
        ("front", "#102d36"),
    ):
        marks.append(
            f'<circle r="{radii[k]}" fill="{fill}" stroke="#a5e8e2" stroke-width=".8"/>'
        )
    marks.append(
        f'<circle r="{radii["front"]}" fill="none" stroke="#ff885f" stroke-width="4"/>'
    )
    marks.append(
        '<path d="M0 0H184" stroke="white" opacity=".72" stroke-dasharray="3 5"/>'
        '<text x="188" y="5" fill="white" font-size="13">θ = 0</text>'
        '<circle id="cursor" fill="none" stroke="#fff" stroke-width="2" stroke-dasharray="6 3"/>'
        '<circle id="pin" r="6" fill="#143746" stroke="white" stroke-width="3"/>'
    )
    for k, tap, angle, x, y in (
        ("q", "T0", -137, -205, -89),
        ("rm", "Tm", -46, 201, -117),
        ("rL", "TL", 142, -200, 108),
        ("rO", "TO", 44, 203, 130),
    ):
        rad = math.radians(angle)
        px, py = radii[k] * math.cos(rad), radii[k] * math.sin(rad)
        label = NAMES[tap].split()[0]
        marks.append(
            f'<g data-tap="{tap}"><path d="M{px} {py}L{x * 0.74} {y}H{x}" stroke="white" fill="none"/>'
            f'<circle cx="{px}" cy="{py}" r="4.5" fill="#163941" stroke="white" stroke-width="2"/>'
            f'<rect x="{x - 22}" y="{y - 15}" width="44" height="30" rx="7" fill="#ecf8f5"/>'
            f'<text x="{x}" y="{y + 6}" text-anchor="middle" fill="#102d36" font-size="18">{label}</text></g>'
        )
    return "".join(marks)


def _sample(row):
    out = {k: _reading(v) for k, v in row.items()}
    if "gradient" in row:
        # With z-invariant radial velocity, omega_theta = -partial_r u_z.
        v = row["gradient"]
        out["curl"] = _reading({"lo": -v["hi"], "hi": -v["lo"], "rk": -v["rk"]})
    return out


def sensor_design(budget):
    """Instantaneous minimax comparison, on the nominal geometry only.

    For z=r²/q² the determinant at optimum exceeds that at r by
    H B (x²/r² - 1 - log(x²/r²))/2. Work in Decimal: for thin layers
    even the two radii can have the same floating point representation.
    """
    with localcontext() as ctx:
        ctx.prec = 80 + 6 * max(0, Decimal(budget["q"]["rk"]).adjusted())
        H = Decimal(budget["H"]["rk"])
        inner = Decimal(budget["q"]["rk"]) ** 2
        width = 2 * Decimal(annulus.L.numerator) / annulus.L.denominator
        outer = inner + width
        a = (outer / inner).ln() / 2
        b = 2 * width / (inner * outer)
        best = (4 * a / b - inner) / width
        noise = Decimal(annulus.NOISE.numerator) / annulus.NOISE.denominator

        def row(f):
            square = inner + f * width
            first = (square / inner).ln() / 2
            second = 2 * f * width / (inner * square)
            # H has been divided out of both weights.
            cap = 2 * noise * H * a * b / (second * a - first * b)
            return [f * 100, square.sqrt(), cap]

        return [row(best)] + [row(Decimal(i) / 100) for i in range(1, 100)]


def render(data):
    replay = annulus.run(data["steps"], data["mach"], data["time"])
    if annulus.encode(replay) != annulus.encode(data):
        raise ValueError("再計算と入力データが一致しません")
    b = replay["budget"]
    est = replay["estimate"]
    series = {
        "gas": list(map(_sample, replay["samples"])),
        "inlet": _sample(replay["upstream"]),
        **{k: list(map(_sample, rows)) for k, rows in replay["receiver"].items()},
    }
    warning = (
        ""
        if all(est[k]["lo"] > 0 for k in annulus.COEFFICIENTS)
        else '<p class="warn">測定誤差の範囲で正の下限を確認できない係数があります。</p>'
    )
    values = {
        "META": f"相対マッハ <b>{replay['mach']}</b>　時刻 <b>{replay['time']}</b>　<b>{replay['steps']}</b> 分割",
        "SECTION": _section(b),
        "DESIGN": json.dumps(
            sensor_design(b), default=float, separators=(",", ":"), allow_nan=False
        ),
        "SERIES": json.dumps(series, separators=(",", ":")),
        "NOMINAL": _table(b, annulus.CHANNELS, True),
        "RECOVERED": _table(est, annulus.CHANNELS, True),
        "PROBES": _table(replay["probes"], annulus.TAPS),
        "COEFFICIENTS": _table(est, (*annulus.COEFFICIENTS, "det")) + warning,
        "POWER": _table(
            b,
            (
                "kinetic",
                "internal",
                "rev",
                "compression",
                "liquidWork",
                "solidWork",
                "axialWork",
                "incoming",
                "outerPower",
                "sleevePower",
            ),
        ),
        "RESIDUALS": _table(
            b,
            (
                "splitResidual",
                "totalResidual",
                "gasResidual",
                "internalResidual",
                "receiverResidual",
            ),
        ),
    }
    html = HTML
    for key, value in values.items():
        html = html.replace("__" + key + "__", value)
    return html


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=Path("build/annulus"))
    parser.add_argument("--record", type=Path)
    args = parser.parse_args()
    source = args.record or args.out / "annulus.json"
    data = (
        json.loads(source.read_text(encoding="ascii"))
        if source.exists() or args.record
        else annulus.run()
    )
    html = render(data)
    args.out.mkdir(parents=True, exist_ok=True)
    (args.out / "index.html").write_text(html, encoding="utf-8")


HTML = r"""<!doctype html>
<html lang="ja"><head>
<meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>KASUMI | 円筒衝撃波と変形する固体</title>
<style>
:root{--ink:#102f37;--green:#006b61;--line:#d5e1dd;--muted:#4c696f;--mist:#edf5f2}
*{box-sizing:border-box}body{margin:0;background:#f1f5f3;color:var(--ink);
font:15px/1.6 system-ui,"Hiragino Sans",sans-serif;font-variant-numeric:tabular-nums}
main{max-width:1210px;margin:auto;padding:30px 24px 42px}
header,.row,.tabs,.legend{display:flex;justify-content:space-between;align-items:center;gap:10px;flex-wrap:wrap}
header{margin-bottom:22px}header small{display:block;color:var(--green);font-weight:750;letter-spacing:.14em}
h1,h2,p{margin:0}h1{font-size:clamp(22px,3.2vw,32px);letter-spacing:.02em}h2{font-size:18px}
header p{font-size:14px}header b{font-size:18px}
.grid{display:grid;grid-template-columns:1fr 1fr;gap:16px;margin-bottom:16px}
section{background:white;border:1px solid var(--line);border-radius:16px;min-width:0;padding:22px}
.dark{background:#102d36;color:#effbf8;border-color:#102d36;display:flex;flex-direction:column}
.dark small{color:#bbd9d3}.legend{font-size:12px;justify-content:center;gap:18px}
.legend span:before{content:"";display:inline-block;width:11px;height:11px;margin-right:5px;
border-radius:3px;background:var(--c);vertical-align:-1px}
svg{display:block;width:100%}#section{max-height:375px;flex:1 1 auto;margin:9px 0}
button,select,input,summary,[data-tap],#chart{cursor:pointer;font:inherit;color:inherit}
button,select{font-size:14px;min-height:36px;border:1px solid #b8cec8;padding:5px 12px;border-radius:8px;background:white}
button:hover,select:hover{border-color:var(--green)}button[aria-pressed=true]{background:var(--green);color:white;border-color:var(--green)}
:focus-visible{outline:3px solid #ee875e;outline-offset:3px}
.tabs{gap:5px;justify-content:flex-start}.tabs button{min-width:62px}
.taps{display:grid;grid-template-columns:repeat(4,1fr);gap:6px;margin-top:16px}
.taps button{font-size:13px;padding:5px 2px;background:#1a424b;border-color:#4a7479}
.taps button:hover,.taps button.active{background:#e0f4ed;color:var(--ink)}
.controls{margin-top:14px}label{font-size:13px;color:var(--muted)}
#chart{height:177px;margin:3px 0 0;touch-action:pan-y}
.axis{font-size:12px;color:var(--muted);margin-top:10px}
.range{display:flex;gap:10px;align-items:center;font-size:12px;white-space:nowrap;color:var(--muted)}
input{accent-color:var(--green);width:100%;min-width:0;min-height:28px;margin:0}
.readings{margin-top:12px;display:grid;grid-template-columns:repeat(3,1fr);
background:var(--mist);border-radius:10px;padding:13px;gap:8px;font-size:12px;color:var(--muted)}
.readings b{display:block;font-size:clamp(14px,1.3vw,17px);line-height:1.5;color:var(--ink);overflow-wrap:anywhere}
.readings div:nth-child(2) b{color:var(--green)}
.note,footer{font-size:13px;color:var(--muted);margin-top:12px}.warn{color:#a83e1c;font-size:13px;font-weight:bold}
table{border-collapse:collapse;width:100%;margin-top:12px;font-size:14px}
td,th{padding:7px 0 7px 6px;text-align:right;border-bottom:1px solid #e4ebe8;font-weight:500}
th:first-child{padding-left:0;text-align:left}thead th{font-size:12px;color:var(--muted)}
td:last-child{color:var(--green)}.bar{background:#008677;height:4px;margin-top:4px;border-radius:3px;display:block}
tr:first-child .bar{background:#dc673d}summary{font-size:14px;color:var(--green);font-weight:650;margin-top:14px}
[hidden]{display:none!important}
@media(max-width:950px){.grid{grid-template-columns:1fr}main{max-width:760px}.readings b{font-size:17px}}
@media(max-width:520px){main{padding:17px 9px 30px}section{padding:14px 12px}.grid{gap:10px;margin-bottom:10px}
header{padding:0 4px;margin-bottom:14px}header p{font-size:12px}header b{font-size:15px}
h2{font-size:16px}.dark small{font-size:11px}.tabs button{min-width:0;padding:5px 10px}
.taps button{font-size:11px}.legend{gap:10px}.note,footer{font-size:12px}
.readings{grid-template-columns:1fr;padding:10px 12px;gap:3px}.readings div{display:flex;align-items:center;justify-content:space-between}
.readings b{font-size:15px}table{font-size:12px}td,th{padding-left:3px;overflow-wrap:anywhere}thead th{font-size:11px}
#chart{height:145px}select{font-size:13px;padding:5px 7px}}
</style></head><body><main>
<header><div><small>KASUMI　 /　 ANNULAR FLOW</small><h1>円筒衝撃波と変形する固体</h1></div>
<p>__META__</p></header>
<div class="grid">
<section class="dark">
<div class="row"><h2>断面と応力の測定点</h2><small>半径は同一縮尺</small></div>
<svg id="section" viewBox="-236 -185 472 370" role="img" aria-label="中心側から衝撃波、下流気体、液体、弾性固体。白い破線の円が選択半径">
<defs>
<pattern id="hatch" width="9" height="9" patternUnits="userSpaceOnUse" patternTransform="rotate(38)">
<rect width="2" height="9" fill="#efcf95" opacity=".52"/></pattern>
<pattern id="drops" width="11" height="11" patternUnits="userSpaceOnUse"><circle cx="5" cy="5" r="1" fill="#8ad3ed" opacity=".5"/></pattern>
</defs>__SECTION__</svg>
<div class="legend"><span style="--c:#ff885f">衝撃波</span><span style="--c:#6ebda4">下流気体</span>
<span style="--c:#2babc3">液体</span><span style="--c:#d3b684">弾性固体</span></div>
<div class="taps">
<button data-tap="T0">T₀ 気液面</button><button data-tap="Tm">Tₘ 液体中央</button>
<button data-tap="TL">Tʟ 液固面</button><button data-tap="TO">Tᴏ 外筒</button></div>
</section>
<section>
<div class="row"><h2>半径方向の分布</h2><div class="tabs" role="group" aria-label="相の選択">
<button id="gas" aria-pressed="true">気体</button><button id="liquid" aria-pressed="false">液体</button>
<button id="solid" aria-pressed="false">固体</button></div></div>
<div class="row controls"><label for="field">表示する量</label><select id="field"></select></div>
<div class="row axis"><span id="span"></span><span>横軸　半径 r</span></div>
<svg id="chart" viewBox="0 0 540 170" preserveAspectRatio="none" role="img" aria-label="観測点の分布。図を押すと一番近い点を選択">
<path d="M8 10H532M8 85H532M8 160H532" stroke="#c7d8d4" stroke-dasharray="4 4"/>
<polygon id="shade" fill="#d7eee7" opacity=".68"/>
<polyline id="trace" stroke="#007669" stroke-width="2.5" vector-effect="non-scaling-stroke" fill="none"/>
<g id="points" fill="#007669"></g><path id="marker" stroke="#9c4422" stroke-dasharray="4 3"/>
<circle id="dot" r="6" fill="#d85428" stroke="white" stroke-width="2"/></svg>
<div class="range"><span id="start"></span><input id="pick" type="range" min="0" max="32" value="16" aria-label="観測点">
<span id="end"></span></div>
<div class="readings" aria-live="polite"><div>半径 r<b id="radius"></b></div><div>表示値<b id="value"></b></div>
<div>絶対誤差上限<b id="error"></b></div></div>
<p class="note" id="context"></p>
<p class="note">断面の白い破線が選択した半径です。曲線は観測点を結ぶ補助線で、誤差上限は選択点に適用します。</p>
</section></div>
<div class="grid">
<section><div class="row"><h2>5種類の加熱</h2><select id="mode" aria-label="加熱の評価方法">
<option value="inverse">測定値から復元</option><option value="direct">係数を指定</option></select></div>
<div id="inverse">__RECOVERED__</div><div id="direct" hidden>__NOMINAL__</div>
<p class="note">単位角・単位軸長あたりの瞬時の熱発生率です。棒の長さは最大項に対する比を表します。衝撃熱には既知の入射状態を使います。</p>
</section>
<section><h2>機械計測からの係数復元</h2>__COEFFICIENTS__
<p class="note">4点の法線応力、軸力、滑り速度を合成し、各計測値に ±10⁻⁶ の誤差を許しました。密度・形状・せん断弾性率は既知とします。</p>
<details id="taps"><summary>6つの計測値を見る</summary>__PROBES__
<p class="note">計測誤差を加える前の値です。応力は引張を正とします。</p></details>
</section></div>
<section style="margin-bottom:16px">
<div class="row"><h2>抵抗熱と粘性熱を分ける測定位置</h2>
<div class="tabs"><button id="baseline">等面積</button><button id="best">最適位置</button></div></div>
<p class="note">中間の応力計 Tₘ を動かすと、2つの応力差から復元する各発熱率の最悪誤差が変わります。液層の両端に近いほど、2つの係数を分けにくくなります。</p>
<div class="range">気液面<input type="range" id="sensor" min="1" max="99" value="50" aria-label="液層の面積に占める内側の割合">液固面</div>
<div class="readings" aria-live="polite">
<div>内側の面積比<b id="fraction"></b></div><div>半径<b id="location"></b></div><div>各項の最悪誤差<b id="floor"></b></div>
</div><p id="benefit" class="note"></p>
<p class="note">この比較は表示時刻の計算形状を固定し、3点の応力誤差を各 ±10⁻⁶ とした理論式の概算です。係数は正で上限は未知とします。上の復元表と断面図は等面積のままです。</p>
</section><div class="grid">
<section><h2>エネルギー収支の残差</h2>__RESIDUALS__
<p class="note">係数を指定した順計算で各残差の区間がゼロを含むことを確認しました。物理的な加熱と数値残差は別に集計します。</p>
<details id="power"><summary>流入・仕事・エネルギー変化率を見る</summary>__POWER__</details></section>
<section><h2>この計算で確かめた範囲</h2>
<p class="note">比熱比 2 の気体と非圧縮の液体・変形固体が同心円状に接する相似解です。中心の空白部は衝撃波の上流で、波面での値だけを計算しています。</p>
<p class="note">5熱分離の収支は、法線運動と受け側の力学エネルギーの変化率、可逆圧縮、下流の圧縮仕事、5つの加熱の和から、気体の流入と外筒の仕事を引いたものです。全エネルギーでは衝撃熱を内部エネルギーに含めます。気体の軸運動は別に移流します。</p>
<p class="note">すべて無次元量です。外向き区間演算の端点から表示値までの最大距離を切り上げています。Python の実行コードの Lean 認証、実測による妥当性確認、任意形状の流れの誤差保証は対象外です。</p>
</section></div>
</main><script>
const rows=__SERIES__;
const el=id=>document.getElementById(id), txt=(id,value)=>{el(id).textContent=value};
const labels={pressure:"圧力 p",rho:"密度 ρ",u:"半径速度 uᵣ",axial:"軸速度 u_z",curl:"周方向の渦度 ωθ",
 rr:"法線応力 σᵣᵣ",hoop:"周方向応力 σθθ",rz:"せん断応力 σᵣz",drag:"抵抗による発熱密度",visc:"粘性発熱密度",stored:"半径変形の弾性エネルギー密度"};
const fields={gas:["pressure","rho","u","axial","curl"],liquid:["rr","hoop","u","drag","visc"],
 solid:["rr","hoop","rz","u","axial","visc","stored"]};
const ends={gas:["衝撃波直後","気液面"],liquid:["気液面","液固面"],solid:["液固面","外筒"]};
const taps={T0:["liquid",0],Tm:["liquid",4],TL:["liquid",8],TO:["solid",8]};
const field=el("field"),pick=el("pick");
let material="gas",points=[];
function draw(){
 const key=field.value, i=pick.valueAsNumber, table=rows[material], current=table[i];
 const radius=table.map(v=>Number(v.r[0])),values=table.map(v=>Number(v[key][0]));
 const low=Math.min(...values),high=Math.max(...values),width=radius.at(-1)-radius[0];
 points=values.map((v,j)=>[8+524*(width?(radius[j]-radius[0])/width:j/(table.length-1)),high>low?160-150*(v-low)/(high-low):85]);
 const line=points.map(p=>p.join(",")).join(" ");
 el("trace").setAttribute("points",line);
 el("shade").setAttribute("points","8,160 "+line+" 532,160");
 const dots=points.map(([x,y])=>{
   const dot=document.createElementNS("http://www.w3.org/2000/svg","circle");
   dot.setAttribute("cx",x);dot.setAttribute("cy",y);dot.setAttribute("r",2.7);return dot;
 });
 el("points").replaceChildren(...dots);
 const [x,y]=points[i];
 el("marker").setAttribute("d","M"+x+" 0V170");
 el("dot").setAttribute("cx",x);el("dot").setAttribute("cy",y);
 const r=164*radius[i]/Number(rows.solid.at(-1).r[0]);
 el("cursor").setAttribute("r",r);el("pin").setAttribute("cx",r);
 txt("span",low===high?"一定　"+low:"範囲　"+low.toPrecision(5)+" 〜 "+high.toPrecision(5));
 txt("start",ends[material][0]);txt("end",ends[material][1]);
 txt("radius",current.r[0]);txt("value",current[key][0]);txt("error",current[key][1]);
 pick.setAttribute("aria-valuetext","半径 "+current.r[0]+"、"+labels[key]+" "+current[key][0]);
 const side=material==="gas"?"衝撃波直前 "+rows.inlet[key][0]+"　直後 "+table[0][key][0]+"。θ = 0 の断面です。":
 "面積座標 y = "+current.y[0]+"。応力は引張が正で、発熱密度は単位体積あたりです。";
 txt("context","観測点 "+(i+1)+" / "+table.length+"　"+side);
 document.querySelectorAll("button[data-tap]").forEach(button=>{
   const [kind,j]=taps[button.dataset.tap];
   button.classList.toggle("active",material===kind&&i===j&&key==="rr");
 });
}
function choose(name,index){
 material=name;
 Object.keys(fields).forEach(k=>el(k).setAttribute("aria-pressed",String(k===name)));
 field.replaceChildren(...fields[name].map(k=>new Option(labels[k],k)));
 pick.max=rows[name].length-1;pick.value=index??(rows[name].length-1)/2;draw();
}
Object.keys(fields).forEach(k=>el(k).addEventListener("click",()=>choose(k)));
document.querySelectorAll("[data-tap]").forEach(target=>target.addEventListener("click",()=>choose(...taps[target.dataset.tap])));
pick.addEventListener("input",draw);field.addEventListener("change",draw);
el("chart").addEventListener("click",event=>{
 const box=el("chart").getBoundingClientRect(), x=(event.clientX-box.left)*540/box.width;
 pick.value=points.reduce((best,p,i)=>Math.abs(p[0]-x)<Math.abs(points[best][0]-x)?i:best,0);draw();
});
const design=__DESIGN__;
function locate(i){
 const [f,r,e]=design[i],best=i===0;
 const percent=(f<0.01?f.toPrecision(5):f.toFixed(3))+"%";
 const slider=el("sensor");
 slider.step=best?"any":"1";
 slider.min=best?"0":"1";
 slider.max=best?"100":"99";
 slider.value=f;
 slider.setAttribute("aria-valuetext",percent);
 el("best").setAttribute("aria-pressed",String(best));
 el("baseline").setAttribute("aria-pressed",String(i===50));
 txt("fraction",percent);
 txt("location",r.toPrecision(7));
 txt("floor",e.toExponential(5));
 txt("benefit","等面積と比べた最悪誤差　"+(e/design[50][2]).toFixed(4)+" 倍　／　最適位置での低減率　"+Math.max(0,(1-design[0][2]/design[50][2])*100).toFixed(2)+"%");
}
el("sensor").addEventListener("input",e=>locate(Math.max(1,Math.min(99,Math.round(+e.target.value)))));
el("baseline").addEventListener("click",()=>locate(50));
el("best").addEventListener("click",()=>locate(0));
locate(50);
function mode(){
 for(const k of ["direct","inverse"])el(k).hidden=k!==el("mode").value;
}
el("mode").addEventListener("change",mode);mode();choose("gas");
</script></body></html>"""


if __name__ == "__main__":
    main()
