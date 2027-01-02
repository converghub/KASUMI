"""Self-contained Japanese report of an interval replay of solvers.driven."""

import json
import sys
from decimal import ROUND_CEILING, ROUND_FLOOR, Context, Decimal
from fractions import Fraction as Q

from .driven import CHANNELS, ONE, encode, run


def _decimal(ticks, rounding, precision):
    rounded = Context(prec=precision, rounding=rounding)
    return str(rounded.divide(Decimal(ticks), Decimal(ONE)))


def _reading(v):
    # Include the final decimal formatting in the absolute error ceiling.
    s = format(v["rk"], ".11g")
    shown = Q(s) * ONE
    gap = max(shown - v["lo"], v["hi"] - shown) / ONE
    ctx = Context(prec=4, rounding=ROUND_CEILING)
    err = ctx.divide(Decimal(gap.numerator), Decimal(gap.denominator))
    return [s, str(err)]


def _ledger(budget, rows):
    strongest = max(budget[k]["rk"] for k in CHANNELS)
    cells = []
    for key, label in rows:
        reading, error = _reading(budget[key])
        bar = ""
        if key in CHANNELS and strongest > 0:
            share = 100 * budget[key]["rk"] / strongest
            bar = f'<div class="bar" style="width:{share:.4g}%"></div>'
        cells.append(
            f"<tr><th>{label}{bar}</th><td>{reading}</td><td>{error}</td></tr>"
        )
    return (
        "<table><thead><tr><th>項目</th><td>計算値</td><td>絶対誤差上限</td></tr></thead>"
        "<tbody>" + "".join(cells) + "</tbody></table>"
    )


def render(data):
    # Reproduce before presenting the bounds. No input strings enter the page.
    replay = run(data["steps"], data["mach"], data["time"])
    if encode(data) != encode(replay):
        raise ValueError("再計算と入力データが一致しません")
    b = replay["budget"]
    cuts = {
        "samples": [
            {k: _reading(v) for k, v in sample.items()} for sample in replay["samples"]
        ],
        "inlet": {k: _reading(v) for k, v in replay["upstream"].items()},
    }
    wet = _decimal(b["wetAfter"]["hi"], ROUND_CEILING, 8)
    end = _decimal(b["regularBefore"]["lo"], ROUND_FLOOR, 8)
    if b["wetAfter"]["lo"] >= b["regularBefore"]["hi"]:
        window_text = "正圧と正の体積比が両立する時刻はありません"
    elif Decimal(wet) >= Decimal(end):
        window_text = "この精度で正圧と正の体積比を同時に確認できる区間はありません"
    else:
        window_text = f"確認した時刻範囲　{wet} &lt; t &lt; {end}"
    status = (
        "液圧と棒の体積比は正"
        if replay["validContact"]
        else "固液連成の適用外または未確定。気体のみ有効"
    )
    balances = (
        ("shock", "衝撃波の不可逆熱"),
        ("damperA", "散逸 A"),
        ("damperB", "散逸 B"),
        ("damperC", "散逸 C"),
        ("damperD", "散逸 D"),
        ("rev", "衝撃波の可逆圧縮"),
        ("compression", "下流の圧縮仕事"),
        ("kinetic", "気体の法線運動"),
        ("mechanical", "液体と棒の力学量"),
        ("incoming", "流入"),
        ("splitResidual", "差引残差"),
    )
    materials = (
        ("b", "界面係数 b"),
        ("position", "界面位置 q"),
        ("speed", "界面速度"),
        ("wallP", "気液面の圧力"),
        ("pistonP", "液固面の圧力"),
        ("barShift", "棒の重心変位"),
        ("barJ", "棒の体積比 J"),
        ("centerStress", "棒の中央応力"),
        ("supportTraction", "固定端の反力"),
        ("contactResidual", "液固面の残差"),
        ("forceResidual", "運動方程式の残差"),
    )
    window = replay["contactInterval"]
    contact = ""
    motion = ""
    if window:
        contact = (
            f'<p class="note">正圧・正の体積比を確認した t = {window["start"]} から '
            f'{replay["time"]} までの増分。上から9項の和と流入を比較します。</p>'
            + _ledger(window["budget"], balances)
        )
        # Geometry and work use the same similarity solution. The diagram
        # only interpolates for inspection. Its final readings have bounds below.
        cuts["motion"] = {
            "start": window["start"],
            "end": replay["time"],
            "front": replay["samples"][0]["x"]["rk"],
            "wall": b["position"]["rk"],
            "heat": [window["budget"][name]["rk"] for name in CHANNELS],
        }
        motion = MOTION
    strip = ""
    if replay["validContact"]:
        front = replay["samples"][0]["x"]["rk"]
        q = b["position"]["rk"]
        strip = (
            '<div class="strip" aria-label="衝撃波から固定端までの長さの比">'
            f'<span style="flex:{q - front}"></span><span style="flex:0.125"></span>'
            f'<span style="flex:{1 - q}"></span></div>'
            '<div class="legend"><b>衝撃波</b>　下流気体　<b>液層</b>　弾性棒　<b>固定端</b></div>'
        )
    replacements = {
        "STRIP": strip,
        "CONTACT": contact,
        "MOTION": motion,
        "MACH": str(replay["mach"]),
        "TIME": str(replay["time"]),
        "STEPS": str(replay["steps"]),
        "STATUS": status,
        "FLAG": "ok" if replay["validContact"] else "warn",
        "RANGE": window_text,
        "BUDGET": _ledger(b, balances),
        "BAR": _ledger(b, materials),
        "PLOT": json.dumps(cuts, separators=(",", ":")),
    }
    html = HTML
    for key, value in replacements.items():
        html = html.replace("__" + key + "__", value)
    return html


MOTION = """<section class="motion">
<div class="row"><h2>接触中の動きと発熱</h2>
<label for="clock">時刻 <output id="moment"></output></label></div>
<input id="clock" aria-label="接触中の時刻" type="range" min="0" max="100" value="100">
<div class="motion-grid"><div>
<div class="track" aria-label="同一座標で見る衝撃波、液層、弾性棒">
<div id="gas"></div><div id="water"></div><div id="bar"></div></div>
<div class="key"><span>衝撃波</span><span>下流気体</span><span>液層</span><span>弾性棒</span></div>
<div class="metrics"><div>衝撃波位置<b id="xf"></b></div><div>気液面位置<b id="xq"></b></div>
<div>体積比 J<b id="jac"></b></div></div>
</div><div id="heats"></div></div>
<p class="note">つまみを動かすと、接触区間の始点から選択時刻までの熱量が変わります。位置は時刻の2乗、積算熱は時刻の6乗の差に比例します。下の分布と誤差表は区間終端での評価です。</p>
</section>"""


HTML = r"""<!doctype html>
<html lang="ja"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>KASUMI | 加速衝撃波と弾性棒</title>
<style>
:root{--ink:#143949;--sea:#007970;--line:#d3dfdf;--faint:#546c76;--hot:#ac4a27}
*{box-sizing:border-box}body{background:#f2f5f4;color:var(--ink);font:15px/1.6 -apple-system,BlinkMacSystemFont,"Hiragino Sans",sans-serif;margin:0;font-variant-numeric:tabular-nums}
main{max-width:1150px;margin:auto;padding:26px 18px 52px}h1,h2,p{margin:0}
header,.row{display:flex;justify-content:space-between;align-items:center;gap:10px;flex-wrap:wrap}
header{margin:0 0 18px}h1{font-size:clamp(22px,3vw,30px)}h2{font-size:18px}
.brand{font-size:11px;font-weight:700;letter-spacing:.17em;color:var(--sea)}
section{background:white;border:1px solid var(--line);border-radius:14px;padding:19px;min-width:0}
.note{color:var(--faint);font-size:13px;margin-top:10px}
.ok,.warn{font-weight:650;font-size:14px;color:var(--sea)}.warn{color:var(--hot)}
.cols{display:grid;grid-template-columns:1fr 1fr;gap:14px;margin-top:14px}
#chart{display:block;width:100%;height:165px}
label,select,input{font:inherit;color:inherit;accent-color:var(--sea)}
select{border:1px solid var(--line);border-radius:5px;background:#f3f8f7;padding:6px}
input{margin:8px 0;width:100%;cursor:pointer}
select:focus-visible,input:focus-visible{outline:3px solid #cc682e;outline-offset:2px}
.chart{display:grid;grid-template-columns:minmax(0,1.7fr) minmax(260px,1fr);gap:24px;margin-top:10px}
.scale{display:flex;gap:12px;align-items:center}.scale b:first-child{color:var(--hot)}
.scale b{white-space:nowrap;font-size:12px}
.detail{background:#eff6f4;border-radius:10px;padding:13px 16px;align-self:center}
.detail div{font-size:13px;display:flex;justify-content:space-between;flex-wrap:wrap;gap:5px}
.detail b{font-size:16px;font-weight:620}.detail hr{border:0;border-top:1px solid #c2d5d0}
table{border-collapse:collapse;width:100%;font-size:clamp(11px,1.2vw,14px);margin-top:12px}
td,th{border-bottom:1px solid #e4eaea;text-align:right;padding:6px 0 6px 3px}
th{text-align:left;font-weight:540;padding-left:0}
thead{color:var(--faint)}td:last-child{color:var(--sea)}tbody tr:last-child{background:#edf5f3}
.bar{height:3px;border-radius:3px;background:#188779;margin-top:3px}
tbody tr:first-child .bar{background:#c15932}
.strip{display:flex;border-left:3px solid var(--hot);border-right:4px solid var(--ink);height:16px;margin-top:12px}
.strip span{background:#d8e2df}.strip span:nth-child(2){background:#1893a2}
.strip span:last-child{background:repeating-linear-gradient(100deg,#456074 0 8px,#698396 8px 11px)}
.legend{font-size:12px;color:var(--faint)}.legend b:first-child{color:var(--hot)}
.legend b:nth-child(2){color:#00758a}.legend b:last-child{float:right}
summary{color:var(--sea);font-weight:600;cursor:pointer;margin-top:16px;font-size:14px}
.motion{margin-bottom:14px}.motion-grid{display:grid;grid-template-columns:1.4fr 1fr;gap:24px}
#moment{display:inline-block;min-width:5em;font-weight:700;color:var(--sea)}
.track{display:flex;height:43px;margin-top:8px;border-right:5px solid var(--ink);background:#f8f8f6}
#gas{background:#d9e6e2;box-shadow:inset 3px 0 var(--hot)}#water{background:#1893a2}
#bar{background:linear-gradient(98deg,#456074 0 75%,#6d8c9e 75%)}
.key,.metrics{display:flex;justify-content:space-between;font-size:12px;margin-top:7px;color:var(--faint)}
.key span:before{content:"";display:inline-block;width:8px;height:8px;background:#456074;margin-right:4px}
.key span:first-child:before{background:var(--hot)}.key span:nth-child(2):before{background:#d9e6e2}
.key span:nth-child(3):before{background:#1893a2}.metrics b{display:block;color:var(--ink);font-size:14px}
#heats>div{display:grid;grid-template-columns:4em 1fr 7em;align-items:center;gap:6px;font-size:13px;line-height:1.85}
#heats b{text-align:right}#heats i{height:8px;background:var(--sea);border-radius:2px}
#heats div:first-child i{background:var(--hot)}
footer{margin-top:20px;font-size:13px;color:var(--faint)}
@media(max-width:850px){.cols,.chart,.motion-grid{grid-template-columns:1fr}.chart{gap:12px}table{font-size:14px}}
@media(max-width:510px){main{padding:18px 8px}section{padding:13px 10px}table{font-size:11px}.row{gap:5px}}
</style></head><body><main>
<header><div><div class="brand">KASUMI &nbsp; / &nbsp; SIMILARITY FLOW</div><h1>加速する衝撃波と弾性棒</h1></div>
<div><b>相対マッハ __MACH__　t = __TIME__</b><br><span class="note">比熱比 2　下流 __STEPS__ 分割　無次元量</span></div></header>
__MOTION__
<section>
<div class="row"><h2>衝撃波から気液面まで</h2>
<label>表示する量 <select id="field"><option value="pressure">圧力</option><option value="rho">密度</option>
<option value="u">法線速度</option><option value="transverse">横速度</option><option value="curl">渦度の z 成分</option></select></label></div>
<div class="chart"><div>
<div class="row note"><span id="peak"></span><span>横軸　位置 x</span></div>
<svg id="chart" role="img" aria-label="選んだ量の下流の分布" viewBox="0 0 600 165" preserveAspectRatio="none">
<path d="M8 10h584M8 82h584M8 155h584" fill="none" stroke="#d3dfdf" stroke-dasharray="4 4"/>
<path d="M8 4v157" stroke="#c15932" stroke-width="3"/>
<polyline id="path" stroke="#007970" stroke-width="3" fill="none" vector-effect="non-scaling-stroke"/>
<path id="probe" stroke="#143949" stroke-dasharray="4 3"/>
<circle id="dot" r="5" fill="#143949" stroke="#fff" stroke-width="2"/></svg>
<div class="scale"><b>衝撃波直後</b><input id="pick" aria-label="下流の観測点" type="range" min="0" max="32" value="16"><b>気液面</b></div>
</div><div class="detail" aria-live="polite">
<div>衝撃波直前<b id="left"></b></div><div>衝撃波直後<b id="right"></b></div><hr>
<div>観測位置 x<b id="location"></b></div>
<div>選択した量<b id="value"></b></div><div>絶対誤差上限<b id="error"></b></div>
</div></div>
<p class="note">スライダーで下流の33点を比較できます。横速度は質量座標 ℓ に対し (zℓ + ℓ²/2)/8、表示断面は z = 1/2 です。線は観測点を結んだ補助線です。</p>
</section>
<div class="cols"><section><h2>5項の加熱と収支</h2>
__CONTACT__
<details><summary>低圧域も含む t → 0⁺ からの形式積分</summary>
__BUDGET__
</details>
<p class="note">衝撃熱は気体の内部エネルギーに含まれるので、この分解で一度だけ数えます。A〜D は棒の散逸を4つに分けた項です。この例では係数比を 1：2：3：4 と定めました。総仕事だけから各項の比率は決まりません。横運動は別に移流します。</p>
</section><section><h2>液層と固定端を持つ棒</h2>
<div class="__FLAG__">__STATUS__</div><div class="note">__RANGE__</div>
__STRIP__
__BAR__
<p class="note">液層の長さは 1/8、棒の初期長さは 1 です。応力は引張が正で、反力は固定端が棒に及ぼす力です。液圧と体積比がともに正の範囲で解釈します。</p>
</section></div>
<footer>誤差は表示値と外向き区間端点の最大距離を切り上げています。Python の区間演算による評価で、Lean による実行コードの認証や一般の流れの誤差保証は含みません。t → 0⁺ からの累積量には低圧域が含まれます。固液の物理解釈は両条件を満たす区間の増分に限ります。</footer>
</main><script>
const data=__PLOT__, samples=data.samples, el=id=>document.getElementById(id);
if(data.motion){
  const m=data.motion, maximum=Math.max(...m.heat);
  const rows=["衝撃熱","散逸 A","散逸 B","散逸 C","散逸 D"].map(name=>{
    const row=document.createElement("div");
    row.append(name,document.createElement("i"),document.createElement("b"));
    el("heats").append(row); return row;
  });
  function sweep(){
    const u=el("clock").valueAsNumber/100, t=(1-u)*m.start+u*m.end, scale=(t/m.end)**2;
    const x=m.front*scale, q=m.wall*scale;
    el("moment").textContent=t.toPrecision(6);
    el("gas").style.marginLeft=(100*x/1.125)+"%";
    el("gas").style.width=(100*(q-x)/1.125)+"%";
    el("water").style.width=(100*.125/1.125)+"%";
    el("bar").style.width=(100*(1-q)/1.125)+"%";
    el("bar").style.backgroundSize="6.25% 100%";
    el("xf").textContent=x.toPrecision(5); el("xq").textContent=q.toPrecision(5);
    el("jac").textContent=(1-q).toPrecision(5);
    const s=m.start/m.end, r=s+u*(1-s);
    const sum6=x=>1+x+x*x+x**3+x**4+x**5;
    const factor=u*sum6(s/r)*r**5/sum6(s);
    rows.forEach((row,j)=>{
      const amount=m.heat[j]*factor;
      row.children[0].style.width=(maximum>0?100*amount/maximum:0)+"%";
      row.children[1].textContent=amount.toPrecision(6);
    });
  }
  el("clock").addEventListener("input",sweep); sweep();
}
function update(){
  const key=el("field").value, i=Number(el("pick").value), y=samples.map(s=>Number(s[key][0]));
  const lo=Math.min(...y), hi=Math.max(...y), start=Number(samples[0].x[0]), span=Number(samples.at(-1).x[0])-start;
  const points=samples.map((s,j)=>[8+584*(Number(s.x[0])-start)/(span||1),155-145*(y[j]-lo)/(hi-lo||1)]);
  const [a,b]=points[i];
  el("path").setAttribute("points",points.map(p=>p.join(",")).join(" "));
  el("probe").setAttribute("d","M"+a+" 4v157");
  el("dot").setAttribute("cx",a); el("dot").setAttribute("cy",b);
  el("peak").textContent="下流の範囲　"+lo+" 〜 "+hi;
  el("left").textContent=data.inlet[key][0]; el("right").textContent=samples[0][key][0];
  el("location").textContent=samples[i].x[0];
  el("value").textContent=samples[i][key][0]; el("error").textContent=samples[i][key][1];
}
el("pick").addEventListener("input",update); el("field").addEventListener("change",update); update();
</script></body></html>"""


if __name__ == "__main__":
    print(render(json.load(sys.stdin)))
