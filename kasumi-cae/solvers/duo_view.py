"""Render a self-contained viewer from the independently replayed study."""

import json
import sys
from fractions import Fraction
from math import ceil, floor

LEDGER = (
    "drag",
    "fluid",
    "solid",
    "slip",
    "shock",
    "mechanicalChange",
    "rev",
    "input",
    "balance",
)


def scientific(value, scale, upper, digits=8):
    # Choose the exponent with integer comparisons. Only geometry and
    # central estimates in the browser are allowed to use nearest rounding.
    if not value:
        return "0"
    n, d = abs(value), scale
    power = 0
    while n < d:
        n *= 10
        power -= 1
    while n >= 10 * d:
        d *= 10
        power += 1
    v = Fraction(n * 10**digits, d)
    rounded = (ceil if upper else floor)(v if value > 0 else -v)
    a, b = divmod(abs(rounded), 10**digits)
    return f"{'−' if rounded < 0 else ''}{a}.{b:0{digits}d}e{power}"


def packet(case):
    scale = 1 << case["bits"]
    frames = []
    for f in case["frames"]:
        lo, hi = f["balance"]
        error = max(-lo, hi)
        bounds = [
            [scientific(f[k][0], scale, False), scientific(f[k][1], scale, True)]
            for k in LEDGER
        ]
        frames.append(
            {
                "a": sum(f["a"]) / (2 * scale),
                "b": sum(f["b"]) / (2 * scale),
                "center": sum(f["center"]) / (2 * scale),
                "edge": sum(f["edge"]) / (2 * scale),
                "radius": scientific(f["surfaceRadius"], scale, True, 4),
                "upper": scientific(error, scale, True, 4),
                "smaller": sum(error < f[k][0] for k in LEDGER[:5]),
                "shock": f["shock"][0] // error if error else None,
                "ledger": bounds,
                "values": [sum(f[k]) / (2 * scale) for k in LEDGER[:5]],
            }
        )
    return {"alpha": case["alpha"], "frames": frames}


def page(study):
    if [d["alpha"] for d in study] != [0, 1, 4, 5] or not all(
        d["order"] == 3
        and d["steps"] == (1024 if d["alpha"] == 4 else 512)
        and d["time"] == "1/4"
        and d["bits"] == 112
        and len(d["frames"]) == 17
        for d in study
    ):
        raise ValueError("unexpected release experiment")
    return TEMPLATE.replace(
        "{{DATA}}",
        json.dumps(
            [packet(d) for d in study], separators=(",", ":"), ensure_ascii=False
        ),
    )


TEMPLATE = r"""<!doctype html>
<html lang="ja"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>水面の動きと5つの加熱量 | KASUMI</title>
<style>
:root{--ink:#162d36;--muted:#50636b;--sea:#006e72;--rust:#a63e1a;--line:#ccd6d6;--paper:#f6f7f4;--blue:#335a8c}
*{box-sizing:border-box}
body{margin:0;background:var(--paper);color:var(--ink);font:15px/1.65 system-ui,"Hiragino Sans",sans-serif;font-variant-numeric:tabular-nums}
main,header{max-width:1140px;margin:auto;padding:0 28px}
header{display:flex;align-items:center;justify-content:space-between;border-bottom:1px solid var(--line);padding-top:18px;padding-bottom:15px;letter-spacing:.06em;font-size:12px}
header b{font-size:18px;letter-spacing:.17em}
header b i{display:inline-block;transform:skew(-24deg);width:13px;height:15px;background:var(--sea);margin-right:12px;border-left:5px solid #69b8af}
h1,h2,p{margin:0}h1{font-size:clamp(23px,3.3vw,38px);font-weight:720;line-height:1.4;letter-spacing:.015em}
h2{font-size:18px;margin-bottom:4px}
.intro{padding:27px 0 18px}.intro p{margin:8px 0 0;color:var(--muted)}
.controls,.figures,.results{display:grid;gap:18px;grid-template-columns:2fr 3fr}
.controls{padding:13px 0 20px;align-items:center;gap:26px}
.group,.timeline{display:flex;gap:9px;align-items:center;white-space:nowrap;font-size:14px;font-weight:600}
.group span{margin-right:8px}
button{font:inherit;min-width:46px;padding:5px 12px;cursor:pointer;background:white;color:var(--ink);border:1px solid #9fb4b6;border-radius:6px}
button[aria-pressed=true]{background:var(--sea);border-color:var(--sea);color:white}
input{min-width:30px;width:100%;accent-color:var(--sea);cursor:pointer}
output{font:600 15px ui-monospace,monospace}
article{padding:19px 20px 16px;background:white;border-radius:12px;border:1px solid #d8e0de;min-width:0}
.sub,aside,footer{color:var(--muted);font-size:13px}
svg{display:block;width:100%;font-size:13px;overflow:visible}
#tank{height:244px;margin:8px 0}
#chart{height:214px;margin-top:4px}
.tags,.points{display:flex;justify-content:space-between;gap:8px}
.tags{justify-content:center;color:var(--muted);gap:20px;font-size:13px}
.tags i{display:inline-block;width:10px;height:10px;border-radius:2px;margin-right:6px}
.points div{flex:1;font-size:13px;color:var(--muted)}
.points strong{display:block;font:600 clamp(16px,1.85vw,22px) ui-monospace,monospace;margin-top:3px}
.report{margin:15px 0 22px;border-left:4px solid var(--sea);padding:7px 15px}
#story{font-weight:650;margin-bottom:3px}
.results{grid-template-columns:1.6fr 1fr;margin:14px 0 20px}
table{width:100%;border-collapse:collapse;font-size:13px}
th,td{border-bottom:1px solid #e0e6e5;text-align:right;padding:7px 0;font-weight:500}
td{font:13px ui-monospace,monospace;letter-spacing:-.02em}
th:first-child{text-align:left}
thead th{font-weight:600;color:#53676b}
tr:nth-child(5){color:var(--rust)}
tr:last-child td,tr:last-child th{color:var(--blue);border:0;font-weight:650}
tr:nth-child(6){border-top:2px solid #bfcfcd}
.meter{height:3px;background:#e8eeed;margin-top:2px;width:92%}
.meter span{display:block;background:var(--sea);height:3px}
dl{margin:0}
dt{font-size:13px;color:var(--muted);margin-top:15px}
dd{font:580 23px/1.35 ui-monospace,monospace;margin:4px 0;color:var(--sea)}
#explain{font-size:14px;margin:20px 0 10px}
footer{padding:20px 0 34px;border-top:1px solid var(--line)}
footer p+p{margin-top:10px}
@media(max-width:760px){main,header{padding-left:15px;padding-right:15px}header{font-size:10px}header b{font-size:14px}
.controls,.figures,.results{grid-template-columns:100%;gap:12px}
.group{gap:6px}.group span{margin-right:2px}.group button{min-width:40px;padding:6px}
article{padding:15px 12px}.figures article+article{grid-row:1}#chart{height:auto;margin:18px 0}#tank{height:212px}
th,td{font-size:clamp(10px,2.82vw,13px)}svg{font-size:17px}#tank{font-size:14px}}
</style>
<header><b><i></i>KASUMI</b><span>連続体力学　/　水槽試験 02</span></header>
<main>
<div class="intro"><h1>水面の中央と端はどう動くか</h1>
<p>水中の固体に蓄えた弾性エネルギーを解放します。並進とせん断を許す同じ水槽で、追加慣性 α の影響を比較できます。</p></div>
<div class="controls">
<div class="group" role="group" aria-label="追加慣性"><span>追加慣性 α</span><button aria-pressed="true">0</button><button aria-pressed="false">1</button><button aria-pressed="false">4</button><button aria-pressed="false">5</button></div>
<label class="timeline">時刻 t <input id="time" type="range" min="0" max="16" step="1" value="16"><output id="clock" for="time"></output></label>
</div>
<div class="figures">
<article><h2>水槽の中央断面</h2><p class="sub">奥行き X₂ = 0　変形は等倍</p>
<svg id="tank" viewBox="0 0 350 265" role="img" aria-label="せん断を受ける水面と球の中央断面"></svg>
<div class="tags"><span><i style="background:#e3ecef"></i>気体</span><span><i style="background:#96d6d0"></i>液体</span><span><i style="background:#e79666"></i>固体</span></div>
</article>
<article><h2>初期水面からの高さの変化</h2>
<p class="sub">上向きが正　縦軸は条件ごとに拡大　横軸は X₀</p>
<svg id="chart" viewBox="0 0 532 215" role="img" aria-label="初期水面からの変化の分布"></svg>
<div class="points"><div>中央の高さ<strong id="center"></strong></div><div>両端の高さ<strong id="edge"></strong></div></div>
</article>
</div>
<div class="report" aria-live="polite"><p id="story"></p><p class="sub">中央の初期加速度の符号が変わる境界は α ≈ 4.01718。ちょうど境界でも、動き始めると中央は上昇します。</p></div>
<div class="results">
<article><h2>累積量の区間</h2>
<p class="sub">5つの加熱項の棒は最大値を基準とした線形表示です。</p>
<table><thead><tr><th>項目</th><th>下限</th><th>上限</th></tr></thead><tbody id="ledger"></tbody></table></article>
<article><h2>収支と誤差</h2><dl>
<dt>水面全域の高さの誤差半径</dt><dd id="radius"></dd>
<dt>収支差の絶対値上限</dt><dd id="upper"></dd>
<dt>下限が収支差の絶対値上限を超える加熱項</dt><dd id="count"></dd>
</dl><p id="explain"></p>
<aside>収支差は力学的エネルギー変化と5項の和に可逆圧縮を足し、供給仕事を引いた値です。区間の幅は計算上の不確かさを表します。</aside></article>
</div>
<footer><p>全量は無次元です。追加慣性 0 は物質質量だけを使用します。球の変形を含む三次元配置を、鉛直並進と二次せん断の2自由度で表しました。中央・端・球の初期中心点・端と中央の速度差が4つの散逸を決めます。衝撃波加熱は端の速度から局所的な圧縮則で計算します。</p>
<p>α = 4 では1,024区間、ほかは512区間の包含を検査し、三次の評価で端点を絞り込みました。区間表と上限は外向き丸め、図と高さは中点の近似表示です。時刻は17の観測点から選べます。Lean は実数上の式を検証し、個別の数値区間は別実装の有理数計算で検査します。一般の三次元流れに対する誤差は含みません。</p></footer>
</main>
<script>
const data={{DATA}}, el=id=>document.getElementById(id), buttons=[...document.querySelectorAll("button")];
const labels=["中央の散逸","端の散逸","固体点の散逸","速度差の散逸","衝撃波加熱","力学的変化","可逆圧縮","供給仕事","収支差"];
let scenario=0;
function curve(n,f){return Array.from({length:n+1},(_,i)=>f(i/n)).join(" ")}
const path=(d,fill,stroke="none",width=1)=>'<path d="M'+d+'" fill="'+fill+'" stroke="'+stroke+'" stroke-width="'+width+'"/>';
const label=(x,y,t)=>'<text x="'+x+'" y="'+y+'" text-anchor="middle" fill="#4b6368">'+t+'</text>';
function draw(f){
 const h=x=>f.a+(1+x*x)*f.b, point=(x,y)=>[175+82*x,254-82*(y+h(x))];
 const line=(y,dir=1)=>curve(100,t=>point(dir*(2*t-1),y));
 const band=(a,b)=>line(a)+" "+line(b,-1)+" Z";
 let tank=path(band(1,0),"#e3ecef")+path(band(0,-1),"#96d6d0");
 for(let i=-3;i<=3;i++){
  tank+=path(line(i/4),"none","#ffffff",.85);
  tank+=path(point(i/4,-1)+" "+point(i/4,1),"none","#ffffff",.85)
 }
 tank+=path(band(1,-1),"none","#637f84",1.3)+path(line(0),"none","#006e72",2.7);
 tank+=path(curve(112,t=>point(-.5+.25*Math.cos(t*2*Math.PI),-.5+.25*Math.sin(t*2*Math.PI)))+" Z","#e79666","#a63e1a",1.7);
 tank+=path("62,149 99,149 134,192","none","#a63e1a")+label(44,153,"固体");
 tank+=path("215,151 245,127 273,127","none","#006e72")+label(294,132,"水面");
 el("tank").innerHTML=tank;
 const d=x=>h(x)-1-x*x;
 const amp=Math.max(Math.abs(d(0)),Math.abs(d(1)),1e-12);
 const X=x=>289+x*224,Y=v=>97-78*v/amp;
 const pt=x=>[X(x),Y(d(x))];
 let g="";
 for(const k of [-1,0,1]){
   const y=Y(k*amp);
   g+=path("65,"+y+" 513,"+y,"none",k?"#d7e3e2":"#758889",k?1:1.5);
   if(!k||amp>1e-12)g+=label(30,y+5,k?(k*amp).toExponential(1):"0");
   g+=label(X(k),205,k);
 }
 g+=path("65,97 "+curve(200,t=>pt(2*t-1))+" 513,97 Z","#d5eeea");
 g+=path("65,97 513,97","none","#73898b",1)+path(curve(200,t=>pt(2*t-1)),"none","#006e72",3);
 for(const x of [-1,0,1]){
    const [px,py]=pt(x);g+='<circle cx="'+px+'" cy="'+py+'" r="5" fill="'+(d(x)<0?"#a63e1a":"#006e72")+'"/>';
 }
 el("chart").innerHTML=g;
}
function show(){
 const i=Number(el("time").value),f=data[scenario].frames[i];
 buttons.forEach((b,j)=>b.setAttribute("aria-pressed",j===scenario));
 el("clock").value=(i/64).toFixed(6);
 for(const [k,x] of [["center",1],["edge",2]]){
    const n=f[k];el(k).textContent=(n>x?"↑ ":n<x?"↓ ":"")+n.toFixed(9);
    el(k).style.color=n<x?"#a63e1a":"#006e72"
 }
 el("story").textContent=!i?"静止した初期状態です。中央の高さは 1、両端は 2 です。":f.center>1?"中央が上がり、両端が下がっています。":"中央も両端も下がっています。";
 el("radius").textContent=f.radius;el("upper").textContent=f.upper;el("count").textContent=f.smaller+" / 5";
 el("explain").textContent=!i?"初期の累積加熱はすべてゼロです。":"衝撃波加熱の下限は、収支差の絶対値上限の "+f.shock.toLocaleString("ja-JP")+" 倍以上です。";
 const m=Math.max(...f.values,1e-40);
 el("ledger").innerHTML=f.ledger.map(([l,u],j)=>'<tr><th scope="row">'+labels[j]+(j<5?'<div class="meter"><span style="width:'+100*f.values[j]/m+'%"></span></div>':'')+'</th><td>'+l+'</td><td>'+u+'</td></tr>').join("");
 draw(f)
}
buttons.forEach((b,i)=>b.onclick=()=>{scenario=i;show()});
el("time").oninput=show;show()
</script></html>"""

if __name__ == "__main__":
    print(page(json.load(sys.stdin)))
