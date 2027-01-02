"""Offline comparison of the transverse pulse and the two-coordinate control.

Pipe a mixed study to python -B -m solvers.mixed_view. Diagram geometry uses
midpoints. Comparison signs and all printed bounds use the original ticks.
"""

import json
import sys
from fractions import Fraction

from .duo_view import scientific

HEATS = ("drag", "fluid", "solid", "slip", "shock")
ACCOUNTS = (*HEATS, "mechanical", "rev", "input", "balance", "reading", "pressure")
RADII = ("positionRadius", "velocityRadius", "gradientRadius", "rateGradientRadius")


def _frame(row, scale):
    """Keep the upper bounds separate from the approximations used for graphics."""
    limits = []
    values = {}
    for key in (*ACCOUNTS, "a", "b", "h", "x", "y", "c"):
        lo, hi = row[key]
        if type(lo) is not int or type(hi) is not int or lo > hi:
            raise ValueError(f"invalid interval for {key}")
        values[key] = (
            (lo + hi) / (2 * scale) if key in ACCOUNTS else ((lo + hi) // 2) / scale
        )
        if key in ACCOUNTS:
            limits.append(
                [scientific(lo, scale, False, 10), scientific(hi, scale, True, 10)]
            )
    radii = []
    for key in RADII:
        r = row[key]
        if type(r) is not int or r < 0:
            raise ValueError(f"invalid radius for {key}")
        radii.append(scientific(r, scale, True, 5))
    return dict(values, limits=limits, radii=radii)


def page(data: dict) -> str:
    """Build deterministic HTML with no local file or network dependencies."""
    bits, modes, steps = data["bits"], data["modes"], data["steps"]
    if (
        any(type(i) is not int for i in (bits, modes, steps))
        or min(bits, steps) <= 0
        or modes < 0
    ):
        raise ValueError("invalid study settings")
    end, mach = Fraction(data["time"]), Fraction(data["mach"])
    if end <= 0 or mach <= 1:
        raise ValueError("expected positive duration and compressive launch")
    scale = 1 << bits
    frames = []
    a, b = (data[case]["frames"] for case in ("active", "control"))
    for i, (on, off) in enumerate(zip(a, b, strict=True)):
        active, control = (_frame(row, scale) for row in (on, off))
        direction = [
            int(on[k][0] > off[k][1]) - int(on[k][1] < off[k][0]) for k in HEATS
        ]
        frames.append(
            {"t": str(i * end / 16), "cases": [active, control], "direction": direction}
        )
    if len(frames) != 17:
        raise ValueError("expected 17 frames")
    info = {
        "mach": str(mach),
        "bits": bits,
        "steps": steps,
        "modes": modes,
        "frames": frames,
    }
    return TEMPLATE.replace(
        "{{DATA}}", json.dumps(info, ensure_ascii=False, separators=(",", ":"))
    )


TEMPLATE = r"""<!doctype html>
<html lang="ja">
<head>
<meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>横運動と5つの加熱量 ｜ KASUMI</title>
<style>
:root{--bg:#f5f6f2;--ink:#132f38;--muted:#51676d;--line:#d5deda;--teal:#006e68;--copper:#9d4618;--night:#0d2836;--aqua:#60e7cd}
*{box-sizing:border-box}body{margin:0;background:var(--bg);font:15px/1.65 -apple-system,BlinkMacSystemFont,"Hiragino Sans",sans-serif;color:var(--ink);font-variant-numeric:tabular-nums}
button,input,summary{cursor:pointer}button,input{font:inherit;color:inherit}button{border:1px solid var(--line);background:#fff;font-size:14px;font-weight:600;border-radius:6px;padding:7px 14px}
button:disabled{opacity:.36;cursor:default}button:focus-visible,input:focus-visible,summary:focus-visible{outline:3px solid #f0a63e;outline-offset:3px}
main{max-width:1210px;padding:0 28px 30px;margin:auto}
h1,h2,h3,p{margin:0}h1{font-size:clamp(26px,3vw,38px);letter-spacing:.02em;line-height:1.34}h2{font-size:18px;font-weight:690}h3{font-size:14px}
header,.row,.time,#legend,.mini,.switch,.values,.num{display:flex;align-items:center}
header,.row,.num{justify-content:space-between;gap:12px}
header{padding:18px 0 14px;border-bottom:1px solid var(--line);letter-spacing:.1em;font-weight:600;font-size:12px}
header strong{font:720 18px/1.2 system-ui;letter-spacing:.18em}header svg{vertical-align:-3px;margin-right:8px}
small,.sub,figcaption,.muted,footer{color:var(--muted);font-size:13px}
.intro{padding:24px 0 18px}.intro p{margin-top:6px;color:var(--muted);font-size:14px}
.controls{margin-bottom:15px}.time{flex:1;gap:11px}.time button{min-width:36px;padding:4px 8px;font-size:17px}
.switch{gap:3px;padding:3px;border:1px solid var(--line);background:#e9efeb;border-radius:9px}
.switch button{background:none;border-color:transparent}
.switch button[aria-pressed=true]{color:white;background:var(--teal)}.switch button+button[aria-pressed=true]{background:var(--copper)}
input[type=range]{flex:1;width:60px;min-width:0;accent-color:var(--teal)}
output,bdi,td:not(:first-child),.read,.field strong{font:550 14px/1.5 ui-monospace,Menlo,monospace}
output{min-width:116px;text-align:right;font-size:16px}
.panels{display:grid;grid-template-columns:1.25fr 1fr;gap:17px}
article,details{background:white;border:1px solid var(--line);border-radius:12px;min-width:0;padding:20px 22px}
.tank{position:relative;background:radial-gradient(ellipse at 48% 43%,#1d4353,#0c2533 74%);color:white;border:0}
.tank .sub{color:#c2d9dd}.tank .row:first-child{margin-bottom:3px}
#amp{font-size:13px;color:var(--aqua);font-weight:650}
canvas{display:block;width:100%;aspect-ratio:630/363}
.mini{flex-wrap:wrap;gap:6px 16px;color:#d4e7ed;font-size:13px;justify-content:center}
i{width:10px;height:10px;display:inline-block;background:var(--swatch);margin-right:6px;border-radius:3px}
.values{padding-top:13px;margin-top:13px;border-top:1px solid #365465;justify-content:space-between;gap:8px}
.values span{display:block;font-size:12px;color:#c2d9dd}.values bdi{font-size:clamp(14px,1.45vw,18px)}
#legend{gap:18px;font-size:13px;margin:14px 0 5px}
.dot{display:inline-block;width:10px;height:10px;background:var(--teal);margin-right:6px;border-radius:50%}
.dot.off{background:white;border:2px solid var(--copper);border-radius:1px}
#heat{width:100%;border-collapse:collapse}
#heat th,#heat td{font-size:13px;line-height:1.6}#heat th{text-align:left;font-weight:550}
#heat th:not(:first-child),#heat td:not(:first-child){text-align:right;white-space:nowrap}
#heat th:first-child{font-weight:650}#heat .off{color:var(--copper)}#heat .on{color:var(--teal)}
#heat tr.labels th{font-size:12px;color:var(--muted);font-weight:500}
#heat .numbers th,#heat .numbers td{padding:10px 0 3px}
#heat .track{position:relative;height:15px;padding:0;background:linear-gradient(#eff1ef,#eff1ef) left center /100% 2px no-repeat}
.track .dot{position:absolute;top:3px;margin:0;transform:translateX(-50%)}.track .dot.off{top:2px;width:12px;height:12px}
.track .line{position:absolute;height:2px;top:6px;background:#3b9993}.scale{font-size:12px;color:var(--muted);margin-top:5px}
#finding{padding:11px 14px;border-left:3px solid var(--teal);background:#eff6f2;margin-top:14px;font-size:14px}
.bottom{display:grid;grid-template-columns:1fr 1.25fr;gap:17px;margin:17px 0}
.num{font-size:14px;border-top:1px solid var(--line);padding:8px 0}
.num bdi{font-size:14px}#energy{margin:9px 0}.num bdi{font-size:13px}
.field{display:grid;grid-template-columns:1fr 1fr;gap:15px;margin:18px 0}.field div{border-left:2px solid #9dcfc0;padding-left:12px}
.field span{font-size:13px;display:block;color:var(--muted)}.field strong{font-size:16px}
details{padding:14px 20px}summary{font-weight:650}.scroll{overflow:auto}
#intervals{border-collapse:collapse;width:100%;margin-top:12px;white-space:nowrap}
#intervals td,#intervals th{text-align:right;font-size:13px;border-bottom:1px solid var(--line);padding:7px 8px}
#intervals :is(td,th):first-child{text-align:left;padding-left:0}#intervals thead tr:first-child th{text-align:center}
footer{padding:18px 1px;display:grid;grid-template-columns:1fr 1fr;gap:24px}footer h3{color:var(--ink);margin-bottom:4px}
@media(max-width:960px){main{padding:0 16px 22px}.panels,.bottom{grid-template-columns:1fr 1fr;gap:12px}article{padding:16px}
.panels{grid-template-columns:minmax(0,1fr) minmax(370px,1fr)}#heat .numbers td,#heat .numbers th{font-size:12px}.mini{font-size:12px}.values{flex-wrap:wrap}}
@media(max-width:780px){main{max-width:600px;padding:0 12px 20px}.panels,.bottom,footer{grid-template-columns:1fr;gap:13px}
.intro{padding:17px 0 12px}.controls{flex-wrap:wrap}.time{flex:1 0 100%;gap:7px}.switch{width:100%}.switch button{flex:1}
.time output{font-size:14px;min-width:96px}.mini{gap:4px 10px}.bottom{margin:13px 0}header{font-size:10px;letter-spacing:.04em}
header strong{font-size:16px}.values bdi{font-size:13px}.num,.num bdi{font-size:13px}.field strong{font-size:14px}
article,details{padding:14px}h2{font-size:17px}#amp{font-size:12px}.field{gap:12px 6px}.scale{font-size:11px}}
@media(max-width:365px){.values span,.values bdi{font-size:11px}#heat .numbers th,#heat .numbers td{font-size:11px}.tank .row{gap:4px}.tank h2{font-size:15px}}
</style></head>
<body><main>
<header><strong><svg viewBox="0 0 35 22" width="35" height="22" aria-hidden="true">
<path d="M1 8Q9 0 17 8T34 8M1 15Q9 7 17 15T34 15" fill="none" stroke="#007971" stroke-width="3.3"/></svg>KASUMI</strong>固気液連成　／　物質座標</header>
<section class="intro">
<h1>横運動が変える圧縮と加熱</h1>
<p>水中の弾性球と気液界面を含む流れで、横方向の運動を許した場合と、取り除いた場合を比較します。</p>
</section>
<section class="row controls" aria-label="表示条件">
<div class="switch"><button id="on" aria-pressed="true">横運動あり</button><button id="off" aria-pressed="false">横運動なし</button></div>
<div class="time">
<button id="prev" aria-label="一つ前の時刻">←</button>
<input id="when" type="range" min="0" max="16" value="16" step="1" aria-label="表示時刻">
<button id="next" aria-label="一つ後の時刻">→</button><output for="when" id="time"></output>
</div>
</section>
<section class="panels">
<article class="tank">
<div class="row"><h2>水面と弾性球の変形</h2><span id="amp"></span></div>
<p class="sub" id="scene"></p>
<canvas width="1260" height="726" id="tank" role="img" aria-label="水面と弾性球の変形を拡大した斜投影図"></canvas>
<div class="mini"><span><i style="--swatch:#67ecd5"></i>気液界面</span><span><i style="--swatch:#ffbb65"></i>弾性球</span><span>┄ 初期位置</span></div>
<div class="values">
<div><span>圧縮の速度入力</span><bdi id="reading"></bdi></div>
<div><span>圧縮荷重</span><bdi id="pressure"></bdi></div>
<div><span>横変位の振幅</span><bdi id="height"></bdi></div>
</div>
</article>
<article>
<h2>5種類の累積加熱量</h2><p class="sub">横運動なしを基準に、区間の中点で比べます。</p>
<div id="legend"><span><b class="dot"></b>横運動あり</span><span><b class="dot off"></b>横運動なし</span></div>
<table id="heat" aria-label="各加熱量の比較"></table>
<div class="row scale" id="scale"></div>
<p id="finding"></p>
</article>
</section>
<section class="bottom">
<article><h2>エネルギー収支</h2><p class="sub selected"></p>
<div id="energy"></div>
<p class="sub">収支残差は力学エネルギー変化、累積加熱、可逆圧縮の和から供給仕事を引いた量です。区間の幅は数値上の不確かさを含みます。</p>
</article>
<article><h2>場の誤差上限</h2><p class="sub selected"></p>
<div class="field" id="field"></div>
<p class="sub" id="cut"></p>
</article>
</section>
<details>
<summary>全収支・速度入力・圧縮荷重の上下限を比較する</summary>
<div class="scroll" tabindex="0"><table id="intervals"></table></div>
<p class="sub">元の整数区間から、下限は負の方向、上限は正の方向に丸めて表示しています。</p>
</details>
<footer>
<div><h3>何を計算したか</h3><p id="model"></p></div>
<div><h3>保証の範囲</h3><p id="limits"></p></div>
</footer>
</main>
<script>
"use strict";
const study = {{DATA}};
const $=id=>document.getElementById(id);
const heatKeys=["drag","fluid","solid","slip","shock"];
const names=["相間抗力","流体内部","固体内部","界面すべり","衝撃","力学エネルギー変化","可逆圧縮","供給仕事","収支残差","圧縮の速度入力","圧縮荷重"];
const labels=["横運動あり","横運動なし"];
const exp=(x,d=4)=>x===0?"0":x.toExponential(d).replaceAll("-","−");
const num=x=>x===0?"0":(Math.abs(x)<.001?exp(x,3):String(+x.toPrecision(5)));
const ratio=(f,k)=>f.cases[1][k]>0 ? 100*(f.cases[0][k]/f.cases[1][k]-1) : null;
const span=Math.max(1,Math.ceil(Math.max(...study.frames.flatMap(f=>heatKeys.map(k=>Math.abs(ratio(f,k)))))*1.12));
const peak=Math.max(1e-10,...study.frames.flatMap(f=>f.cases.flatMap(w=>[Math.abs(w.a+w.b),Math.abs(w.a+2*w.b),Math.abs(w.h)])));
const amp=Math.max(1,Math.floor(.38/peak/10)*10);
const canvas=$("tank"),ctx=canvas.getContext("2d");
const g=x=>x>0?Math.exp(-1/x):0;
function profile(x) {
  if(x<=0) return 0;
  for(let i=0;i<study.modes;i++){
    const z=2**(i+1)*x;
    if(z>=1.25) break;
    const u=2-Math.abs(8*(z-1));
    if(u>0) return 2**(-i*(i+2))*g(u)/(g(u)+g(1-u));
  }
  return 0;
}
function path(points,stroke,width=1,fill=null,dash=[]) {
  ctx.beginPath();ctx.setLineDash(dash);
  for(const [x,y] of points) ctx.lineTo(x,y);
  if(fill){ctx.fillStyle=fill;ctx.fill()}
  if(stroke){ctx.strokeStyle=stroke;ctx.lineWidth=width;ctx.stroke()}
  ctx.setLineDash([]);
}
function tank(w){
  ctx.setTransform(2,0,0,2,0,0);ctx.clearRect(0,0,630,363);
  ctx.lineJoin="round";ctx.lineCap="round";
  const point=([x,y,z],gain=amp)=>{
    y+=gain*(w.a+(1+x*x)*w.b);
    z+=gain*w.h*profile(x);
    return [315+186*x+83*z,193+24*x-86*y-44*z];
  };
  const row=(y,z,gain=amp)=>Array.from({length:321},(_,i)=>point([i/160-1,y,z],gain));
  const edge=(a,b,c="#7997a4",width=1,gain=amp,dash=[])=>path([point(a,gain),point(b,gain)],c,width,null,dash);
  const water="#72ebd3", wire="#6b939f";
  for (const i of [-1,1]) {
    for (const j of [-1,1]) {
      edge([i,-1,j],[i,1,j],"#7296a4",1.1,0,[4,6]);
      edge([i,j,-1],[i,j,1],"#7296a4",1.1,0,[4,6]);
      edge([-1,i,j],[1,i,j],"#7296a4",1.1,0,[4,6]);
    }
  }
  for(let i=0;i<=10;i++) {
    const u=i/5-1;
    path(row(-1,u),"#537787",.7);
    edge([u,-1,-1],[u,-1,1],"#537787",.7);
  }
  for(const x of [-1,1]){
    for(const z of [-1,1])edge([x,-1,z],[x,1,z],wire,1);
    edge([x,1,-1],[x,1,1],wire);
    const wall=[[x,0,1],[x,0,-1],[x,-1,-1],[x,-1,1]].map(a=>point(a));
    path(wall,null,0,"#0977ae32");
  }
  for(const z of [-1,1]) path(row(1,z),"#749daa",1);
  path([...row(0,1),...row(-1,1).reverse()],null,0,"#148cd342");
  // Project a latitude and longitude mesh after applying the material map.
  const sphere=(i,j)=>{
    const a=i*Math.PI/18,b=j*Math.PI/14;
    return[Math.cos(a)*Math.cos(b),Math.sin(b),Math.sin(a)*Math.cos(b)];
  };
  const faces=[];
  for(let i=0;i<36;i++)for(let j=-7;j<7;j++){
    const corners=[[i,j],[i+1,j],[i+1,j+1],[i,j+1]].map(([a,b])=>sphere(a,b));
    const [x,y,z]=sphere(i+.5,j+.5);
    const light=Math.max(0,-.52*x+.71*y-.47*z);
    faces.push({depth:.45*x+.71*y-z,fill:"hsl("+(25+18*light)+" 92% "+(40+34*light)+"%)",
      corners:corners.map(([x,y,z])=>point([-.5+x/4,-.5+y/4,z/4]))});
  }
  for(const f of faces.sort((a,b)=>a.depth-b.depth)){
    path([...f.corners,f.corners[0]],f.fill,1,f.fill);
    path(f.corners,"#5d2f161c",.7);
  }
  const wall=ctx.createLinearGradient(0,150,0,310);
  wall.addColorStop(0,"#149bca32");wall.addColorStop(1,"#0f7bcd6b");
  path([...row(0,-1),...row(-1,-1).reverse()],null,0,wall);
  path([...row(0,1),...row(0,-1).reverse()],null,0,"#4ee2c931");
  for(let i=0;i<=20;i++){
    const z=i/10-1;
    path(row(0,z),i%20===0?water:"#58cfbf9c",i%20===0?2.4:1);
    edge([z,0,-1],[z,0,1],"#58cfbf9c",1);
  }
  path(row(0,-1,0),"#e8fcffc0",1.3,null,[5,5]);
  path(row(0,0),water,2.1);
  for(const x of [-1,1])edge([x,0,-1],[x,0,1],water,2);
  if(w.h>0&&study.modes>0){
    const center=point([.5,0,0]);
    ctx.beginPath();ctx.arc(...center,4,0,Math.PI*2);ctx.fillStyle="#f9fffd";ctx.fill();
    path([center,[center[0]+30,center[1]-62],[590,center[1]-62]],water,1.5);
    ctx.font="600 20px system-ui";ctx.fillStyle="#c7fff5";
    ctx.strokeStyle="#123342";ctx.lineWidth=6;ctx.strokeText("横変位の山",481,center[1]-72);ctx.fillText("横変位の山",481,center[1]-72);
  }
  ctx.font="600 17px ui-monospace,monospace";ctx.fillStyle="#b4cdd4";
  for(const [x,y,label] of [[44,6,"X"],[0,-34,"Y"],[23,-17,"Z"]]){
    path([[58,322],[58+x,322+y]],"#a2bfcb",1.5);
    ctx.fillText(label,54+1.27*x,327+1.27*y);
  }
}
let selected=0;
function show(){
  const i=Number($("when").value), f=study.frames[i], w=f.cases[selected];
  $("time").textContent="t = "+f.t;
  $("when").setAttribute("aria-valuetext","時刻 "+f.t);
  $("prev").disabled=i===0;$("next").disabled=i===16;
  $("on").setAttribute("aria-pressed",String(selected===0));
  $("off").setAttribute("aria-pressed",String(selected===1));
  $("amp").textContent="変位 × "+amp;
  $("scene").textContent=labels[selected]+"　／　入射マッハ数 "+study.mach+"　／　斜投影";
  $("reading").textContent=num(w.reading);$("pressure").textContent=num(w.pressure);$("height").textContent=num(w.h);
  tank(w);
  const mode=labels[selected]+"　・　t = "+f.t;
  document.querySelectorAll(".selected").forEach(n=>n.textContent=mode);
  $("heat").innerHTML='<tr class="labels"><th>熱の内訳</th><th>あり</th><th>なし</th><th>増減率</th></tr>'+
    heatKeys.map((k,j)=>{
      const delta=ratio(f,k),pt=50+50*delta/span;
      return '<tr class="numbers"><th scope="row">'+names[j]+'</th><td class="on">'+exp(f.cases[0][k],3)+'</td><td class="off">'+exp(f.cases[1][k],3)+'</td><td>'+
        (delta===null?'—':(delta>0?'+':'')+delta.toFixed(2)+'%')+'</td></tr>'+
        '<tr><td class="track" colspan="4"><span class="line" style="left:'+Math.min(50,pt)+'%;width:'+Math.abs(pt-50)+'%"></span>'+
        (delta===null?'':'<b class="dot off" style="left:50%"></b><b class="dot" style="left:'+pt+'%"></b>')+'</td></tr>';
    }).join("");
  $("scale").innerHTML='<span>−'+span+'%</span><span>0%</span><span>+'+span+'%</span>';
  const up=f.direction.filter(a=>a>0).length,down=f.direction.filter(a=>a<0).length;
  $("finding").textContent=i===0?"初期状態では5種類の累積加熱量がすべてゼロです。":
    down===5?"5項目すべてで、横運動ありの上限が、なしの下限を下回ります。":
    "横運動ありで大きい項目は"+up+"つ、小さい項目は"+down+"つです。残る"+(5-up-down)+"項目は区間が重なります。";
  const energy=[["力学エネルギー変化",w.mechanical],["累積加熱の合計",heatKeys.reduce((s,k)=>s+w[k],0)],["可逆圧縮",w.rev],["供給仕事",w.input]];
  $("energy").innerHTML=energy.map(([k,v])=>'<div class="num"><span>'+k+'</span><bdi>≈ '+num(v)+'</bdi></div>').join("")+
    '<div class="num"><span>収支残差の区間</span><bdi>'+w.limits[8].join('<br>〜 ')+'</bdi></div>';
  $("field").innerHTML=["位置","速度","変位勾配","速度勾配"].map((k,j)=>'<div><span>'+k+'</span><strong>≤ '+w.radii[j]+'</strong></div>').join("");
  const n=study.modes;
  $("cut").textContent="全物質点の各成分に共通する上限です。"+(selected===0?
    "横方向の形状を "+n+" 項で描きます。単位振幅の形状の最大打ち切り誤差は 2⁻"+sup(n*(n+2))+"、勾配は 32 × 2⁻"+sup(n*(n+1))+" です。計算では全モードの質量を反映しています。":
    "横方向の振幅はゼロです。位置・速度と各勾配の区間幅だけがこの上限に寄与します。");
  $("intervals").innerHTML='<thead><tr><th></th><th colspan="2">横運動あり</th><th colspan="2">横運動なし</th></tr><tr><th>項目</th><th>下限</th><th>上限</th><th>下限</th><th>上限</th></tr></thead><tbody>'+
    names.map((k,j)=>'<tr><th scope="row">'+k+'</th>'+f.cases.flatMap(c=>c.limits[j]).map(v=>'<td>'+v+'</td>').join("")+'</tr>').join("")+'</tbody>';
}
const sup=n=>String(n).split("").map(d=>"⁰¹²³⁴⁵⁶⁷⁸⁹"[d]).join("");
$("model").textContent="一辺 2 の立方体に半径 1/4 の弾性球を置き、静止状態から圧縮を加えます。長さ、時間、各物理量は無次元です。横運動ありでは、無限個の帯状の流体変形が一つの振幅で動き、その速度が圧縮荷重に反作用します。対照では荷重と速度入力の両方から横運動の成分を除きます。一般の衝撃波面の伝播は解いていません。";
$("limits").textContent="特定の運動を13変数に帰着する式と場への誤差の伝播を Lean で証明しました。数値は "+study.steps+" 区間、数値の分解能 2⁻"+sup(study.bits)+" の固定小数点による外部の区間計算です。場の誤差は係数区間の中点を格子上で切り下げた値を基準にします。図の投影や画素の誤差は含みません。";
$("when").oninput=show;
$("prev").onclick=()=>{$("when").stepDown();show()};
$("next").onclick=()=>{$("when").stepUp();show()};
$("on").onclick=()=>{selected=0;show()};
$("off").onclick=()=>{selected=1;show()};
show();
</script>
</body></html>"""


if __name__ == "__main__":
    print(page(json.load(sys.stdin)))
