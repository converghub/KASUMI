"""Self-contained comparison of the two pressure pulses."""

import argparse
from pathlib import Path

from .driven import encode
from .feedback import record
from .feedback_certificate import certify


def render(data):
    payload = encode({"run": data, "bounds": certify(data)}).replace("<", "\\u003c")
    return PAGE.replace("__RECORD__", payload)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=Path("build/feedback"))
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    (args.out / "index.html").write_text(render(record()), encoding="utf-8")


PAGE = r"""<!doctype html>
<html lang="ja"><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>外圧に応答する気液面 | KASUMI CAE</title>
<style>
*{box-sizing:border-box}
body{margin:0;color:#152f42;background:#edf2f3;font:15px/1.6 -apple-system,BlinkMacSystemFont,"Hiragino Sans",sans-serif;font-variant-numeric:tabular-nums}
main{max-width:1090px;margin:auto;padding:28px 24px 42px}
header,.bar,.row,.controls{display:flex;align-items:center;gap:14px;flex-wrap:wrap}
header,.bar,.row{justify-content:space-between}
h1,h2,p{margin:0}h1{letter-spacing:-.03em;font-size:clamp(24px,4vw,35px)}
h2{font-size:17px}p,.muted{color:#516876;font-size:13px}
.brand{letter-spacing:.18em;font-weight:700;font-size:12px;color:#1a6866}
button,input,select{font:inherit;accent-color:#046965;cursor:pointer}
button,select{border:1px solid #c3d0d3;color:inherit;border-radius:9px;background:#fff;padding:8px 14px}
button:hover{background:#dceeee}button[aria-pressed=true]{background:#0b5454;color:white;border-color:#0b5454}
.controls{margin:20px 0 12px;padding:12px 18px;background:#fff;border-radius:14px}
input{min-width:75px;flex:auto}
output,#time{font:600 18px ui-monospace,monospace}
#time{min-width:7ch} .tabs{display:flex;gap:6px}
.grid{display:grid;grid-template-columns: minmax(0, 0.89fr) minmax(0,1.2fr);gap:12px;margin-bottom:12px}
section{background:#fff;border-radius:14px;padding:18px 20px;min-width:0}
svg{display:block;width:100%;overflow:visible;font:12px -apple-system,sans-serif;fill:#526778}
#radial{max-height:302px;cursor:crosshair}
#curves{cursor:crosshair;margin:12px 0}
.key{font-size:12px;display:flex;gap:12px;flex-wrap:wrap;color:#436070}
.key span::before{content:"";display:inline-block;width:10px;height:10px;background:var(--ink);margin-right:4px;border-radius:50%}
#legend{margin:8px 0 12px}
#probe{border-top:1px solid #dfebec;padding-top:10px}
#cell{max-width:130px}
#values,.stats{display:grid;grid-template-columns:repeat(3,1fr);gap:5px;margin:10px 0}
.stats{grid-template-columns:repeat(2,1fr)}
.metric{font-size:12px;color:#4d6571}
.metric b{display:block;font-size:clamp(15px,2vw,21px);color:#102d42;letter-spacing:-.03em}
.note{background:#e8f5f3;color:#184e51;padding:12px;border-radius:9px;font-size:13px}
table{border-collapse:collapse;width:100%;margin:12px auto}
caption{text-align:left;font-weight:600}
td,th{text-align:right;font-size:14px;padding:6px 0;border-bottom:1px solid #e1eaeb}
td:first-child,th:first-child{text-align:left}
th{color:#516876;font-size:12px;font-weight:500}
td:not(:first-child){font-family:ui-monospace,monospace}
em{font-style:normal;color:#04726b}
details{padding:12px 0 0}summary{font-weight:600;cursor:pointer}
#limits{background:#17394b;color:white}#limits p{color:#dbe7ef;margin-top:6px} #limits b{color:#99ecdc}
.heat{display:block;border-bottom:3px solid #0c817b}
@media(max-width:780px){main{padding:16px 12px}.grid{grid-template-columns:minmax(0,1fr)}section{padding:14px}.controls{gap:9px;padding:10px}.controls label{font-size:13px}.controls input{width:80px}#curves{font-size:15px}}
@media(max-width:415px){button,select{padding:7px 9px;font-size:14px}td{font-size:12px}th{font-size:11px}.key{gap:8px}#cell{max-width:96px}.row{gap:6px}#values{gap:0}.metric{font-size:11px}#time{font-size:15px}#radial{max-height:260px}}
</style>
<main>
<header><div><div class="brand">KASUMI &nbsp; / &nbsp; CAE &nbsp;  · &nbsp; 08</div><h1>外圧に応答する気液面</h1></div>
<div class="tabs"><button id="up" aria-pressed="true">加圧 ＋60%</button><button id="down" aria-pressed="false">減圧 −30%</button></div></header>
<div class="controls"><button id="play">再生</button><label for="step">時刻</label>
<input type="range" min="0" max="32" step="1" value="16" id="step"><output id="time" for="step"></output>
<button id="peak">外圧の頂点</button><button id="end">負荷終了</button></div>
<div class="grid">
<section>
<div class="bar"><h2>断面と気体圧力</h2><span class="muted">破線は初期の気液面</span></div>
<svg id="radial" viewBox="-175 -155 350 310" role="img" aria-label="気体8層と液体、弾性体の同心円断面"></svg>
<div class="key" id="legend"><span style="--ink:#afd8d6">低圧</span><span style="--ink:#e87931">高圧</span><span style="--ink:#4287cf">液体</span><span style="--ink:#24475a">弾性体</span></div>
<div class="row" id="probe"><label for="cell">気体セル <b id="index"></b> / 8</label><input id="cell" type="range" min="0" max="7" value="7"></div>
<div id="values"></div><p>中心から外側に番号を付けています。断面を押すと測定位置を選べます。</p>
</section>
<section>
<div class="bar"><h2>圧力はどこまで伝わったか</h2><select aria-label="時系列の表示量" id="field"><option value="pressure">圧力</option><option value="radius">気液面半径</option></select></div>
<div id="series" class="key"></div>
<svg id="curves" viewBox="0 0 500 236" role="img" aria-label="圧力または半径の時系列。横軸は時刻"></svg>
<div class="stats" id="stats"></div>
<div class="note" id="explain"></div>
</section></div>
<div class="grid">
<section><h2>5種類の累積発熱</h2>
<table><thead><tr><th>機構</th><th>計算値</th><th>絶対誤差上限</th></tr></thead><tbody id="heat"></tbody></table>
<p>上限は保存値についての先験評価です。右列は小数第6位で切り上げています。棒の長さは各計算値の積算熱全体に占める割合です。</p>
</section>
<section><h2>機械エネルギーの収支</h2>
<table><tbody id="ledger"></tbody></table>
<p>可逆圧縮は圧縮時を正とします。気体の粘性熱は内部エネルギーに残り、全エネルギーの損失からは除きます。</p>
</section></div>
<section id="limits">
<h2>解が取り得る範囲</h2><p id="proof"></p>
<details><summary>この保証で分かること</summary>
<p>Lean で、外圧を先に指定した有限個の気体セルと連続体の液体・固体について、全時刻の状態軌道と一意性を証明しています。標準初期値と一度の正弦二乗パルスでは、振幅から半径と累積熱を囲えます。有理数の計算でこの範囲の両端と保存値の距離を比較しています。残差が小さくても、解の誤差が同程度とは限りません。</p>
<p>この画面は無次元、単位角・単位軸長当たりの計算です。気体8セル、時間1024分割の固定刻みRK4法で計算した33時点を表示します。軸すべりは速度一定の外部駆動です。気体体積粘性と厳密な衝撃波の発熱は区別しています。連続気体への収束、任意形状、熱伝導は検証範囲外です。</p>
</details>
</section>
</main>
<script id="data" type="application/json">__RECORD__</script>
<script>
"use strict";
const el=id=>document.getElementById(id);
const {run,bounds}=JSON.parse(el("data").textContent);
const step=el("step"),cell=el("cell"),field=el("field");
const names={bulk:"気体の体積粘性",drag:"液体の抵抗",liquid:"液体の粘性",solid:"固体の粘性",slip:"外面すべり"};
const fmt=(n,d=6)=>n.toFixed(d);
const tag=(s,n)=>'<div class="metric">'+s+'<b>'+fmt(n)+'</b></div>';
const sum=o=>Object.values(o).reduce((x,y)=>x+y,0);
const upper=s=>{const n=(BigInt(s.replace(".",""))+999999n)/1000000n;return String(n/1000000n)+"."+String(n%1000000n).padStart(6,"0")};
let mode=0,timer;
function radial(z,j){
 const r2=z.Q.at(-1), R=x=>Math.sqrt(x)*99;
 const disk=(v,color,edge="#f6fafb",w=1)=>'<circle cx="0" cy="0" r="'+R(v)+'" fill="'+color+'" stroke="'+edge+'" stroke-width="'+w+'"/>';
 let out=disk(r2+.75,"#24475a")+disk(r2+.25,"#4287cf");
 for(let k=7;k>=0;k--){
  const f=Math.min(1,Math.max(0,(z.p[k]-.6)/1.1));
  const c=[175+57*f,216-95*f,214-165*f].map(Math.round);
  out+=disk(z.Q[k],"rgb("+c+")");
 }
 out+='<circle cx="0" cy="0" r="99" fill="none" stroke="#132f45" stroke-width="1.4" stroke-dasharray="4 4"/>';
 out+=disk(z.Q[j],"none","#102e3f",2);
 if(j)out+=disk(z.Q[j-1],"none","#102e3f",2);
 const dot=R((z.Q[j]+(z.Q[j-1]||0))/2);
 el("radial").innerHTML=out+'<circle cx="'+dot+'" cy="0" r="4" fill="#fff" stroke="#102e3f" stroke-width="2"/>';
 el("index").textContent=j+1;
 el("values").innerHTML=tag("圧力 p",z.p[j])+tag("有効圧 P",z.P[j])+tag("体積 V",(z.Q[j]-(z.Q[j-1]||0))/2);
}
function chart(rows,i){
 const fs=field.value==="pressure"?
 [["外圧","#ae501d",z=>z.external],["気液面の有効圧","#116c66",z=>z.P[7]],["中心セル圧","#385ab8",z=>z.p[0]]]:
 [["加圧","#ae501d",(_,k)=>bounds[0].rows[k].radius],["減圧","#116c66",(_,k)=>bounds[1].rows[k].radius]];
 el("series").innerHTML=fs.map(([label,c])=>'<span style="--ink:'+c+'">'+label+'</span>').join("");
 const vals=fs.flatMap(([,,fn])=>rows.map(fn));
 const lo=Math.floor(Math.min(...vals)*10-0.1)/10,hi=Math.ceil(Math.max(...vals)*10+.1)/10;
 const X=k=>48+432*k/32,Y=v=>202-181*(v-lo)/(hi-lo);
 let svg='<rect x="48" y="21" width="216" height="181" fill="#f0f5f7"/>';
 for(let j=0;j<=4;j++){
  const v=lo+j*(hi-lo)/4;
  svg+='<line x1="48" x2="480" y1="'+Y(v)+'" y2="'+Y(v)+'" stroke="#ccd8dc"/><text x="40" y="'+(Y(v)+4)+'" text-anchor="end">'+fmt(v,2)+'</text><text x="'+X(j*8)+'" y="224" text-anchor="middle">'+fmt(j/2,1)+'</text>';
 }
 svg+='<path d="M'+X(i)+' 15 V205" stroke="#183040" stroke-dasharray="3 3"/>';
 for(const [,c,fn] of fs){
  const points=rows.map((r,k)=>X(k)+","+Y(fn(r,k))).join(" ");
  svg+='<polyline points="'+points+'" fill="none" stroke="'+c+'" stroke-width="2.6"/><circle cx="'+X(i)+'" cy="'+Y(fn(rows[i],i))+'" r="4" stroke="white" fill="'+c+'"/>';
 }
 el("curves").innerHTML=svg;
}
function draw(){
 const i=+step.value,j=+cell.value,rows=run.cases[mode].rows,z=rows[i],b=bounds[mode],p=b.rows[i];
 el("up").setAttribute("aria-pressed",mode===0);el("down").setAttribute("aria-pressed",mode===1);
 el("time").textContent=fmt(z.time,4);
 radial(z,j);chart(rows,i);
 el("stats").innerHTML=tag("外圧",z.external)+tag("気液面の有効圧",z.P[7])+tag("中心セル圧",z.p[0])+tag("気液面半径",p.radius);
 el("explain").textContent=i===0?"静止状態から開始します。気体の圧力と外圧はともに1です。":(i<16?"時刻0.5で外圧の変化が最大になり、時刻1で初期値に戻ります。":"外圧は1に戻っています。中心セルの圧力と気液面の半径は引き続き変化します。");
 const heat=sum(z.heat);
 el("heat").innerHTML=Object.keys(names).map(k=>'<tr><td>'+names[k]+'<span class="heat" style="width:'+100*(heat?z.heat[k]/heat:0)+'%"></span></td><td>'+fmt(z.heat[k])+'</td><td>'+upper(p.errors[k])+'</td></tr>').join("");
 el("ledger").innerHTML=[["外圧の仕事",z.outerWork],["軸駆動の仕事",z.sleeveWork],["機械エネルギーの変化",z.mechanical],["可逆圧縮",z.compression],["5熱の合計",heat],["収支残差",z.residual.mechanical]].map(([s,v],k)=>'<tr><td>'+s+'</td><td>'+(k===5?v.toExponential(3):fmt(v,9))+'</td></tr>').join("");
 el("proof").innerHTML='全時刻での半径の範囲は <b>'+b.radius.join(" 〜 ")+'</b>。現在の保存半径に対する絶対誤差上限は <b>'+p.errors.radius+'</b> です。圧力を指定した連成モデルの解と比較しています。';
}
function select(i){step.value=i;draw()}
function stop(){clearInterval(timer);timer=null;el("play").textContent="再生"}
el("play").onclick=()=>{if(timer){stop();return}if(+step.value===32)select(0);el("play").textContent="停止";timer=setInterval(()=>{select(+step.value+1);if(+step.value===32)stop()},200)};
el("peak").onclick=()=>{stop();select(8)};
el("end").onclick=()=>{stop();select(16)};
el("up").onclick=()=>{mode=0;draw()};el("down").onclick=()=>{mode=1;draw()};
step.oninput=()=>{stop();draw()};cell.oninput=field.onchange=draw;
function local(evt){return new DOMPoint(evt.clientX,evt.clientY).matrixTransform(evt.currentTarget.getScreenCTM().inverse())}
el("curves").onclick=evt=>{stop();select(Math.round((local(evt).x-48)*32/432))};
el("radial").onclick=evt=>{const p=local(evt),q=(p.x*p.x+p.y*p.y)/99**2;
 const j=run.cases[mode].rows[+step.value].Q.findIndex(x=>q<=x);
 if(j>=0){cell.value=j;draw()}};
draw();
</script></html>"""


if __name__ == "__main__":
    main()
