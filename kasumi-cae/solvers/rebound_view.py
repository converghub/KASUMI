"""Offline inverse-calibration and mesh viewer for sections 95–104."""

import json
import sys
from fractions import Fraction as Q
from pathlib import Path

from .driven import encode
from .parcel_zeros import isolate
from .rebound import TICKS, estimate

TIME = Q("1.687807240304805")
ERRORS = ("0", "0.0001", "0.001", "0.005")
RECORD = (
    Path(__file__).resolve().parents[2]
    / "research/records/free_result/pulse_refine.json"
)


def table():
    # Only load exact integer endpoints into the browser. JS numbers do not
    # resolve 64-bit ticks. Formatting uses outward integer division.
    def bounds(t, e):
        r = estimate(t, e)
        lo, hi = (Q(k) * TICKS for k in r["compression"])
        assert lo.denominator == hi.denominator == 1
        return [str(lo), str(hi)]

    return [
        [bounds(t, e) for e in ERRORS]
        for t in [TIME] + [Q(i, 1000) for i in range(1501, 1723)]
    ]


def examples():
    return [
        isolate(turns, width="1e-15")
        for turns in (
            [1, 1],
            [1, 12],
            [1, 12, 144],
            [2] * 5 + [11] * 4,
            [2] * 5 + [Q(11) - Q("1e-20")] * 4,
            [2] * 5 + [Q(11) + Q("1e-20")] * 4,
        )
    ]


def render():
    pulses = json.loads(RECORD.read_bytes())
    points = [
        [
            {
                "cells": r["cells"],
                "zero": r["zero"],
                "heat": r["heat"],
                "delta": r["stepHalving"]["absZeroShift"],
            }
            for r in case["rows"]
        ]
        for case in pulses["cases"]
    ]
    return (
        PAGE.replace("@intervals@", encode(table()).strip())
        .replace("@pulses@", encode(points).strip())
        .replace("@mixes@", encode(examples()).strip())
        .replace("@ticks@", str(TICKS))
    )


PAGE = r"""<!doctype html>
<html lang="ja"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>二つの熱量が一致する時刻から圧縮率を読む ｜ KASUMI</title>
<style>
*{box-sizing:border-box}body{margin:0;color:#152e3e;background:#f3f6f6;font:15px/1.65 system-ui,sans-serif;font-variant-numeric:tabular-nums}
main{max-width:1070px;margin:auto;padding:28px 25px 60px}header,.row,.controls,.stats,.key,.two{display:flex;align-items:center;gap:18px}
header{justify-content:space-between}header b,small{font:700 12px/1.6 ui-monospace,monospace;letter-spacing:.11em;color:#116966}
h1,h2,p{margin:0}h1{font-size:clamp(22px,3.3vw,35px);letter-spacing:.02em;line-height:1.36;margin:14px 0 6px}h2{font-size:21px;margin:4px 0}
p,summary{color:#485e6a}summary{cursor:pointer}a{color:#126965}.card{padding:23px;margin-top:22px;border-radius:14px;background:white;border:1px solid #d9e2e5}
.controls{align-items:end;margin:12px 0 20px;flex-wrap:wrap;gap:14px}
label{display:block;font-size:13px;color:#405963;font-weight:600}label:first-child{flex:2 1 220px}
input,select,button{cursor:pointer;display:block;width:100%;margin-top:5px;min-height:38px;font:inherit;color:inherit;accent-color:#137c78}
input{margin-bottom:0}select,button{border:1px solid #b6cacc;background:#fff;padding:6px 12px;border-radius:7px}
button{width:auto;color:#096560;font-size:14px}button:hover,button[aria-pressed=true]{background:#126966;border-color:#126966;color:white}
.stats{gap:1px;background:#35606d;border-radius:10px;overflow:hidden;align-items:stretch}
.stats div{flex:1 1 0;background:#16394a;color:#c6dfe5;padding:14px 18px;font-size:13px}
.stats b{display:block;color:white;font-size:clamp(16px,2.05vw,22px);letter-spacing:-.025em;line-height:1.5;margin-top:3px}
#time{font:700 16px ui-monospace,monospace;float:right;color:#096560}.key{font-size:13px;gap:14px;flex-wrap:wrap;margin-top:15px}
.key i{display:inline-block;width:14px;height:3px;vertical-align:middle;margin-right:5px}.teal{background:#067973}.red{background:#b64b21}
svg{display:block;width:100%;overflow:visible}svg text{fill:#425769;font:13px system-ui,sans-serif}
.note{font-size:13px;color:#475c69;line-height:1.7;margin-top:10px}.two{align-items:center;margin-top:10px}.two>div{flex:1;min-width:0}
table{font-size:14px;width:100%;border-collapse:collapse;text-align:right}th,td{padding:7px;border-bottom:1px solid #e4ebed}th{text-align:left;font-weight:500}
thead td,thead th{font-size:12px;color:#526b74;background:#f3f6f6}.row{gap:8px;flex-wrap:wrap}.row b{margin-left:auto;font-size:14px}
#event{color:#115b59;font-weight:600;margin-top:10px}#cut{color:#913c1c}.line{border-top:1px solid #dce5e8;padding-top:10px;margin-top:16px}
@media(max-width:760px){main{padding:19px 11px 38px}.card{padding:15px}.stats,.two{display:grid;grid-template-columns:100%}.stats div{padding:8px 13px}
.stats b{font-size:19px}.row b{margin:0;width:100%}.controls{gap:7px 12px}.controls label:first-child{flex-basis:100%}select,button{padding:6px 8px}
h2{font-size:18px}.two{gap:12px}header b,small{font-size:10px}table{font-size:13px}td,th{padding:6px 3px}body{font-size:14px}}
</style>
<main>
<header><b>KASUMI　/　CAE</b><small>THERMAL HISTORY　 01 — 03</small></header>
<h1>二つの熱量が一致する時刻から圧縮率を読む</h1>
<p>円筒の気体を圧縮し、時刻 1 から膨張させる。断熱変化を差し引いた内部エネルギー J と、実際に生じた体積粘性熱 Q が再び一致する時刻を使う。反転するのは差 J − Q の符号。</p>
<section class="card">
<small>01　/　円筒の厳密解　　§95–99</small>
<h2>測定誤差を含めて逆算する</h2>
<div class="controls">
<label>反転時刻 τ <output id="time"></output><input id="clock" type="range" min="1501" max="1722" value="1688" step="1"></label>
<button id="unit" type="button">c = 1 の検証例</button>
<label>時刻の許容誤差<select id="noise"><option>± 0</option><option selected>± 0.0001</option><option>± 0.001</option><option>± 0.005</option></select></label>
<label>気体のセル数 N<select id="grid"><option>8</option><option>16</option><option>32</option><option selected>64</option><option>128</option><option>256</option></select></label>
</div>
<div class="stats" aria-live="polite">
<div>初期体積からの減少率 (%)<b id="fraction"></b></div>
<div>圧縮の係数 c<b id="coef"></b></div>
<div>圧力の最大絶対誤差 c / (2N)<b id="pressure"></b></div>
</div>
<p id="cut" class="note"></p>
<div class="key"><span><i class="teal"></i>断熱補正後 J</span><span><i class="red"></i>体積粘性熱 Q</span><span>縦軸は J(1) を 1 とした値</span></div>
<svg role="img" aria-label="時刻0から2の熱量。反転時刻で二本の線が交わる" id="graph"></svg>
<p id="event"></p>
<p class="note">曲線は観測中心値での概形。網掛けは時刻幅を示す。上の 3 区間は両端を外向きに丸めた。圧力誤差はセル右端の値をセル内に割り当てたときの全時空間での最大値。反転時刻は格子数に依存しない。時刻と圧力は無次元。</p>
<details class="line"><summary>適用条件と証明の範囲</summary>
<p class="note">半径の二乗が 1 + c(t − 1)² で、外圧がこの運動に整合し、比熱比が 2、体積粘性係数が正の解に限る。気体の初期圧力は正とする。時刻の原点と折り返し時刻は既知とした。初期の自明な一致は除く。</p>
<p class="note">c = 1 のとき 1.68780724030480 &lt; τ &lt; 1.68780724030481 を Lean で証明。検証例の読みはその中点。入力誤差を 0 にすると中点そのものを厳密な観測と仮定する。逆算の表は Arb の区間演算と 64 回の二分法で生成した。ブラウザーの描画は浮動小数点近似。</p>
</details></section>
<section class="card">
<small>02　/　外圧パルスの数値実験　　§100–101</small>
<h2>格子を細かくすると反転はどう動くか</h2>
<p>外圧を時刻 0 から 1 まで変化させ、その後は一定に保つ。上の円筒とは外圧も初期状態も異なるので、圧縮率の逆算式は適用しない。</p>
<div class="row"><button id="plus">加圧 ＋60%</button><button id="minus">減圧 −30%</button><b id="trend"></b></div>
<div class="two"><div><svg role="img" aria-label="8から256セルの格子別反転時刻" id="refine"></svg>
<p class="note" id="detail"></p></div>
<div><table><thead><tr><th>累積加熱 (t = 2)</th><td>8 セル</td><td>256 セル</td></tr></thead><tbody id="heats"></tbody></table></div></div>
<p class="note line">各点は時刻 1〜2 の三次エルミート補間で求めた零点。8 セルでは別計算による区間包囲と照合した。格子間の差や時間刻みを半分にした差は、連続体に対する誤差上限を与えない。</p>
</section>
<section class="card">
<small>03　/　一定発熱率の粒子群　　§102–104</small>
<h2>どの一致が符号の反転を伴うか</h2>
<p>各粒子の発熱率を 1 に固定する。粒子ごとの J − Q は一度だけ符号を変える。合計すると、圧縮から膨張へ移る時刻の違いで零点が増えたり消えたりする。</p>
<div class="controls"><label>粒子数と折り返し時刻<select id="preset">
<option>2 粒子　同時に 1</option><option selected>2 粒子　1 と 12</option>
<option>3 粒子　1 と 12 と 144</option>
<option>9 粒子　5 個が 2、4 個が 11</option>
<option>9 粒子　後の群を 10⁻²⁰ 早める</option>
<option>9 粒子　後の群を 10⁻²⁰ 遅らせる</option>
</select></label><b id="counts" aria-live="polite"></b></div>
<div class="two"><div>
<svg role="img" id="mix" aria-label="粒子群の加熱の差を時刻の二乗で割った曲線"></svg>
<p class="note">縦軸は合計した差を時刻の二乗で割った値。時刻 0 は右極限。横軸は時刻。橙は正、緑は負を表す。</p>
</div><div>
<table><thead><tr><th>一致時刻の包囲</th><td>前後の符号</td></tr></thead><tbody id="events"></tbody></table>
<p class="note" id="explain"></p>
</div></div>
<p class="note line">各粒子の比体積は 1 + (t − s)²、s は折り返し時刻。質量は全て同じ。初期を除く一致回数の最大値 2n − 1 はこのモデルでの Lean 定理。時刻の表は有理数のシュトゥルム列で全ての零点を分離し、外向きに丸めた。近接した点は図では重なる。流体の運動量式や固体の運動はこの例の条件に含まない。</p>
</section></main>
<script>
"use strict";
const table=@intervals@, pulses=@pulses@, ticks=@ticks@n;
const el=id=>document.getElementById(id);
let unit=true,down=false;
const line=(x,y,X,Y,color,dash="")=>'<line x1="'+x+'" y1="'+y+'" x2="'+X+'" y2="'+Y+'" stroke="'+color+'" stroke-dasharray="'+dash+'"/>';
const text=(x,y,s,a="middle")=>'<text x="'+x+'" y="'+y+'" text-anchor="'+a+'">'+s+'</text>';
const path=(pts,color)=>'<polyline points="'+pts.map(p=>p.join(",")).join(" ")+'" fill="none" stroke="'+color+'" stroke-width="2.4" stroke-linejoin="round"/>';
const fmt=(x,y,n,up)=>{
 if(!y)return "∞";
 const scaled=(x*10n**BigInt(n)+(up ? y-1n:0n))/y;
 const digits=String(scaled).padStart(n+1,"0");
 return digits.slice(0,-n)+"."+digits.slice(-n);
};
function update(){
 const i=unit ? 0:Number(el("clock").value)-1500, t=unit?1.687807240304805:1.5+i/1000;
 const j=el("noise").selectedIndex,e=[0,.0001,.001,.005][j], n=BigInt(el("grid").value);
 const [l,h]=table[i][j].map(BigInt);
 const bounds=(a,b,f,d)=>fmt(l*a,(ticks-l*b)*f,d,false)+" – "+fmt(h*a,(ticks-h*b)*f,d,true);
 el("fraction").textContent=bounds(100n,0n,1n,4);
 el("coef").textContent=bounds(1n,1n,1n,5);
 el("pressure").textContent=bounds(1n,1n,2n*n,7);
 el("time").textContent=unit ? "1.687807240304805":t.toFixed(3);
 el("clock").setAttribute("aria-valuetext",el("time").textContent);
 el("unit").setAttribute("aria-pressed",String(unit));
 el("cut").textContent=h===ticks ? "時刻幅が下限 1.5 に達するため、c と圧力誤差に有限な上限はありません。":l===0n?"時刻幅が実現可能域の上端を含みます。下限 0 は極限値です。":"";
 const m=BigInt(table[i][0][0]), c=Number(m)/Number(ticks-m), k=Math.sqrt(c);
 const J=u=>(1+u**3)/(1+c*u*u);
 const Q=u=>3*((1+u)-(Math.atan(k)+Math.atan(k*u))/k)/c;
 const g=el("graph"), w=g.clientWidth, H=240, x=t=>36+(w-51)*t/2;
 const top=Math.max(1,Q(1),J(1)), y=v=>H-31-v*(H-74)/top;
 let p="", fill="#e1eaed";
 g.setAttribute("viewBox","0 0 "+w+" "+H);
 for(const v of [0,.5*top,top]){
   p+=line(x(0),y(v),x(2),y(v),fill)+text(29,y(v)+4,v.toFixed(2),"end");
 }
 for(const s of [0,.5,1,1.5,2])p+=text(x(s),H-10,s);
 if(e>0)p+='<rect x="'+x(t-e)+'" y="29" width="'+(x(t+e)-x(t-e))+'" height="'+(H-60)+'" fill="#e9c081"/>';
 p+=line(x(1),28,x(1),y(0),"#79969a","4 4")+text(x(1),17,"折り返し");
 p+=line(x(t),28,x(t),y(0),"#74502f","4 4")+text(x(t),17,"反転");
 for(const [f,color] of [[Q,"#b64b21"],[J,"#067973"]]){
   const pts=[];
   for(let i=0;i<=1000;i++){let u=i/500-1; pts.push([x(1+u),y(f(u))]);}
   p+=path(pts,color);
 }
 g.innerHTML=p+'<circle cx="'+x(t)+'" cy="'+y(J(t-1))+'" r="4.5" fill="#122d3d" stroke="white"/>';
 el("event").textContent="0 < t < τ では J が過大、τ < t では J が過小。時刻 τ で差がゼロになる。";
}
function mesh(){
 el("plus").setAttribute("aria-pressed",String(!down));
 el("minus").setAttribute("aria-pressed",String(down));
 const z=pulses[Number(down)],a=z[0],b=z[5],g=el("refine"),w=g.clientWidth,H=195;
 const x=i=>56+(w-77)*i/5, y=v=>H-34-(v-a.zero)*132/(b.zero-a.zero);
 g.setAttribute("viewBox","0 0 "+w+" "+H);
 el("trend").textContent=down?"J − Q は負から正へ":"J − Q は正から負へ";
 let p="";
 for(let j=0;j<3;j++){
   const v=a.zero+(b.zero-a.zero)*j/2;
   p+=text(47,y(v)+5,v.toFixed(3),"end")+line(x(0),y(v),x(5),y(v),"#dee7e8");
 }
 const color=down?"#076d85":"#b64b21";
 p+=path(z.map((r,i)=>[x(i),y(r.zero)]),color);
 z.forEach((r,i)=>{
   p+='<circle cx="'+x(i)+'" cy="'+y(r.zero)+'" r="4" fill="'+color+'"><title>'+r.cells+' セル　'+r.zero.toFixed(12)+'</title></circle>'+text(x(i),H-11,r.cells);
 });
 g.innerHTML=p;
 el("detail").textContent="8 → 256 セルで時刻 "+a.zero.toFixed(9)+" → "+b.zero.toFixed(9)+"。時間刻み半減時の最大時刻差は約 "+Math.max(...z.map(r=>r.delta)).toExponential(2)+"。";
 const heat={bulk:"気体の体積粘性",drag:"液体の抵抗",liquid:"液体の粘性",solid:"固体の粘性",slip:"外面のすべり"};
 el("heats").innerHTML=Object.keys(heat).map(k=>"<tr><th>"+heat[k]+"</th><td>"+a.heat[k].toFixed(7)+"</td><td>"+b.heat[k].toFixed(7)+"</td></tr>").join("");
}
el("clock").oninput=()=>{unit=false;update()};
el("noise").onchange=el("grid").onchange=update;
el("unit").onclick=()=>{unit=true;el("clock").value=1688;update()};
el("minus").onclick=()=>{down=true;mesh()};
el("plus").onclick=()=>{down=false;mesh()};
const mixes=@mixes@;
function group(){
 const k=el("preset").selectedIndex, obj=mixes[k], events=obj.events;
 const cross=events.filter(e=>e.kind==="crossing").length;
 el("counts").textContent="一致 "+events.length+" 回　反転 "+cross+" 回　接触 "+(events.length-cross)+" 回";
 const ratio=s=>{const [a,b="1"]=s.split("/");return [BigInt(a),BigInt(b)]};
 const approx=s=>{const [a,b]=ratio(s);return Number(a)/Number(b)};
 el("events").innerHTML=events.map(e=>{
   const [a,b]=e.time.map(ratio), n=k>2?12:7;
   const sign=u=>u>0?"＋":"−";
   return "<tr><th>"+fmt(...a,n,false)+"<br>〜 "+fmt(...b,n,true)+"</th><td>"+sign(e.before)+" → "+sign(e.after)+(e.kind==="touch"?"（接触）":"")+"</td></tr>";
 }).join("");
 el("explain").textContent=["折り返しがそろうと、両粒子の差は同時にゼロになる。","各粒子の反転は 1 回でも、合計の反転は 3 回になる。","3 粒子で上限の 5 回を達成する。","時刻 4 は二重根。合計の符号が変わるのは 15 だけ。","後の 4 粒子の折り返しを 11 よりわずかに早めると、時刻 4 付近の一致が消える。","後の 4 粒子の折り返しを 11 よりわずかに遅らせると、時刻 4 の接点が 2 個の零点に分かれる。"][k];
 const turns=obj.turns.map(approx), end=approx(obj.end);
 const data=Array.from({length:1601},(_,i)=>{
   const t=end*i/1600;
   return [t,turns.reduce((v,s)=>v+(s-2*t/3)/(1+(t-s)**2),0)];
 });
 const g=el("mix"), w=g.clientWidth,H=215, vals=data.map(pair=>pair[1]);
 const bot=Math.min(...vals),top=Math.max(...vals);
 const x=t=>40+(w-61)*t/end,y=v=>H-29-(H-46)*(v-bot)/(top-bot);
 g.setAttribute("viewBox","0 0 "+w+" "+H);
 let p=line(x(0),y(0),x(end),y(0),"#789299","3 2");
 for(const t of [0,end/4,end/2,end*3/4,end])p+=text(x(t),H-8,t);
 for(const v of [bot,top])p+=text(34,y(v)+4,v.toFixed(1),"end");
 let points=[[x(0),y(data[0][1])]];
 const color=v=>v>0?"#b64b21":"#067973";
 for(let i=1;i<data.length;i++){
   const [a,u]=data[i-1],[b,v]=data[i];
   if((u>0)!==(v>0)){
     const mid=[x(a+(b-a)*u/(u-v)),y(0)];
     p+=path([...points,mid],color(u));
     points=[mid];
   }
   points.push([x(b),y(v)]);
 }
 p+=path(points,color(data[data.length-1][1]));
 for(const e of events) p+='<circle cx="'+x(approx(e.time[0]))+'" cy="'+y(0)+'" r="4" fill="'+(e.kind==="touch"?"white":"#192d40")+'" stroke="#192d40"/>';
 g.innerHTML=p;
}
el("preset").onchange=group;
window.onresize=()=>{update();mesh();group()};
update();mesh();group();
</script></html>
"""


if __name__ == "__main__":
    sys.stdout.write(render())
