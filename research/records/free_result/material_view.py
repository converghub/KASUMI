"""Generate the offline material diagnostics from the CAE rational evaluator."""

import json
import sys
from fractions import Fraction as Q
from pathlib import Path

CAE = Path(__file__).resolve().parents[3] / "kasumi-cae"


def page():
    sys.path.insert(0, str(CAE))
    try:
        from solvers.material import analyze
        from solvers.material_cells import demo
    finally:
        sys.path.pop(0)

    def report(name, **kwargs):
        record = analyze(**kwargs)["benchmark"][name]
        return {k: v for k, v in record.items() if k != "scope"}

    # Keep all decisions in rational arithmetic. JS only projects the data to SVG.
    steps = [str(Q(1, 2**i)) for i in range(2, 7)]
    probes = [str(Q(1, 2**i)) for i in reversed(range(3, 7))]
    noise = ["0", "1/18", "1/9", "2/9", "4/9", "8/9", "1"]
    reference = demo()
    maximum = Q(reference["totals"]["error_bound"])
    mixes = []
    for i in range(4, -1, -1):
        shear = Q(i, 32)
        strain = Q(80, 3) * shear**2
        gap = Q(2, 9) * shear**4
        kinetic = maximum - strain - gap
        if kinetic < 0:
            raise ValueError("The prescribed energy cannot support this shear.")
        mixes.append(
            {
                "shear": str(shear),
                "strain": str(strain),
                "gap": str(gap),
                "kinetic": str(kinetic),
                "cost": str(kinetic + strain),
            }
        )
    if mixes[0]["cost"] != reference["demo"]["actual_error"]:
        raise ValueError("Cell example disagrees with solver output.")
    table = {
        "maximum": str(maximum),
        "mixes": mixes,
        "steps": steps,
        "probes": probes,
        "noise": noise,
        "cells": [report("tent", step=h) for h in steps],
        "tests": [[report("probe", probe=d, noise=e) for e in noise] for d in probes],
        "pulses": [report("pulse", frequency=str(2**i)) for i in range(9, 17)],
        "values": report("observations"),
    }
    return HTML.replace("@table", json.dumps(table, separators=(",", ":")))


HTML = """<!doctype html>
<html lang="ja">
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>格子の間に隠れるせん断 | KASUMI</title>
<style>
*{box-sizing:border-box}
body{margin:0;background:#f7f7f3;color:#163843;font:15px/1.7 system-ui,sans-serif}
main{max-width:1020px;margin:auto;padding:32px 24px 56px}
header,section{border-top:2px solid #116461;padding-top:14px}
header{font-weight:680;color:#116461;letter-spacing:.13em;font-size:13px}
h1,h2,p{margin:0;text-wrap:pretty}
h1{font-size:clamp(25px,4vw,38px);line-height:1.35;margin:22px 0 10px}
h2{font-size:21px;line-height:1.5;margin-bottom:8px}
h2 span{color:#0c7168;margin-right:.7em;font-size:17px}
section{margin-top:32px}
.grid{display:grid;grid-template-columns:3fr 2fr;gap:24px;align-items:center}
figure{margin:0;min-width:0;background:white;padding:10px 12px}
figcaption,footer,.hint{font-size:13px;color:#415d67}
figcaption{display:flex;flex-wrap:wrap;justify-content:center;gap:4px 18px}
svg{display:block;width:100%;font:14px system-ui,sans-serif;fill:#415d67}
.plus{color:#01756b}.minus{color:#ad4723}
aside{min-width:0}aside p{margin-top:12px}
.controls{display:flex;flex-wrap:wrap;gap:8px 16px}
label{font-size:14px;font-weight:600;display:flex;align-items:center;gap:7px}
select{padding:6px;border:1px solid #849795;background:white;font:inherit;border-radius:4px;color:inherit}
dl{margin:14px 0 6px}dl div{display:flex;justify-content:space-between;align-items:baseline;gap:12px;border-top:1px solid #cdd8d5;padding:5px 0}
dt{font-size:14px}dd{margin:0;font-variant-numeric:tabular-nums;font-weight:640;text-align:right}
output{display:block;background:#deefea;color:#084f50;padding:8px 12px;font-weight:bold}
output.alert{background:#fbe8d8;color:#943d18}
footer{margin-top:32px;border-top:1px solid #a9bcb8;padding-top:14px}
@media(max-width:760px){main{padding:18px 16px 42px}.grid{grid-template-columns:1fr;gap:14px}
figure{padding:8px 0}svg{font-size:16px}}
</style>
<main>
<header>KASUMI　/　材料の識別と安定性</header>
<h1>格子の間に隠れるせん断</h1>
<p>三次元の固体・液体・気体の静止例では、格子点の位置が同じで、密度・コーシー応力・エネルギーがほとんど至る所で一致しても、固体内部の変形に異なる候補が残ります。</p>
<noscript>図の表示には JavaScript を有効にしてください。</noscript>
<section>
<h2><span>01</span>格子を細かくすると何が分かるか</h2>
<div class="grid">
<figure>
<svg id="mesh" viewBox="0 0 480 246" role="img" aria-label="固体側の厚さ方向の座標 z と横変位 w。格子点だけで二候補が重なる"></svg>
<figcaption><b class="plus">━ 変位 ＋w</b><b class="minus">┅ 変位 −w</b><b>● 格子点</b></figcaption>
</figure>
<aside>
<label>格子幅 h <select id="h"></select></label>
<dl id="bounds" aria-live="polite"></dl>
<p>候補を両方許すとき、変位と勾配をともにゼロと推定すれば、それぞれの最悪誤差が最小になります。幅を半分にすると位置の誤差は半減し、折れ点を除いたせん断勾配の誤差は残ります。</p>
<p class="hint">幅ごとに、その格子に合う別の候補対を表示しています。</p>
</aside>
</div>
<p id="observed" class="hint"></p>
</section>
<section>
<h2><span>02</span>法線力をどの精度で測ればよいか</h2>
<div class="grid">
<figure>
<svg id="intervals" viewBox="0 0 480 210" role="img" aria-label="同じせん断増分を加えた二候補の法線力と許容測定区間"></svg>
<figcaption><b>● 予測値</b><b>├─┤ 測定値の許容区間</b></figcaption>
</figure>
<aside>
<div class="controls">
<label>せん断増分 d <select id="d"></select></label>
<label>許容誤差 η <select id="eta"></select></label>
</div>
<dl id="readings"></dl>
<output id="decision" aria-live="polite"></output>
<p>局所の傾き ＋4 と −4 に同じ増分を与えます。条件は η &lt; 64d/9 です。等号では両区間が一点で接し、その値からは区別できません。</p>
<p class="hint">基準面積あたりの法線力を測る局所材料試験です。試験後の流体の再平衡は扱いません。</p>
</aside>
</div>
</section>
<section>
<h2><span>03</span>別の圧力条件で、外力に対する速度の応答を調べる</h2>
<div class="grid">
<figure>
<svg id="motion" viewBox="0 0 480 260" role="img" aria-label="周波数パラメータを倍増したときの中心速度と外力積分の上限。両対数表示"></svg>
<figcaption><b class="plus">━ 中心速度 V</b><b class="minus">┅ 外力積分の上限 Bₘₐₓ</b></figcaption>
</figure>
<aside>
<label>周波数パラメータ n <select id="n"></select></label>
<dl id="dynamic" aria-live="polite"></dl>
<p>どちらもゼロに近づきますが、外力積分の上限の方が速く減ります。比 V/Bₘₐₓ = (n+2)/2048 は際限なく増え、この族に共通する線形の誤差係数は取れません。</p>
<p id="condition" class="hint"></p>
</aside>
</div>
</section>
<section>
<h2><span>04</span>改良則で、同じ観測値に隠れる最大の誤差を調べる</h2>
<p>ここでは別の材料試験を使います。単位セルの伸長比は (8, 1, 1) です。速度・変形勾配・体積比の積分値と全エネルギーを一定に保ち、前半と後半のせん断を逆向きに変えます。</p>
<div class="grid">
<figure>
<svg id="budget" viewBox="0 0 480 178" role="img" aria-label="重み付き二乗誤差に含まれる速度と変形勾配の寄与。上限との差だけを別の目盛りで拡大"></svg>
<figcaption><b class="plus">■ 速度</b><b class="minus">■ 変形勾配</b>体積比の誤差は 0</figcaption>
</figure>
<aside>
<label>せん断の大きさ |s| <select id="mix"></select></label>
<dl id="balance" aria-live="polite"></dl>
<output id="tight"></output>
</aside>
</div>
<p class="hint">前半と後半に等しい大きさで逆向きの速度を与えます。s = 0 で誤差が最大になります。これは観測と整合する場の例で、同じ初期値からの二つの時間発展を示すものではありません。</p>
</section>
<footer>01〜03 は軸方向の伸長比 6、横方向の伸長比 1、剛性 2/3、圧力係数 1 の例。数値と判定は KASUMI CAE の solvers.material と solvers.material_cells が有理数で計算し、図の座標を求めるときだけ小数に変換しています。Python と図の実装は Lean の検証対象外です。</footer>
</main>
<script>
const data=@table;
const el=id=>document.getElementById(id);
const q=s=>{const [a,b=1]=s.split('/');return a/b};
const plus='#01756b',minus='#ad4723',ink='#163843';
const line=(x,y,u,v,c='#cedad9',w=1,d='')=>
  `<line x1="${x}" y1="${y}" x2="${u}" y2="${v}" stroke="${c}" stroke-width="${w}" stroke-dasharray="${d||'none'}"/>`;
const label=(x,y,s,a='middle')=>`<text x="${x}" y="${y}" text-anchor="${a}">${s}</text>`;
const dot=(x,y,c=ink)=>`<circle cx="${x}" cy="${y}" r="4.5" fill="${c}"/>`;
const path=(pts,c,d='none')=>`<polyline fill="none" stroke="${c}" stroke-width="3" stroke-dasharray="${d}" points="${pts.join(' ')}"/>`;
function rows(id,items){
  el(id).innerHTML=items.map(([k,v])=>`<div><dt>${k}</dt><dd>${v}</dd></div>`).join('');
}
function pick(id,items,i,update){
  const sel=el(id);
  items.forEach(x=>sel.add(new Option(x,x)));
  sel.selectedIndex=i;
  sel.onchange=update;
}
function grid(){
  const cell=data.cells[el('h').selectedIndex],h=q(el('h').value);
  const x=z=>462+1600*z,y=w=>120-178*w;
  let s=label(16,20,'w','start')+label(262,240,'固体内の座標 z');
  for(const v of [-.5,-.25,0,.25,.5])s+=line(62,y(v),462,y(v))+label(52,y(v)+5,v,'end');
  for(const z of ['-1/4','-1/8','0'])s+=label(x(q(z)),228,z);
  const a=[],b=[];
  for(let i=1/(4*h)-1;i>=0;i--){
    for(const p of cell.samples){
      const u=x(q(p.z)-i*h);
      a.push([u,y(q(p.plus))]);b.push([u,y(q(p.minus))]);
    }
  }
  s+=path(a,plus)+path(b,minus,'6 3');
  for(let i=0;i<=1/(4*h);i++)s+=dot(x(-i*h),y(0));
  el('mesh').innerHTML=s;
  rows('bounds',[['格子点の位置差',cell.grid_difference],['位置の最悪誤差の最小値 2h',cell.position_error],['勾配の最悪誤差の最小値',cell.gradient_error]]);
}
function probe(){
  const p=data.tests[el('d').selectedIndex][el('eta').selectedIndex];
  const x=f=>60+100*(f+3.5);
  let s=label(260,205,'法線力 P₃₃');
  for(const v of [-3,-2,-1,0])s+=line(x(v),12,x(v),160)+label(x(v),183,v);
  for(const [key,c,y,t] of [['plus',plus,48,'＋4'],['minus',minus,126,'−4']]){
    const [l,r]=p[key+'_interval'].map(v=>x(q(v)));
    s+=label(26,y+5,t)+line(l,y,r,y,c,3)+line(l,y-10,l,y+10,c,2)+line(r,y-10,r,y+10,c,2)+dot(x(q(p[key])),y,c);
  }
  if(!p.separated){
    const u=x((q(p.plus)+q(p.minus))/2);
    s+=line(u,48,u,126,ink,2,'3 4')+label(u-8,92,'共通値','end');
  }
  el('intervals').innerHTML=s;
  rows('readings',[['＋4 からの予測値',p.plus],['−4 からの予測値',p.minus],['誤差の境界 64d/9',p.noise_threshold]]);
  el('decision').textContent=p.separated?'識別可能　両区間は離れています':el('eta').value===p.noise_threshold?'識別不能　両区間が接します':'識別不能　両区間が重なります';
  el('decision').className=p.separated?'':'alert';
}
function motion(){
  const i=el('n').selectedIndex,p=data.pulses[i];
  const x=j=>64+54*j,y=v=>15+(Math.log2(v)+6)*(-12);
  let s=label(252,256,'周波数パラメータ n');
  for(const [e,l] of [[-6,"⁻⁶"],[-10,"⁻¹⁰"],[-14,"⁻¹⁴"],[-18,"⁻¹⁸"],[-22,"⁻²²"]])s+=line(64,y(2**e),442,y(2**e))+label(53,y(2**e)+5,'2'+l,'end');
  for(const j of [0,2,4,6,7])s+=label(x(j),232,data.pulses[j].frequency);
  s+=line(x(i),12,x(i),212,ink,1,'2 3');
  for(const [key,c,d] of [['centre_speed',plus,'none'],['integrated_force_bound',minus,'6 3']]){
    const pts=data.pulses.map((item,j)=>[x(j),y(q(item[key]))]);
    s+=path(pts,c,d)+dot(...pts[i],c);
  }
  el('motion').innerHTML=s;
  rows('dynamic',[['時刻 1 の中心速度 V',p.centre_speed],['外力積分の上限 Bₘₐₓ',p.integrated_force_bound],['応答比の下限 V/Bₘₐₓ',p.ratio_lower]]);
  el('condition').textContent='流体圧力は '+p.fluid_pressure+'。初期のせん断と速度はゼロ、体積力は n ごとに異なります。Bₘₐₓ は各時刻の体積力の絶対値和の空間最大値を時間積分した量の上限です。';
}
function cellTest(){
  const row=data.mixes[el('mix').selectedIndex],bound=q(data.maximum);
  const split=420*q(row.kinetic)/bound;
  const bar=(x,y,w,c)=>`<rect x="${x}" y="${y}" width="${w}" height="25" fill="${c}"/>`;
  el('budget').innerHTML=label(30,24,'誤差の内訳','start')+label(450,24,'上限 '+data.maximum,'end')
    +bar(30,36,420,'#edf2f3')+bar(30,36,split,plus)+bar(30+split,36,420*q(row.strain)/bound,minus)
    +label(30,93,'上限までの差を拡大','start')+bar(30,105,420,'#edf2f3')
    +bar(30,105,420*q(row.gap)/q(data.mixes[0].gap),ink)
    +label(30,154,'0','start')+label(450,154,data.mixes[0].gap,'end');
  rows('balance',[['速度の二乗',row.kinetic],['重み付き二乗誤差',row.cost],['保証上限',data.maximum],['上限との差',row.gap]]);
  el('tight').textContent=row.gap==='0'?'同じ観測値で上限に到達':'上限まで差が残ります';
}
const obs=data.values;
el('observed').textContent='二候補に共通する流体圧力は '+obs.fluid_pressure+'。固体内のコーシー応力は対角成分が ('+obs.solid_cauchy_diagonal.join(', ')+') で、単位参照体積あたりの固体エネルギーは '+obs.solid_energy+' です。';
pick('h',data.steps,1,grid);
pick('d',data.probes,2,probe);
pick('eta',data.noise,3,probe);
pick('n',data.pulses.map(p=>p.frequency),4,motion);
pick('mix',data.mixes.map(r=>r.shear),0,cellTest);
grid();probe();motion();cellTest();
</script>
</html>"""


if __name__ == "__main__":
    print(page())
