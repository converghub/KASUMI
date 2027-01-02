"""Standalone inspection of the affine material record. Display arithmetic only."""

from .driven import encode


def render(record):
    # The complete integer knots and derivative data are in the companion JSON.
    runs = [
        {**run, "knots": [y[:9] + y[18:] for y, _ in run["knots"]]}
        for run in record["runs"]
    ]
    data = encode({**record, "runs": runs}).replace("<", r"\u003c")
    return HTML.replace("__DATA__", data)


HTML = r"""<!doctype html>
<html lang="ja"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>変形と熱の収支 | KASUMI</title>
<style>
*{box-sizing:border-box}body{--ink:#183338;--green:#007768;--line:#cbdad6;--muted:#496268;
 background:#f5f7f4;color:var(--ink);font:15px/1.65 system-ui,sans-serif;margin:0;font-variant-numeric:tabular-nums}
main{max-width:1120px;margin:auto;padding:27px 32px}header,.strip,.choice,.split,.row,.bar{display:flex;align-items:center;justify-content:space-between;gap:12px;flex-wrap:wrap}
header{padding-bottom:18px;border-bottom:2px solid var(--ink)}h1,h2,p{margin:0}
h1{font-size:clamp(23px,3.5vw,34px);font-weight:720;letter-spacing:.02em}h2{font-size:17px}
.kicker{letter-spacing:.14em;font-size:11px;font-weight:750;color:var(--green)}
select{font:inherit;max-width:100%;color:var(--ink);border:1px solid #849c9d;background:white;padding:9px 12px;border-radius:5px}
.strip{margin:16px 0 12px}.strip output{font-size:17px}input{accent-color:var(--green);min-width:0;flex:1;cursor:pointer}
.grid{display:grid;grid-template-columns:1.2fr 1fr;border:1px solid var(--line);background:white}
.figure{padding:17px 20px;background:#e7efec;min-width:0}canvas{width:100%;display:block}
.key{font-size:13px;display:flex;gap:14px;align-items:center}i{display:inline-block;width:11px;height:11px;margin-right:5px}
.side{padding:19px 22px;min-width:0}.choice{margin:6px 0;font-size:13px}
.bar{gap:8px;font-size:14px;margin:9px 0}.bar label{min-width:68px}
.track{flex:1;background:#f2f3ef;height:9px}.track div{height:100%;background:var(--green)}.bar:last-child .track div{background:#ae5036}
.bar small{font-size:11px;display:block;color:#486360}.bar b{font-weight:550;min-width:92px;text-align:right}.row{gap:4px;font-size:14px;margin:5px 0}
hr{border:0;border-top:1px solid var(--line);margin:15px 0}.note{color:var(--muted);font-size:13px}
.metrics{display:grid;grid-template-columns:repeat(3,1fr);background:var(--ink);color:white}
.metrics div{padding:16px 21px}.metrics span{font-size:13px;color:#cbdfda}.metrics b{display:block;font-weight:540;font-size:clamp(16px,2.2vw,24px)}
details{margin-top:15px;border-top:1px solid var(--line);padding:10px 0}summary{cursor:pointer;font-weight:bold}
#limits{max-width:620px;margin-top:14px}footer{padding:8px 0 20px}
@media(max-width:770px){main{padding:16px 12px}.grid{display:block}.metrics{grid-template-columns:1fr}
.metrics div{padding:7px 14px;display:flex;justify-content:space-between;align-items:center;gap:4px;flex-wrap:wrap}
header{gap:8px}.side,.figure{padding:14px}.strip{gap:7px}.strip input{flex-basis:100%;order:3}
.choice input{width:80px}.row{font-size:13px}select{width:100%}}
</style>
<main>
<header><div><div class="kicker">KASUMI　/　3D MATERIAL</div><h1>変形と熱の収支</h1></div>
<select id="case" aria-label="計算条件"></select></header>
<div class="strip"><label for="time">時刻 <output id="at"></output></label>
<input type="range" id="time" min="0" value="64" max="64"><span id="index"></span></div>
<div class="grid"><div class="figure">
<div class="split"><h2>材料断面</h2><div class="key"><span><i style="background:#bedbd5"></i>気体</span><span><i style="background:#4195b5"></i>液体</span><span><i style="background:#dc7748"></i>固体</span></div></div>
<canvas id="scene" width="1100" height="695" aria-label="変形した四面体の切断面と基準形状を重ねた斜投影図"></canvas>
<div class="choice"><label for="cut">断面 Y</label><input type="range" min="0" max="100" value="50" id="cut"><output id="plane"></output></div>
<div class="choice"><label for="angle">視点</label><input type="range" min="-72" max="72" value="28" id="angle"><output id="deg"></output></div>
<div class="row"><span>渦度の Z 成分</span><b id="curl"></b></div><p class="note" id="shape"></p></div>
<div class="side">
<div class="split"><h2>累積加熱</h2><span class="note">無次元量 ± 成分別上限</span></div>
<div id="bars"></div>
<div class="row"><span>5 成分の合計</span><b id="heat"></b></div>
<p id="pairs" class="note"></p>
<hr>
<div class="row"><span>可逆圧縮仕事</span><b id="rev"></b></div>
<div class="row"><span>外部からの供給</span><b id="supply"></b></div>
<hr>
<h2>エネルギー収支の点検</h2>
<div id="books"></div>
<p class="note">差 ＝ 力学エネルギーの変化 ＋ 累積加熱 ＋ 可逆圧縮仕事 − 供給。補助エネルギーは加熱に加えません。区間の単位は 10⁻¹² です。</p>
</div></div>
<div class="metrics">
<div><span>状態全体の共通誤差上限</span><b id="state"></b></div>
<div><span>位置・速度・勾配の誤差上限</span><b id="motion"></b></div>
<div><span>時間区間内の体積比下限</span><b id="volume"></b></div>
</div>
<p class="note" style="margin:10px 0">上限は各表示時刻までの連続時間に適用。体積比と渦度は選択した節点の直前の区間（初期点では最初の区間）で、試行曲線の周囲も含めた評価です。数値は丸めて表示しています。</p>
<details open><summary>計算条件と保証の範囲</summary>
<div id="limits"></div>
<p class="note">全相で一つのアフィン変形を共有し、変形勾配の 9 成分を解きます。M₀ は初期の入口衝撃マッハ数です。5 つの熱経路はあらかじめ観測式で指定しています。入口の圧縮と領域内を伝わる衝撃波は区別が必要です。</p>
</details>
<footer class="note">Lean の certified_box が扱う元の 9 自由度モデルに対し、Python で区間評価した結果です。モデル化誤差や一般の偏微分方程式との差は含みません。描画に使う浮動小数点値は検証に使用していません。</footer>
</main>
<script>
"use strict";
const data=__DATA__;
const $=id=>document.getElementById(id), put=(id,s)=>{$(id).textContent=s};
const ratio=x=>x.split('/').reduce((a,b)=>a/Number(b)), read=x=>Number(ratio(x));
const sum=v=>v.reduce((s,x)=>s+x,0), colors={gas:"#bedbd5",liquid:"#4195b5",solid:"#dc7748"};
const count=x=>x===0?"0":Math.abs(x)<1e-6?x.toExponential(5):x.toFixed(8);
const row=(k,v)=>'<div class="row"><span>'+k+'</span><b>'+v+'</b></div>';
let r,c,mesh;
for(let x of data.runs)$("case").add(new Option(x.name));
function reset(){
 r=data.runs[$("case").selectedIndex];c=r.certificate;
 mesh=data.meshes[r.mesh].map(([a,v])=>[a,v.map(p=>p.map(read))]);
 $("time").max=c.steps;$("time").value=c.steps;
 const props=[["四面体数",mesh.length],["補助係数",c.r],["許容半径",c.radius],
 ["試行曲線の残差上限",c.epsilon/c.scale],["補助応力による上限の加算",c.correction/c.scale],
 ["リプシッツ定数の上限",c.K/c.scale],["切り替わりを含み直接評価した区間数",c.direct_slabs]];
 $("limits").innerHTML=props.map(p=>row(...p)).join("");draw();
}
function draw(){
 const n=+$("time").value, z=r.knots[n].map(x=>x/data.knot_scale),h=z.slice(9,14);
 put("at",Number((read(c.end)*n/c.steps).toPrecision(7)));put("index",n+" / "+c.steps);
 put("heat",count(sum(h)));put("rev",count(z[14]));put("supply",count(z[15]));
 const mx=Math.max(...h,1e-16);
 const names=["抗力","流体","固体","すべり","入口衝撃"], unresolved=c.unresolved[n];
 const exception=unresolved.length===1?"（"+unresolved[0].map(i=>names[i]).join("・")+"は未確定）":"";
 put("pairs","大小を確定できる組は、共通上限で "+(10-c.common_unresolved[n].length)+" 組、成分別で "+(10-unresolved.length)+" / 10 組です。"+exception);
 put("curl","["+c.curl_z[Math.max(0,n-1)].map(v=>v/c.scale).join(", ")+"]");
 $("bars").innerHTML=names.map((k,i)=>
 '<div class="bar"><label>'+k+'</label><div class="track"><div style="width:'+Math.max(0,h[i]/mx*100)+'%"></div></div><b>'+count(h[i])+'<small>± '+c.heat_error[n][i]/c.scale+'</small></b></div>').join("");
 $("books").innerHTML=["元の収支の差","補助エネルギー","補助分を含めた差"].map((k,i)=>row(k,"["+r.balances[n][i].join(", ")+"]")).join("");
 put("state",c.state_error[n]/c.scale);put("motion",c.field_error[n]/c.scale);
 put("volume",c.tube_determinants[Math.max(0,n-1)][0]/c.scale);
 paint(z);
}
function paint(z){
 const g=$("scene").getContext("2d"),pts=mesh.flatMap(x=>x[1]),ys=pts.map(p=>p[1]);
 const low=ys.reduce((a,b)=>Math.min(a,b)),high=ys.reduce((a,b)=>Math.max(a,b)),cut=low+(high-low)*$("cut").value/100;
 put("plane",cut.toFixed(2));put("deg",$("angle").value+"°");
 const a=$("angle").value*Math.PI/180,co=Math.cos(a),si=Math.sin(a);
 const move=p=>[0,3,6].map(i=>sum(p.map((x,j)=>x*z[i+j])));
 const view=([x,y,w])=>[co*x+si*y, .35*(si*x-co*y)-.93675*w];
 const projected=pts.concat(pts.map(move)).map(view);
 const span=i=>projected.map(p=>p[i]).reduce(([a,b],v)=>[Math.min(a,v),Math.max(b,v)],[Infinity,-Infinity]);
 const [x,X]=span(0),[y,Y]=span(1),s=Math.min(955/(X-x),610/(Y-y));
 const map=p=>{let [u,v]=view(p);return [550+s*(u-(x+X)/2),347+s*(v-(y+Y)/2)]};
 g.clearRect(0,0,1100,695);
 function path(ps,stroke,width,fill){
    g.beginPath();ps.forEach(([a,b],i)=>i?g.lineTo(a,b):g.moveTo(a,b));if(ps.length>2)g.closePath();
    if(fill){g.fillStyle=fill;g.fill()}g.strokeStyle=stroke;g.lineWidth=width;g.stroke();
 }
 const cube=r.mesh==="cube"||r.mesh==="skew",box=[];
 for(let i=0;i<8;i++)for(let j of [1,2,4])if(!(i&j))
    box.push([i,i+j].map(n=>[1,2,4].map(k=>(n&k)?1:-1)));
 const edges=points=>points.flatMap((p,i)=>points.slice(i+1).map(q=>[p,q]));
 const wire=cube?box:mesh.flatMap(([k,t])=>edges(t));
 g.setLineDash([10,8]);for(let line of wire)path(line.map(map),cube?"#809693":"#80969344",2);
 g.setLineDash([]);
 for(let line of wire)path(line.map(move).map(map),cube?"#17363e83":"#17363e33",2);
 let seen=0;
 for(let [name,t] of mesh){
   const section=t.filter(p=>p[1]===cut);
   for(let [p,q] of edges(t))if((p[1]-cut)*(q[1]-cut)<0)
      section.push(p.map((v,i)=>v+(q[i]-v)*(cut-p[1])/(q[1]-p[1])));
   if(section.length<3)continue;
   let center=[0,2].map(i=>sum(section.map(p=>p[i]))/section.length);
   const theta=p=>Math.atan2(p[2]-center[1],p[0]-center[0]);
   section.sort((p,q)=>theta(p)-theta(q));seen++;
   path(section.map(move).map(map),"#27556190",1.4,colors[name]);
 }
 put("shape",seen?"破線は初期形状。色面は初期の Y 座標で選んだ断面を追跡しています。":"この位置に面積を持つ断面はありません。");
}
$("case").onchange=reset;for(let id of ["time","cut","angle"])$(id).oninput=draw;
reset();
</script></html>
"""
