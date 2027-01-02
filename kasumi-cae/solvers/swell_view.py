"""Offline interactive view of the sampled nonuniform compression experiment."""

import json
import math
import sys

from .swell_gain import identify

CHANNELS = ("drag", "fluid", "solid", "slip", "shock")


def page(data):
    # Only numbers enter the script from input. Never interpolate JSON text.
    def select(row, keys):
        if any(
            type(row[k]) not in (int, float) or not math.isfinite(row[k]) for k in keys
        ):
            raise ValueError("有限の数値が必要です")
        return {k: row[k] for k in keys}

    plot = select(
        data,
        (
            "time",
            "steps",
            "mach",
            "wind",
            "tailMass",
            "budget",
            "minJ",
            "maxAbsBalance",
        ),
    )
    frames = [
        select(
            frame,
            (
                "time",
                "a",
                "b",
                "h",
                "x",
                "y",
                "c",
                "balance",
                "reading",
                "pressure",
                "shifted",
                "rev",
                "mechanical",
                "input",
                *CHANNELS,
            ),
        )
        for frame in data["frames"]
    ]
    if not (
        len(frames) == 65
        and frames[0]["time"] == 0
        and frames[-1]["time"] == plot["time"]
        and plot["time"] > 0
        and plot["mach"] > 1
        and plot["wind"] == 2 * (plot["mach"] - 1 / plot["mach"]) / 3
        and all(row["time"] == plot["time"] * (i / 64) for i, row in enumerate(frames))
        and plot["tailMass"] > 0
        and plot["budget"] > 0
        and all(abs(row["a"]) < 1 for row in frames)
    ):
        raise ValueError("時刻または変形の範囲が不正です")
    plot["frames"] = frames
    # A matching configuration alone cannot establish the certified endpoint.
    plot["checked"] = (
        plot["mach"] == plot["time"] == 2
        and plot["steps"] == 4096
        and [
            round(frames[-1][k] * 10**6)
            for k in ("a", "b", "h", "x", "y", "c", *CHANNELS)
        ]
        == [-32274, 82874, 103266, 1112, 40965, 63491, 1801, 9473, 3063, 3498, 3617]
    )
    plot["sample"] = identify(["1", "1"], ["1.99", "2.01"])
    return HTML.replace(
        "__PLOT__", json.dumps(plot, separators=(",", ":"), allow_nan=False)
    )


HTML = r"""<!doctype html>
<html lang="ja"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>KASUMI | 局所圧縮と5種類の熱</title>
<style>
*{box-sizing:border-box}body{margin:0;background:#f1f4f2;color:#192f39;font:15px/1.65 -apple-system,BlinkMacSystemFont,"Hiragino Sans",sans-serif;font-variant-numeric:tabular-nums}
main{max-width:1210px;margin:auto;padding:30px 28px 55px}
header,.pair,.tools,.readings,.key{display:flex;align-items:center;justify-content:space-between;gap:12px;flex-wrap:wrap}
h1,h2,p{margin:0}h1{font-size:clamp(21px,3vw,32px);letter-spacing:.03em}h2{font-size:17px}
small,.note{font-size:13px;color:#536972}b{font-weight:650}.label{font-weight:700;letter-spacing:.16em;font-size:11px;color:#006d66}
header{margin-bottom:18px}header aside{text-align:right}
button{border:1px solid #becdcd;background:white;border-radius:6px;padding:7px 12px;color:#194450;font:inherit;cursor:pointer}
button:hover{border-color:#077971}button:focus-visible,input:focus-visible{outline:3px solid #de8735;outline-offset:2px}
#play{background:#006961;color:white;border-color:#006961;min-width:78px}
.grid{display:grid;grid-template-columns:minmax(0,1.25fr) minmax(0,1fr);gap:15px}
article,.tools{background:white;border:1px solid #d4dfdf;border-radius:12px;padding:18px 20px;min-width:0}
article>p{margin-top:7px}.tools{margin-bottom:15px;padding:12px 17px;flex-wrap:nowrap}input{min-width:0;accent-color:#007971;flex:1}
output{font-size:16px;font-weight:660;min-width:90px}canvas{width:100%;display:block}
#tank{aspect-ratio:1.65;cursor:grab;touch-action:pan-y;background:linear-gradient(#f6f9fa,#edf4f6);border-radius:8px;margin:13px 0}
#traces{aspect-ratio:2.5}#front{aspect-ratio:3.4}
.key{justify-content:flex-start;gap:7px 17px;font-size:12px}.key i,td i{display:inline-block;width:10px;height:10px;border-radius:2px;background:var(--c);margin-right:7px}
.readings{margin-top:12px;align-items:flex-start;gap:8px}.readings b{display:block;font:600 20px/1.4 ui-monospace,monospace}
table{width:100%;border-collapse:collapse;font-size:14px}td,th{padding:5px 0;text-align:right;border-bottom:1px solid #e5eaed}th{color:#536972;font-weight:550;font-size:12px}th:first-child,td:first-child{text-align:left}
td:last-child{font-family:ui-monospace,monospace}td:nth-child(2){width:30%;padding:0 10px}.bar{height:6px;background:var(--c);border-radius:2px}
.strip{margin-top:15px}.eq{font-family:ui-monospace,monospace;color:#086c6a}
#bounds{background:#193441;color:white}#bounds small,#bounds .note{color:#c4d4d8}
#bounds .label{color:#7fe1d0}#bounds p{margin:10px 0}.tag{font-size:12px;padding:4px 8px;background:#e2f3ee;color:#00655e;border-radius:4px}
@media(max-width:780px){main{padding:18px 12px}.grid{grid-template-columns:1fr}article{padding:15px}
header aside{text-align:left}#tank{aspect-ratio:1.38}.tools{padding:9px;gap:6px;flex-wrap:wrap}#time{order:4;flex-basis:100%}output{margin-left:auto}
.readings b{font-size:16px}.readings small{font-size:12px}td:nth-child(2){width:23%}#traces{aspect-ratio:2.15}#front{aspect-ratio:2.5}}
</style></head>
<body><main>
<header><div><div class="label">KASUMI　/　MATERIAL LAKE</div><h1>局所圧縮と5種類の熱</h1></div>
<aside><b id="case"></b><br><small>無次元量　·　数値実験　·　RK4</small></aside></header>
<div class="tools"><button id="play">▶ 再生</button><button id="reset">先頭</button>
<input id="time" aria-label="時刻を選択" type="range" min="0" max="64" value="64"><output id="now" for="time"></output></div>
<section class="grid">
<article><div class="pair"><h2>変形する水槽</h2><button id="angle">正面から見る</button></div>
<canvas id="tank" role="img" aria-label="液面と球と圧縮による格子の変化"></canvas>
<div class="key"><span><i style="--c:#168096"></i>気液界面</span><span><i style="--c:#d7833d"></i>弾性球</span><span>破線は初期形状</span></div>
<div class="readings"><span><small>最小体積比 J</small><b id="jac"></b></span><span><small>圧縮係数 a</small><b id="a"></b></span><span><small>せん断係数 b</small><b id="b"></b></span></div>
<p class="note">左右にドラッグして回転。変位は等倍です。横方向は5本の帯を描き、力の計算には全ての帯を含めます。</p></article>
<article><div class="pair"><h2>5種類の累積加熱</h2><span class="tag">計算値</span></div>
<canvas id="traces" aria-label="各加熱量の時間履歴" role="img"></canvas>
<table><thead><tr><th>経路</th><th>相対量</th><th>選択時刻の値</th></tr></thead><tbody id="rows"></tbody></table>
<p class="note">最初の4項は速度の組に割り当てた散逸です。可逆圧縮と符号付き収支残差は別に計上します。</p></article>
</section>
<article class="strip"><h2>エネルギー収支</h2>
<div class="readings" id="energy"></div><p class="note">力学エネルギー変化 ＋ 5項の累積熱 ＋ 可逆圧縮 − 供給仕事 ＝ 収支残差。残差から解の精度は決まりません。</p></article>
<section class="grid strip"><article><div class="pair"><h2>衝撃波を横切るせん断</h2><span class="tag">入口の値を固定した別解</span></div>
<canvas id="front" role="img" aria-label="定速平面衝撃波の上流と下流の接線速度"></canvas>
<div class="readings"><span><small>相対法線マッハ数</small><b id="mach"></b></span><span><small>渦度比</small><b id="gain"></b></span><span><small>衝撃加熱率</small><b id="shock"></b></span></div>
<p class="note" id="gas"></p>
</article><article id="bounds"><div class="label">LEAN　/　連続解の保証</div>
<h2>どこまで確かか</h2>
<p id="limit"></p><p id="endpoint"></p>
<p class="note">平面衝撃波の測定例では、上流の渦度成分がゼロでなく、下流と上流の比が 1.99 〜 2.01 なら、<span id="inverse"></span>。気体は比熱比2、単位上流密度・音速です。</p>
</article></section>
<article id="errors" class="strip" hidden>
<h2>終端データと連続解の差</h2>
<p class="note">時刻2の累積値を小数6桁に丸めたデータを比較しました。証明した上限は大きく、精度の判定には使えません。</p>
<table><thead><tr><th>経路</th><th>丸めた値</th><th>絶対誤差の上限</th></tr></thead><tbody id="radii"></tbody></table>
<p class="note">最初の4項には厳密な線形関係があります。表示の丸めでこの関係が崩れ、少なくとも1項に 1 / 17,500,000 以上の誤差が生じます。実際の物質とモデルの差は含みません。</p>
</article>
<p class="note strip">この計算では、物質座標 X に対する体積比は J = 1 + a X₀ です。水槽全体の体積は一定です。衝撃波の図は定速の平面解で、時間変化する水槽内の波の予測には使えません。</p>
</main>
<script>
"use strict";
const run=__PLOT__,frames=run.frames,$=id=>document.getElementById(id);
const colors=['#086ba6','#ad5429','#347e60','#81589f','#d4475c'],keys=['drag','fluid','solid','slip','shock'],labels=['相間抗力','流体内部','固体内部','界面すべり','衝撃波'];
const numbers=[['mechanical','力学変化'],['heat','5項の累積熱'],['rev','可逆圧縮'],['input','供給仕事'],['balance','収支残差']];
const maxHeat=Math.max(1e-20,...frames.flatMap(r=>keys.map(k=>r[k])));
let yaw=-0.51,elev=.30,grab=null,timer=null;
function canvas(id){
 const e=$(id),r=e.getBoundingClientRect(),s=Math.min(3,devicePixelRatio||1);
 e.width=Math.round(r.width*s);e.height=Math.round(r.height*s);
 const g=e.getContext('2d');g.scale(s,s);g.lineJoin='round';g.font='12px sans-serif';
 return [g,r.width,r.height];
}
function line(g,ps,color,width=1,fill){
 g.beginPath();for(const [x,y] of ps)g.lineTo(x,y);g.strokeStyle=color;g.lineWidth=width;
 if(fill){g.closePath();g.fillStyle=fill;g.fill()}g.stroke();
}
function sample(n,fn){return Array.from({length:n+1},(_,i)=>fn(i/n))}
function ribbon(x){
 if(x<=0)return 0;
 for(let n=0;n<5;n++){
   const u=2-Math.abs(8*(x*2**(n+1)-1));
   if(u>0)return 2**(-n*(n+2))*(u>=1?1:1/(1+Math.exp(1/u-1/(1-u))));
 }
 return 0;
}
function lake(r){
 const [g,w,h]=canvas("tank"),C=Math.cos(yaw),S=Math.sin(yaw),A=Math.cos(elev),B=Math.sin(elev);
 const size=Math.min(w/3.45,h/(2.5+2.8*B+2*Math.abs(r.b)));
 function map(x,y,z,initial=false){
  if(!initial){z+=r.h*ribbon(x)/Math.sqrt(run.tailMass);y+=r.b*(1+x*x);x+=r.a*x*x/2}
  const depth=-S*x+C*z;
  return [w/2+size*(C*x+S*z),h/2+size*(-A*y+B*depth+r.b),B*y+A*depth];
 }
 function edge(y,z,init=false){return sample(256,t=>map(2*t-1,y,z,init))}
 g.setLineDash([4,4]);
 for(let y of [-1,0,1])for(let z of [-1,1])line(g,edge(y,z,true),'#9fb1be',.85);
 g.setLineDash([]);
 for(let x of [-1,1])for(let z of [-1,1]){
  line(g,[map(x,-1,z),map(x,1,z)],'#8faab5',1);
  line(g,[map(x,1,z),map(x,1,-z)],'#9eb5be',.6);
  line(g,[map(x,-1,z),map(x,-1,-z)],'#8ba8b5',.7);
 }
 for(let y of [-1,1])for(let z of [-1,1])line(g,edge(y,z),'#809ca8');
 for(let z of [-1,1])line(g,[...edge(-1,z),...edge(0,z).reverse()],'#80a7b5',.7,'#4287b411');
 const ball=[],p=(i,j)=>{const u=i*Math.PI/10,v=j*Math.PI/16;return map(-.5+.25*Math.cos(u)*Math.sin(v),-.5+.25*Math.cos(v),.25*Math.sin(u)*Math.sin(v))};
 for(let i=0;i<20;i++)for(let j=0;j<16;j++){
   const ps=[p(i,j),p(i+1,j),p(i+1,j+1),p(i,j+1)];
   ball.push([ps.reduce((a,b)=>a+b[2],0),ps,50+16*Math.cos(j*Math.PI/16)-9*Math.sin(i*Math.PI/10)])
 }
 for(let [,ps,l] of ball.sort((a,b)=>a[0]-b[0]))line(g,ps,'#a86a39',.48,'hsl(27 73% '+l+'%)');
 line(g,[...edge(0,-1),...edge(0,1).reverse()],'#006377',1,'#63b5c76b');
 for(let i=0;i<=12;i++){
  let t=i/6-1;line(g,edge(0,t),'#168096',.72);
  line(g,[map(t,0,-1),map(t,0,1)],'#168096',.7);
  line(g,[map(t,0,1),map(t,-1,1)],'#6491a570',.6);
 }
}
function chart(i){
 const [g,w,h]=canvas('traces'),x=t=>56+(w-67)*t/64,y=v=>h-25-(h-47)*v/maxHeat;
 g.fillStyle='#526975';g.textAlign='right';
 for(let r of [0,.5,1]){
   line(g,[[53,y(maxHeat*r)],[w-11,y(maxHeat*r)]],'#d9e0e3');
   g.fillText((maxHeat*r).toPrecision(2),49,y(maxHeat*r)+4)
 }
 g.textAlign='center';
 for(let t of [0,16,32,48,64])g.fillText(String(+frames[t].time.toPrecision(3)),x(t),h-6);
 line(g,[[x(i),12],[x(i),h-22]],'#18344280');
 keys.forEach((k,j)=>{
   line(g,frames.map((r,t)=>[x(t),y(r[k])]),colors[j],2.15);
   g.fillStyle=colors[j];g.beginPath();g.arc(x(i),y(frames[i][k]),3.25,0,2*Math.PI);g.fill()
 })
}
function gas(r){
 const [g,w,h]=canvas('front'),rel=run.wind-r.reading;
 const m=(3*rel+Math.sqrt(9*rel*rel+16))/4,k=3*m*m/(m*m+2);
 const open=rel>0,shock=r.pressure*Math.max(rel,0)*(k-1)/4;
 $('mach').textContent=open?m.toFixed(5):'—';$('gain').textContent=open?k.toFixed(5):'—';$('shock').textContent=shock.toExponential(3);
 $('gas').textContent=open?'線は接線速度です。波面での傾きが渦度成分に対応します。気体側の時刻と奥行きをゼロに固定し、同じせん断分布を両側から評価しています。':'圧縮が止まっているため、この時刻の衝撃波解は表示しません。';
 if(!open)return;
 g.fillStyle='#f0f6f5';g.fillRect(0,8,w/2,h-16);g.fillStyle='#fff4e8';g.fillRect(w/2,8,w/2,h-16);
 g.fillStyle='#395767';g.fillText('上流',10,27);g.fillText('下流',w-38,27);
 g.textAlign='center';g.fillText('波面',w/2,21);line(g,[[w/2,28],[w/2,h-9]],'#58737c');
 line(g,[[0,h/2],[w,h/2]],'#9ab3bd');
 for(let u of [-1,1])line(g,sample(200,t=>{
    const z=t*1.5*(u<0?-1:k);
    return [w/2*(1+u*t),h*(.5-.30*Math.sin(Math.PI*z)*Math.exp(-.7*z*z))]
 }),u<0?'#08746e':'#bd5c20',2.5)
}
function display(){
 const i=+$('time').value,r=frames[i];
 $('now').textContent='t = '+r.time.toFixed(4);
 for(let k of ['a','b'])$(k).textContent=r[k].toFixed(6);
 $('jac').textContent=(1-Math.abs(r.a)).toFixed(6);
 $('rows').innerHTML=keys.map((k,j)=>'<tr style="--c:'+colors[j]+'"><td><i></i>'+labels[j]+'</td><td><div class="bar" style="width:'+100*r[k]/maxHeat+'%"></div></td><td>'+r[k].toExponential(4)+'</td></tr>').join('');
 $('energy').innerHTML=numbers.map(([key,name])=>{
  let v=key==='heat'?keys.reduce((a,b)=>a+r[b],0):r[key];
  return '<span><small>'+name+'</small><b>'+(key==='balance'?v.toExponential(3):v.toFixed(6))+'</b></span>'
 }).join('');
 lake(r);chart(i);gas(r);
}
function stop(){clearInterval(timer);timer=null;$('play').textContent='▶ 再生'}
$('play').onclick=()=>{
 if(timer!==null){stop();return}
 if(+$('time').value===64)$('time').value=0;
 display();$('play').textContent='Ⅱ 停止';
 timer=setInterval(()=>{const i=+$('time').value+1;$('time').value=i;display();if(i>=64)stop()},105)
};
$('reset').onclick=()=>{stop();$('time').value=0;display()};
$('time').oninput=()=>{stop();display()};
$('angle').onclick=()=>{
 if(elev){yaw=0;elev=0;$('angle').textContent='立体に戻す'}
 else{yaw=-.51;elev=.30;$('angle').textContent='正面から見る'}
 display()
};
const el=$('tank');
el.onpointerdown=e=>{grab=[e.clientX,yaw];el.setPointerCapture(e.pointerId)};
el.onpointermove=e=>{if(!grab)return;yaw=grab[1]+(e.clientX-grab[0])*.009;elev=.30;$('angle').textContent='正面から見る';lake(frames[+$('time').value])};
el.onlostpointercapture=()=>{grab=null};
$('case').textContent='初期マッハ '+run.mach+'　/　'+run.steps.toLocaleString('ja-JP')+' 段';
$('inverse').textContent='相対法線マッハ数は '+run.sample.mach.join(' 〜 ')+'、衝撃加熱率は '+run.sample.shock.join(' 〜 ');
const floor=Math.max(1-Math.sqrt(3)*run.wind/4,Math.exp((-8-run.budget)/4));
$('limit').textContent=(run.mach===2?'全時刻の体積比の下限は 0.566987':'全時刻の体積比の下限の概算は '+(floor>0.000001?floor.toFixed(6):'正（対数評価）'))+'。数値計算の全段で観測した最小値は '+run.minJ.toFixed(6)+' です。';
$('endpoint').textContent=run.checked?'規定の計算で時刻2の係数を小数6桁に丸めた場の誤差上限は、変位 3.939、速度 1.958。普通質量で重み付けした L² ノルムで、描画の誤差は含みません。':'終端誤差を直接検査したのは、初期マッハ2、4,096段、時刻2の規定例だけです。';
if(run.checked){
 const upper=[.221172,.267555,.172613,.320827,.246383];
 $('errors').hidden=false;
 $('radii').innerHTML=keys.map((k,j)=>'<tr><td>'+labels[j]+'</td><td>'+frames[64][k].toFixed(6)+'</td><td>'+upper[j].toFixed(6)+'</td></tr>').join('');
}
window.addEventListener('resize',display);display();
</script></body></html>"""

if __name__ == "__main__":
    print(page(json.load(sys.stdin)))
