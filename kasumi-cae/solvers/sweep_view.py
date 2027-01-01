"""Offline, self-contained tetrahedral diagnostics for the coupled sweep.

The positions, phase labels and measurements come from the run. Only the
screen projection and mesh visibility are computed in the browser.
"""

import json


def page(data: dict) -> str:
    """Render a standalone page. Keep record contents out of executable code."""
    payload = json.dumps(
        data, ensure_ascii=True, allow_nan=False, separators=(",", ":"), sort_keys=True
    )
    # A script element's raw text can be ended even inside JSON string tokens.
    payload = (
        payload.replace("<", "\\u003c").replace(">", "\\u003e").replace("&", "\\u0026")
    )
    return HTML.replace("@@RECORD@@", payload)


HTML = """<!doctype html>
<html lang="ja">
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="color-scheme" content="light">
<title>三相の動きと五つの発熱 | KASUMI</title>
<style>
:root{--ink:#102f3c;--sea:#006f71;--rule:#cbd9d8;--pale:#e2f1ef}
*{box-sizing:border-box}
body{margin:0;background:#f5f6f2;color:var(--ink);font:15px/1.65 system-ui,sans-serif;font-variant-numeric:tabular-nums}
main{max-width:1270px;margin:auto;padding:30px 28px 36px}
header,.row,.tools,.labels,.time,dl>div{display:flex;gap:10px;align-items:center;flex-wrap:wrap}
header,.row,dl>div{justify-content:space-between}
header{border-top:2px solid var(--sea);padding-top:12px;font-size:13px}
.brand{font-weight:790;color:var(--sea);letter-spacing:.12em}
h1,h2,p,dl,dd,figure{margin:0}
h1{font-size:clamp(23px,3.3vw,35px);line-height:1.4;letter-spacing:.02em;margin:14px 0 6px}
h2{font-size:18px}
p,.note{color:#46616b;font-size:14px;text-wrap:pretty}
.layout{display:grid;grid-template-columns:minmax(0,1.9fr) minmax(330px,1fr);gap:24px;margin-top:18px;align-items:start}
figure,aside{min-width:0}
.controls{background:#fff;border:1px solid var(--rule)}
.tools,.time{padding:10px 14px;gap:8px;font-size:13px}
.tools label{font-weight:650}
button,select{background:white;color:inherit;border:1px solid #a9bfbd;border-radius:5px;padding:7px 10px;font:inherit;cursor:pointer}
button:hover,select:hover{background:var(--pale)}
button:focus-visible,select:focus-visible,input:focus-visible,canvas:focus-visible{outline:3px solid #f48e35;outline-offset:2px}
input,select{max-width:100%;accent-color:var(--sea)}
button:disabled{opacity:.55;cursor:default}
#play{background:var(--sea);color:white;border-color:var(--sea);min-width:68px;font-weight:660}
.tools label+select{margin-right:auto}
canvas{display:block;width:100%;height:clamp(270px,35vw,440px);touch-action:none;cursor:grab;background:#0b2436}
canvas:active{cursor:grabbing}
.legend{background:#0b2436;color:#d9e8ef;padding:4px 14px 10px;font-size:12px;line-height:1.6}
.labels{gap:7px 13px}
.labels span:before{content:"";display:inline-block;width:9px;height:9px;background:var(--dot);margin-right:5px;border-radius:2px}
.ramp{height:9px;flex:1;min-width:54px;border-radius:3px}
[hidden]{display:none!important}
#read{padding:6px 14px;background:#e7efef;min-height:2.7em;font-size:13px}
.sliders{display:grid;grid-template-columns:1fr 1fr;gap:16px;padding:11px 14px;border-bottom:1px solid var(--rule);font-size:13px}
.sliders input{display:block;width:100%}
.time input{min-width:60px;flex:1;width:90px}
#clock{font-size:15px;font-weight:730}
figcaption{font-size:13px;color:#46616b;margin-top:10px}
aside{display:grid;gap:20px}
section{border-top:2px solid var(--sea);padding:9px 0 0}
.total{font-weight:730;font-size:19px;color:var(--sea)}
.channels{display:grid;margin:10px 0;gap:5px}
.channels button{display:grid;grid-template-columns:auto 1fr;row-gap:6px;align-items:center;border-color:transparent;background:transparent;border-radius:4px;padding:5px 8px;font-size:14px;text-align:left}
.channels button:hover{border-color:var(--sea)}
.channels button[aria-pressed=true]{background:var(--pale);border-color:#81b6af}
.channels strong{text-align:right;font-weight:680}
.track{grid-column:1/-1;background:#dde4df;border-radius:4px;overflow:hidden}
.track i{display:block;height:5px;background:var(--sea)}
dl>div{border-bottom:1px solid var(--rule);padding:5px 0;font-size:14px}
dd{font-weight:690}
.note{font-size:13px}
section p{margin-top:8px}
.recap{display:grid;grid-template-columns:repeat(4,1fr);gap:4px 18px;margin-top:15px}
.recap>div{border-top:1px solid var(--rule);padding:8px 0}
.recap span{font-size:13px;color:#46616b}
.recap strong{display:block;font-size:20px;line-height:1.4}
#comparison,#refinement{margin-top:24px}#comparison select{margin-top:6px}
footer{border-top:1px solid #90aba7;margin-top:23px;padding-top:14px}
@media(max-width:900px){main{padding:16px}.layout{grid-template-columns:1fr;gap:20px}
aside{grid-template-columns:1fr 1fr}canvas{height:clamp(260px,58vw,425px)}}
@media(max-width:620px){aside{grid-template-columns:1fr}.recap{grid-template-columns:1fr 1fr}
.recap strong{font-size:18px}.tools,.time{padding:8px;gap:6px}
.sliders{padding:9px;gap:12px}.time input{min-width:80px}.tools select{padding:7px 3px}
#clock{min-width:64px;font-size:13px}#count{font-size:12px}#play{padding:7px;min-width:52px}
header{gap:3px}#field{max-width:calc(100% - 40px)}}
</style>
<main>
<header><span class="brand">KASUMI　/　連成力学</span><span id="mesh"></span></header>
<h1>三相の動きと五つの発熱</h1>
<p>入口で圧縮を受ける気体、自由水面、変形する固体を同じ時刻で追います。熱を選ぶと、発熱量を端点から対象材料の隣接要素へ等分した分布を表示します。</p>
<noscript>図の操作には JavaScript を有効にしてください。</noscript>
<div class="layout">
<figure>
<div class="controls">
<div class="tools">
<label for="field">表示</label>
<select id="field">
<option>三相と速度</option><option>渦度の大きさ</option><option>体積比 J</option>
<option>衝撃による発熱</option><option>気液抵抗による発熱</option><option>流体内部の発熱</option>
<option>固体内部の発熱</option><option>固体界面の発熱</option>
</select>
<button id="front">正面</button><button id="reset">斜め</button>
<label><input id="edges" type="checkbox" checked>格子</label>
<label id="pointChoice" hidden><input id="points" type="checkbox">要素中心</label>
</div>
<canvas id="scene" tabindex="0" aria-label="三次元水槽。ドラッグまたは矢印キーで回転します。"></canvas>
<div class="legend">
<div id="phases" class="labels">
<span style="--dot:#9ec4df">気体</span><span style="--dot:#25c5d2">液体</span>
<span style="--dot:#ffae57">固体</span><span style="--dot:#f87e8b">圧縮中の入口</span>
<span style="--dot:#e7faf7">節点の速度</span>
</div>
<div id="range" class="labels" hidden><b id="low"></b><i id="scale" class="ramp"></i><b id="high"></b><span id="unit"></span></div>
</div>
<div id="read"></div>
<div class="sliders">
<label><span class="row">手前を除く断面<output id="sliceValue"></output></span>
<input type="range" id="slice" min="1" step="1" aria-label="表示する奥行き"></label>
<label><span class="row">変位倍率<output id="gainValue"></output></span>
<input type="range" id="gain" min="1" max="50" step="1" value="1" aria-label="変位倍率"></label>
</div>
<div class="time">
<button id="play">再生</button>
<input type="range" min="0" id="time" step="1" aria-label="記録の時刻">
<span id="count"></span><output id="clock"></output>
</div>
</div>
<figcaption>ドラッグか矢印キーで回転し、変形前の z 座標で奥行きを選びます。変位倍率は形状のみに適用し、矢印の長さは全時刻の最大速度を基準にしています。渦度・体積比・発熱の表示では「要素中心」を選ぶと内部の四面体も点で確認できます。集計値は常に全領域が対象です。</figcaption>
<div class="recap">
<div><span>入口の圧縮波マッハ数 最大</span><strong id="mach"></strong></div>
<div><span>気相の渦度 最大</span><strong id="vortex"></strong></div>
<div><span>水面の鉛直変位 最大絶対値</span><strong id="surface"></strong></div>
<div><span>体積比 J 最小</span><strong id="volume"></strong></div>
</div>
</figure>
<aside>
<section>
<div class="row"><h2>累積発熱</h2><span class="total" id="total"></span></div>
<div id="channels" class="channels"></div>
<p class="note">棒の長さは全時刻・全項目の最大値に対する比率です。気液と固体の界面抵抗には、面を挟む近傍の接線速度差を使います。</p>
</section>
<section>
<h2>エネルギー収支と誤差</h2>
<dl>
<div><dt>累積供給</dt><dd id="supply"></dd></div>
<div><dt>力学エネルギーの増分</dt><dd id="change"></dd></div>
<div><dt>可逆圧縮の累積</dt><dd id="rev"></dd></div>
<div><dt>収支残差の絶対値上限</dt><dd id="closure"></dd></div>
<div><dt>試行時の残差仕事の上限</dt><dd id="defect"></dd></div>
<div><dt>変位勾配の最大行和の上限</dt><dd id="row"></dd></div>
<div><dt>速度成分の最大誤差上限</dt><dd id="error"></dd></div>
</dl>
<p class="note">供給から力学エネルギーの増分、可逆圧縮、五つの熱を引いた区間はゼロを含みます。各節点の試行時に生じる残差仕事の絶対値を別に合計しました。最大行和が1未満なら、この時刻まで材料の重なりを排除できます。</p>
</section>
</aside>
</div>
<section hidden id="comparison">
<h2>一つの条件を外すと、どこまで変わるか</h2>
<div class="row"><p>最終時刻に観測した差の絶対値の下限です。見たい量を選んでください。</p>
<select id="observable" aria-label="比較する量"></select></div>
<div class="recap" id="comparisons"></div>
<p class="note">同じ格子点同士を比較し、区間が最も離れた点を掲載しています。各相の速度は他の相と共有しない節点で測り、熱は全体で比較します。0は差を確認できない場合、横線は該当点がない場合です。熱の総量は全域の減衰に直ちに作用します。</p>
</section>
<section hidden id="refinement">
<h2>時間刻みを半分にしたときの差</h2>
<div class="recap" id="differences"></div>
<p class="note">同じ終時刻で成分ごとの絶対差をとり、その最大値を表示します。これは時間刻みへの感度です。連続体の解に対する誤差上限は得られていません。</p>
</section>
<footer>
<p>圧縮波は移動する入口との相対速度から局所的に計算します。水槽内部を伝わる衝撃面、界面の分裂・合体は追跡しません。速度誤差の対象は同じ格子・手順の厳密な離散解と内部の112ビット小数の区間中心の差です。表示の丸めや空間・時間の離散化誤差は含みません。すべて無次元で、上限は切り上げ、差の下限は切り下げ、その他は丸めて表示しています。</p>
</footer>
</main>
<script type="application/json" id="records">@@RECORD@@</script>
<script>
"use strict";
const $=id=>document.getElementById(id);
const data=JSON.parse($('records').textContent);
const {n,nodes,tets,phase,ports,surface,frames}=data;
const canvas=$('scene'),ctx=canvas.getContext('2d');
const names=['衝撃','気液抵抗','流体内部','固体内部','固体界面の接線抵抗'];
const channel=names.map((name,i)=>{
  const row=document.createElement('button'),title=document.createElement('span');
  title.textContent=name;
  const val=document.createElement('strong'),track=document.createElement('span'),bar=document.createElement('i');
  track.className='track';track.append(bar);
  row.append(title,val,track);$('channels').append(row);
  row.onclick=()=>{$('field').selectedIndex=field()===i+3?0:i+3;changeView()};
  return {row,val,bar};
});
const maxOf=(arr,f)=>arr.reduce((m,v,i)=>Math.max(m,f(v,i)),0);
const field=()=>$('field').selectedIndex,frame=()=>frames[+$('time').value];
const fmt=x=>x===0?'0':Math.abs(x)<.001||Math.abs(x)>=1e4?x.toExponential(4):Number(x.toPrecision(6)).toString();
const fmtJ=x=>x!==1&&fmt(x)==='1'?'1'+(x<1?'−':'+')+fmt(Math.abs(x-1)):fmt(x);
const set=(id,v)=>{$(id).textContent=v};
function card(id,label,value){
  const d=document.createElement('div'),l=document.createElement('span'),v=document.createElement('strong');
  l.textContent=label;v.textContent=value==null?'—':typeof value==='string'?value:fmt(value);
  d.append(l,v);$(id).append(d);
}
if(data.gaps){
  $('comparison').hidden=false;
  const target=$('observable');
  ['気体の速度','水の速度','固体の速度','水面の鉛直変位','入口の圧縮波マッハ数',...names.map(s=>s+'の熱')].forEach(label=>target.add(new Option(label)));
  target.selectedIndex=3;
  target.onchange=()=>{
    $('comparisons').replaceChildren();
    for(const [key,title] of [['no_shear','せん断剛性なし'],['no_swirl','初期渦なし'],['no_feedback','発熱による減衰変化なし'],['stationary_inlet','入射速度ゼロ']])
      card('comparisons',title,data.gaps[key][target.selectedIndex]);
  };
  target.onchange();
}
if(data.difference){
  $('refinement').hidden=false;
  for(const [key,title] of [['q','変位'],['v','速度'],['J','体積比 J'],['heat','累積発熱']])
    card('differences',title,data.difference[key]);
}
const phases=['','気体','液体','固体'];
const value=(f,i,j)=>j===1?f.curl[i]:j===2?f.J[i]-1:f.heat[j-3][i];
const vmax=maxOf(frames,f=>maxOf(f.v,v=>Math.hypot(...v)));
const hmax=maxOf(frames,f=>maxOf(f.summary.heat,h=>h));
const limits=[0,...Array.from({length:7},(_,j)=>maxOf(frames,f=>maxOf(tets,(_,i)=>Math.abs(value(f,i,j+1)))))];
const maxGain=maxOf(frames,f=>maxOf(f.x,(v,i)=>Math.hypot(...v.map((x,j)=>x-nodes[i][j]))));
$('gain').max=Math.max(1,Math.min(1000,Math.floor(.6/(maxGain || 1))));
$('time').max=frames.length-1;$('time').value=frames.length-1;
$('slice').max=n;$('slice').value=n;
$('play').disabled=frames.length<2;
set('mesh',nodes.length.toLocaleString('ja-JP')+' 節点　·　'+tets.length.toLocaleString('ja-JP')+' 四面体');
let yaw=-.50,pitch=.36,faces=[],visible=[],cells=[],pick=[],cursor=null,drag=null,anim=0,drawPending=false;
const points=()=>field()>0&&$('points').checked;
function geometry(){
  // A face occurs twice in the interior. Keep a single material boundary.
  const end=+$('slice').value/n,mat=field()===0,seen=new Map(),ids=new Set();
  faces=[];cells=[];
  tets.forEach((tet,i)=>{
    if(tet.some(v=>nodes[v][2]>end+1e-10))return;
    if(points()){cells.push(i);return}
    for(const v of tet)ids.add(v);
    for(let b=0;b<4;b++){
      const vs=tet.filter((_,j)=>j!==b),key=vs.slice().sort((x,y)=>x-y).join(',');
      const old=seen.get(key);
      if(old===undefined)seen.set(key,{vs,i});
      else {
        seen.delete(key);
        if(mat && phase[old.i]!==phase[i])
          faces.push({vs,i:phase[i]>phase[old.i]?i:old.i,inside:true});
      }
    }
  });
  for(const face of seen.values())faces.push(face);
  visible=[...ids];
}
const hot=['#224e70','#16779b','#16b9a8','#f5e487','#f88438'];
const volume=['#f88270','#a66583','#394e70','#188c99','#83ebd8'];
function color(q,j){
  const grad=j===2?volume:hot;
  let u=limits[j]===0?0:q/limits[j];
  u=j===2?(1+u)/2:Math.sqrt(Math.max(u,0));
  const v=Math.min(4,Math.max(0,u*4)),idx=Math.min(3,Math.floor(v)),w=v-idx;
  const rgb=[1,3,5].map(p=>Math.round((1-w)*parseInt(grad[idx].slice(p,p+2),16)+w*parseInt(grad[idx+1].slice(p,p+2),16)));
  return 'rgb('+rgb.join(',')+')';
}
function label(txt,x,y,c='#b0cbd5',align='left'){
  ctx.textAlign=align;ctx.fillStyle=c;ctx.fillText(txt,x,y);
}
function line(a,b,c,w=1){
  ctx.beginPath();ctx.moveTo(a[0],a[1]);ctx.lineTo(b[0],b[1]);
  ctx.strokeStyle=c;ctx.lineWidth=w;ctx.stroke();
}
function dot(p,r,c){
  ctx.beginPath();ctx.arc(p[0],p[1],r,0,Math.PI*2);ctx.fillStyle=c;ctx.fill();
}
function centers(f,mode,pts,factor){
  // Each tetrahedron contributes, including those with no face on a z plane.
  pick=cells.map(i=>{
    const p=[0,0,0];
    for(const a of tets[i])for(let k=0;k<3;k++)p[k]+=pts[a][k]/4;
    return {p,i,q:value(f,i,mode)};
  }).sort((a,b)=>Number(a.q!==0)-Number(b.q!==0)||a.p[2]-b.p[2]);
  const radius=Math.min(6,Math.max(2.2,.085*factor/n));
  for(const {p,q} of pick){
    if(q===0){dot(p,1,'#a0bbc966');continue}
    dot(p,radius+.65,'#07131dcc');dot(p,radius,color(q,mode));
  }
}
function fit(){
  drawPending=false;
  const W=canvas.clientWidth,H=canvas.clientHeight,dpr=Math.min(2,window.devicePixelRatio||1);
  const pw=Math.round(dpr*W),ph=Math.round(dpr*H);
  if(canvas.width!==pw||canvas.height!==ph){canvas.width=pw;canvas.height=ph}
  ctx.setTransform(dpr,0,0,dpr,0,0);
  ctx.clearRect(0,0,W,H);ctx.font='12px system-ui';ctx.lineJoin='round';
  const f=frame(),mode=field(),g=+$('gain').value;
  const c=Math.cos(yaw),s=Math.sin(yaw),u=Math.cos(pitch),v=Math.sin(pitch);
  const margin=2*g*maxGain;
  const factor=Math.min((W-36)/(2*Math.abs(c)+Math.abs(s)+margin),
                        (H-80)/(u+Math.abs(v)*(2*Math.abs(s)+Math.abs(c))+margin));
  function rotate(x,y,z){
    const b=x*s+z*c;
    return [c*x-s*z,v*b-u*y,u*b+v*y];
  }
  function project(p){
    const [a,b,d]=rotate(p[0]-1,p[1]-.5,p[2]-.5);
    return [W/2+a*factor,H/2+b*factor,d];
  }
  const pts=f.x.map((r,i)=>project(r.map((x,j)=>x+(g-1)*(x-nodes[i][j]))));
  const box=Array.from({length:8},(_,i)=>project([2*(i&1),(i>>1)&1,(i>>2)&1]));
  box.forEach((p,i)=>{for(const k of [1,2,4])if(!(i&k))line(p,box[i+k],'#54819a',.85)});
  const order=faces.map(({vs,i,inside})=>{
    const ps=vs.map(a=>pts[a]);
    return {ps,i,inside,d:ps[0][2]+ps[1][2]+ps[2][2]};
  }).sort((a,b)=>a.d-b.d);
  const mesh=$('edges').checked;
  for(const {ps:[a,b,z],i,inside} of order){
    const k=phase[i];
    ctx.beginPath();ctx.moveTo(a[0],a[1]);ctx.lineTo(b[0],b[1]);ctx.lineTo(z[0],z[1]);ctx.closePath();
    if(!mode){
      const area=Math.abs((b[0]-a[0])*(z[1]-a[1])-(z[0]-a[0])*(b[1]-a[1]));
      const side=Math.min(1,area*(n/factor)**2);
      ctx.fillStyle=k===3?'hsl(31 95% '+(47+20*side)+'%)':
        k===2?(inside?'#2cd7ce9a':'#19bde232'):'#8ebede09';
      if(mesh){ctx.strokeStyle=k===3?'#7249249c':k===2?'#87fff969':'#b7d9e435';ctx.lineWidth=.65}
    }else {
      ctx.fillStyle=color(value(f,i,mode),mode);
      ctx.strokeStyle=mesh?'#c3edff6b':ctx.fillStyle;
      ctx.lineWidth=mesh ? .65 : 1;
    }
    ctx.fill();
    if(mode||mesh)ctx.stroke();
  }
  if(!mode){
    for(const i of ports){
      if(nodes[i][2]*n>+$('slice').value+1e-8)continue;
      dot(pts[i],f.mach[i]>0?3.2:1.5,f.mach[i]>0?'#fc7c8a':'#aac4d5');
    }
    if(vmax>0)for(const i of visible){
      const [dx,dy]=rotate(...f.v[i]),m=Math.hypot(dx,dy);
      const len=.82*factor*m/(vmax*n);
      if(len<1.5)continue;
      const p=pts[i],vx=dx/m,vy=dy/m,q=[p[0]+vx*len,p[1]+vy*len],r=Math.min(4,.4*len);
      line(p,q,'#103b4e',3);line(p,q,'#f5ffff',1.35);
      for(const sign of [-1,1])line(q,[q[0]-r*(vx+.65*sign*vy),q[1]-r*(vy-.65*sign*vx)],'#f5ffff',1.25);
    }
  }
  if(points())centers(f,mode,pts,factor);
  else pick=mode?order:order.filter(p=>phase[p.i]!==1);
  probe();
  label('z ≤ '+fmt(+$('slice').value/n)+'   /   変位 ×'+g,12,21);
  label(mode===0?'三相と速度':$('field').selectedOptions[0].textContent,W-12,21,'#bddee3','right');
  for(const [dir,axis,col] of [[[1,0,0],'x','#ffad74'],[[0,1,0],'y','#93efe3'],[[0,0,1],'z','#98c7ff']]){
    const [a,b]=rotate(...dir),p=[34,H-34];
    line(p,[34+a*17,H-34+b*17],col,1.6);
    label(axis,34+a*24,H-30+b*24,col,'center');
  }
}
function probe(){
  let record=null;
  if(cursor){
    for(let k=pick.length-1;k>=0;k--){
      const {ps,p,i,q}=pick[k];
      if(p){
        if(Math.hypot(p[0]-cursor[0],p[1]-cursor[1])>(q===0?2:6))continue;
      }else{
        const [a,b,c]=ps;
        const orient=(r,q)=>(q[0]-r[0])*(cursor[1]-r[1])-(q[1]-r[1])*(cursor[0]-r[0]);
        const l=orient(a,b),r=orient(b,c),s=orient(c,a);
        if(Math.abs(l+r+s)<1e-6||Math.min(l,r,s)<0&&Math.max(l,r,s)>0)continue;
      }
      const f=frame(),j=field();
      record=phases[phase[i]]+'　要素 '+(i+1)+'　J '+fmtJ(f.J[i])+'　渦度 '+fmt(f.curl[i]);
      if(j>=3)record+='　累積熱 '+fmt(f.heat[j-3][i]);
      break;
    }
  }
  set('read',record||(points()?'点':'面')+'にカーソルを合わせるか、タップして要素の値を確認');
}
function draw(){
  if(!drawPending){drawPending=true;requestAnimationFrame(fit)}
}
function refresh(){
  const f=frame(),j=field(),h=f.summary,idx=+$('time').value;
  set('count',idx+' / '+(frames.length-1));set('clock','t = '+fmt(f.t));
  set('sliceValue','z ≤ '+fmt(+$('slice').value/n));set('gainValue','×'+$('gain').value);
  set('mach',ports.some(i=>f.mach[i]===null)?'判定保留':maxOf(ports,i=>f.mach[i])>0?fmt(maxOf(ports,i=>f.mach[i])):'圧縮なし');
  set('surface',fmt(maxOf(surface,i=>Math.abs(f.x[i][1]-nodes[i][1]))));
  set('vortex',fmt(maxOf(f.curl,(w,i)=>phase[i]===1?w:0)));
  set('volume',fmtJ(f.J.reduce((a,b)=>Math.min(a,b),Infinity)));
  set('total',fmt(h.heat.reduce((a,b)=>a+b,0)));
  set('supply',fmt(h.input));set('change',fmt(h.energy-frames[0].summary.energy));
  set('rev',fmt(h.rev));
  // Preserve both recorded bounds, including digits a rounded label could drop.
  for(const k of ['defect','error','closure','row'])set(k,String(h[k]??'—'));
  channel.forEach(({row,val,bar},i)=>{
    row.setAttribute('aria-pressed',j===i+3?'true':'false');
    val.textContent=fmt(h.heat[i]);bar.style.width=100*h.heat[i]/(hmax||1)+'%';
  });
  $('phases').hidden=!!j;$('range').hidden=!j;
  $('pointChoice').hidden=!j;$('edges').disabled=points();
  if(j){
    const m=limits[j];
    set('low',j===2?fmtJ(1-m):'0');set('high',j===2?fmtJ(1+m):fmt(m));
    set('unit',m===0?'全時刻で一定':j===2?'中央 J = 1':'平方根目盛り');
    $('scale').style.background=m===0?color(0,j):'linear-gradient(to right,'+(j===2?volume:hot).join(',')+')';
  }
  draw();
}
function changeView(){cursor=null;geometry();refresh()}
function stop(){clearInterval(anim);anim=0;set('play','再生')}
$('play').onclick=()=>{
  if(anim){stop();return}
  if(+$('time').value===frames.length-1)$('time').value=0;
  set('play','停止');refresh();
  anim=setInterval(()=>{
    $('time').value=+$('time').value+1;
    refresh();
    if(+$('time').value===frames.length-1)stop();
  },Math.min(550,Math.max(60,6000/frames.length)));
};
$('time').oninput=()=>{stop();refresh()};
$('slice').oninput=changeView;$('gain').oninput=refresh;$('field').onchange=changeView;
$('edges').onchange=draw;$('points').onchange=changeView;
function turn(x,y){yaw=x;pitch=Math.max(-1.48,Math.min(1.48,y));cursor=null;draw()}
$('front').onclick=()=>turn(0,0);$('reset').onclick=()=>turn(-.50,.36);
canvas.onkeydown=e=>{
  if(!['ArrowUp','ArrowDown','ArrowLeft','ArrowRight'].includes(e.key))return;
  e.preventDefault();
  turn(yaw+(e.key==='ArrowLeft' ? -.1 : e.key==='ArrowRight' ? .1 : 0),
       pitch+(e.key==='ArrowDown' ? -.1 : e.key==='ArrowUp' ? .1 : 0));
};
canvas.onpointerdown=e=>{
  if(!e.isPrimary)return;
  canvas.setPointerCapture(e.pointerId);drag=[e.clientX,e.clientY,yaw,pitch];
};
function locate(e){
  const r=canvas.getBoundingClientRect();
  cursor=[e.clientX-r.left,e.clientY-r.top];probe();
}
canvas.onpointermove=e=>{
  if(!e.isPrimary)return;
  if(drag)turn(drag[2]-(e.clientX-drag[0])*.01,drag[3]+(e.clientY-drag[1])*.01);
  else locate(e);
};
canvas.onpointerup=e=>{if(e.isPrimary){drag=null;locate(e)}};
canvas.onpointercancel=()=>{drag=null;cursor=null;probe()};
canvas.onpointerleave=e=>{if(e.pointerType==='mouse'){cursor=null;probe()}};
new ResizeObserver(draw).observe(canvas);
changeView();
</script>
</html>"""
