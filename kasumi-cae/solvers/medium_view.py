"""Offline section and energy account of the three-dimensional lake mode."""

import json

from .sweep_box import ONE


def page(study):
    def series(run):
        return [
            {
                key: [a / ONE for a in value]
                if isinstance(value, list)
                else value / ONE
                for key, value in frame.items()
            }
            for frame in run["frames"]
        ]

    # The reader sees rounded values. The replay uses integer tick endpoints.
    data = json.dumps(
        [series(study["main"]), series(study["control"])],
        allow_nan=False,
        separators=(",", ":"),
    ).replace("<", "\\u003c")
    return TEMPLATE.replace("@DATA@", data)


TEMPLATE = """<!doctype html>
<html lang="ja">
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>水中の球と水面の応答｜KASUMI</title>
<style>
*{box-sizing:border-box}body{margin:0;background:#f6f6f1;color:#153039;font:15px/1.65 system-ui,sans-serif}
main{max-width:1120px;padding:30px 28px;margin:auto}header,.row,.labels{display:flex;align-items:center;justify-content:space-between;gap:12px;flex-wrap:wrap}
header{color:#12695e;font:bold 12px ui-monospace,monospace;letter-spacing:.12em;border-bottom:1px solid #b1c7c4;padding-bottom:14px}
h1{font-size:clamp(23px,3.1vw,35px);line-height:1.3;letter-spacing:.025em;margin:21px 0 6px}
p{margin:6px 0 14px}h2{font-size:17px;margin:0 0 9px}b{color:#075f59}
.wrap{display:grid;grid-template-columns:1.35fr 1fr;gap:28px;margin-top:16px}
.controls{padding:12px 0;display:grid;grid-template-columns:2fr 1fr auto;gap:24px;align-items:center}
input{accent-color:#0c7267;cursor:pointer}input[type=range]{width:100%;display:block}
figure{margin:0;background:#fcfcf8;border:1px solid #d1dbd6;padding:8px 15px}
figcaption,small,footer{font-size:13px;color:#455e62}
svg{width:100%;display:block}svg text{font-size:13px;fill:#335460;font-family:system-ui,sans-serif}
table{border-collapse:collapse;width:100%;font-size:13px;white-space:nowrap}td,th{padding:6px 0;border-bottom:1px solid #d5dfdc;text-align:right}
td:first-child,th:first-child{text-align:left}td:not(:first-child),output,strong{font-variant-numeric:tabular-nums;font-family:ui-monospace,monospace}th{font-weight:500;color:#50686a}
tr:first-child td{color:#075f59;font-weight:600}tr:nth-child(6) td{border-top:2px solid #84a5a2}tr:last-child td{color:#934418}
.metrics{display:grid;grid-template-columns:repeat(2,1fr);gap:10px;margin-top:12px}
strong{display:block;font-size:clamp(18px,2.3vw,24px);letter-spacing:-.04em}
footer{border-top:1px solid #b1c7c4;padding:12px 0;margin:20px 0}
@media(max-width:820px){.wrap{grid-template-columns:1fr}.controls{grid-template-columns:1fr 1fr;gap:8px 16px}.controls label:last-child{grid-column:1/-1}main{padding:18px 14px}.wrap{gap:16px}}
@media(max-width:390px){table{font-size:11.5px}figure{padding:6px}}
</style>
<main><header><span>KASUMI &nbsp; / &nbsp; CONTINUUM</span><span>01 &nbsp; JAN &nbsp; 2027</span></header>
<h1>水中の球がせん断から戻るとき</h1>
<p>変形した球を静かに放す。剛性だけを変え、同じ水面上の点と圧縮による加熱を比較する。</p>
<div class="controls">
<label><span class="row">時刻 <output id="time"></output></span><input id="frame" type="range" min="0" max="16" value="16"></label>
<label><span class="row">断面の奥行き <output id="depth"></output></span><input id="slice" type="range" min="-100" max="100" value="0"></label>
<label><input type="checkbox" id="soft"> 剛性をゼロにする</label>
</div>
<div class="wrap"><section>
<h2>変形後の断面</h2>
<figure>
<svg id="cross" viewBox="0 0 490 315" role="img" aria-label="気体は灰、水は青緑、水中の固体は橙色"></svg>
<figcaption>三次元の物質座標から再構成。縦横は等縮尺。下の図は水面の初期位置からの降下量だけを拡大したもの。</figcaption>
<svg id="drop" viewBox="0 0 490 108" role="img" aria-label="初期位置からの降下量。帯は計算区間"></svg>
</figure>
<div class="metrics"><div><small>中央の高さの近似値</small><strong id="level"></strong></div><div><small>全域の位置誤差上限</small><strong id="radius"></strong></div></div>
</section>
<section><h2>加熱と収支の区間</h2>
<table><thead><tr><th>積算量</th><th>下端</th><th>上端</th></tr></thead><tbody id="rows"></tbody></table>
<p><small>無次元の区間端点を丸めて表示。符号付きの収支差は力学的エネルギーの変化と加熱、可逆圧縮の和から供給仕事を引いた値。</small></p>
<p id="note"></p>
</section></div>
<footer>変形を二次関数の振幅1つに制限した正則化モデル。4つの散逸は同じ速度の二乗を 1∶4∶9∶16 に配分したもの。圧縮は局所的なピストン則を使う。Lean で証明したのはこのモデルの運動と区間評価の定理。係数の数値化と512区間の包含は Python で検査した。</footer>
</main>
<script>
const runs=@DATA@,el=id=>document.getElementById(id);
const names=[['shock','衝撃波'],['drag','抗力'],['fluid','流体'],['solid','固体'],['slip','すべり'],['rev','可逆圧縮'],['input','供給仕事'],['mechanicalChange','力学量の変化'],['balance','収支差']];
const mid=a=>(a[0]+a[1])/2, fmt=x=>x===0?'0':x.toExponential(5).replaceAll('-','−');
const curve=(f,a=-1,b=1)=>Array.from({length:161},(_,i)=>f(a+(b-a)*i/160));
function band(top,bot,fill){return '<polygon points="'+top.concat(bot.slice().reverse()).join(' ')+'" fill="'+fill+'"/>'}
function line(points,c,w=1){return '<polyline points="'+points.join(' ')+'" stroke="'+c+'" stroke-width="'+w+'" fill="none"/>'}
function txt(x,y,t){return '<text x="'+x+'" y="'+y+'">'+t+'</text>'}
function draw(){
 const n=+el('frame').value, off=el('soft').checked, s=runs[+off][n], z=el('slice').value/100;
 el('time').textContent=(n/32).toFixed(5);el('depth').textContent=z.toFixed(2);
 const q=mid(s.height), y=x=>q*(1+x*x), map=(x,h)=>[244+93*x,291-93*h];
 const at=a=>curve(x=>map(x,y(x)+a)), w=at(0);
 let out=band(at(1),w,'#dfe8eb')+band(w,at(-1),'#92cfcd');
 for(let i=-3;i<=3;i++){out+=line(at(i/4),'#fcfcf8',.75);out+=line([map(i/4,y(i/4)+1),map(i/4,y(i/4)-1)],'#fcfcf8',.75)}
 out+=line(w,'#007566',2)+line(at(1),'#6a8d92')+line(at(-1),'#6a8d92');
 const r=Math.sqrt(Math.max(0,1/16-z*z));
 if(r>0){
 const edge=k=>curve(d=>map(d-.5,y(d-.5)-.5+k*Math.sqrt(Math.max(0,r*r-d*d))),-r,r);
 out+=band(edge(1),edge(-1),'#be5429');
 }
 out+='<circle cx="244" cy="'+map(0,q)[1]+'" r="4.5" fill="#00483f"/>';
 out+=txt(27,90,'気体')+line([[63,86],[158,86]],'#718b94')+txt(370,201,'水面中央')+line([[250,198],[364,198]],'#07655d');
 out+=txt(372,255,'水')+line([[302,250],[366,250]],'#718b94')+txt(29,224,r?'変形固体':'固体の外側');
 if(r>0)out+=line([[87,219],map(-.5,y(-.5)-.5)],'#994326');
 el('cross').innerHTML=out;
 const amount=u=>curve(x=>[58+184*(x+1),29+(1+x*x)*(1-u)*24000]);
 el('drop').innerHTML=txt(0,16,'降下量')+txt(28,34,'0')+txt(3,81,'0.002')+line([[58,29],[426,29]],'#6f8b89')+line([[58,77],[426,77]],'#c4d4d2')+band(amount(s.height[0]),amount(s.height[1]),'#f3a37d')+line(amount(q),'#07655d',1.7)+txt(48,102,'−1')+txt(237,102,'0')+txt(420,102,'1');
 el('level').textContent=q.toFixed(8);el('radius').textContent=fmt(s.surfaceRadius);
 el('rows').innerHTML=names.map(([id,name])=>'<tr><td>'+name+'</td><td>'+fmt(s[id][0])+'</td><td>'+fmt(s[id][1])+'</td></tr>').join('');
 el('note').textContent=off?'剛性がゼロなら静止が続く。表の微小な幅は区間演算で生じる。':n===0?'初期速度と積算量はゼロ。固体はすでに変形している。':'収支差の幅は衝撃波加熱より大きい。衝撃波加熱は、入口の圧縮則から別に積算している。';
}
for(const id of ['frame','slice','soft'])el(id).addEventListener('input',draw);
draw();
</script>
</html>
"""
