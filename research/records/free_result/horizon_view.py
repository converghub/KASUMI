"""Generate an offline section viewer from the actual VTU mesh and solver reports."""

import json
import sys
from fractions import Fraction as Q
from itertools import batched, product
from pathlib import Path
from tempfile import TemporaryDirectory
from xml.etree import ElementTree as ET

CAE = Path(__file__).resolve().parents[3] / "kasumi-cae"


def sections(path):
    """Keep the triangular velocity table only after checking every VTU vertex."""
    data = {a.get("Name"): a.text.split() for a in ET.parse(path).iter("DataArray")}
    labels, velocity, position = (
        list(batched(map(float, data[key]), 3))
        for key in ("reference_position", "velocity", "position")
    )
    x, y, z = (sorted(set(row)) for row in zip(*labels, strict=True))
    if (len(x), len(y), len(z)) != (5, 33, 33) or y != z:
        raise ValueError("Unexpected label grid")
    row = {}
    for p, v, q, (c, b, a) in zip(
        labels, velocity, position, product(z, y, x), strict=True
    ):
        # All exported numbers for this run are exactly representable dyadics.
        u = row.setdefault(b, v[0] - a)
        w = row.setdefault(c, v[1] - b)
        if p != (a, b, c) or v != (a + u, b + w, c):
            raise ValueError("Unexpected shear components")
        if any(r + s / 2 != t for r, s, t in zip(p, v, q, strict=True)):
            raise ValueError("Inconsistent terminal placement")
    cells = batched(map(int, data["connectivity"]), 8)
    for (k, j, i), cell, phase in zip(
        product(range(32), range(32), range(4)), cells, data["phase"], strict=True
    ):
        start = k * 165 + j * 5 + i
        if phase not in ("0", "1", "2") or cell != tuple(
            start + d for d in (0, 1, 6, 5, 165, 166, 171, 170)
        ):
            raise ValueError("Unexpected cell topology")
    return {
        "x": x,
        "y": y,
        "g": [row[b] for b in y],
        "cut": [str(Q(b)) for b in z],
        "phase": "".join(data["phase"]),
    }


def page():
    sys.path.insert(0, str(CAE))
    try:
        from solvers import horizon, horizon_shear
    finally:
        sys.path.pop(0)
    with TemporaryDirectory() as temp:
        path = Path(temp) / "shear.vtu"
        report = horizon_shear.analyze("1", "1/2", 16, vtk=path)
        mesh = sections(path)
    mesh["frames"] = []
    for i in range(17):
        t = str(Q(i, 32))
        frame = horizon_shear.analyze("1", t, 16)
        mesh["frames"].append([t, frame["position_error_bound"], frame["volume_ratio"]])
    rows = []
    for t in ("1/4", "1/3", "1/2"):
        r = horizon.analyze("3", "1", t)
        single = "あり" if r["injective_on_interval"] else "なし"
        contact = "あり" if r["nonpenetrating_on_interval"] else "なし"
        rows.append(
            f"<tr><td>{t}</td><td>{r['face_gap'] or '対象外'}</td>"
            f"<td>{single}</td><td>{contact}</td></tr>"
        )
    return (
        HTML.replace("@mesh", json.dumps(mesh, separators=(",", ":")))
        .replace("@velocity", report["velocity_error_bound"])
        .replace("@contact", "".join(rows))
    )


HTML = """<!doctype html>
<html lang="ja">
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>二重せん断と接触限界 | KASUMI</title>
<style>
*{box-sizing:border-box}body{margin:auto;background:#f6f7f4;color:#173747;font:15px/1.65 system-ui,sans-serif}
main{max-width:1020px;padding:36px 26px 60px;margin:auto}
header,section{border-top:2px solid #005e65;padding-top:15px}
header{display:flex;justify-content:space-between;align-items:center;gap:10px;color:#076566}
strong,output,td{font-variant-numeric:tabular-nums}
header strong{letter-spacing:.18em}small,footer{color:#4d6670;font-size:13px}
h1,h2,h3,p{margin:0}h1,h2,th{text-wrap:balance}h1{font-size:clamp(24px,4vw,36px);line-height:1.4;margin:18px 0 6px}
h2{font-size:23px;margin-bottom:8px}h3{font-size:15px}p{margin:8px 0}
section{margin-top:32px}footer{margin-top:20px}
.grid,.numbers{display:grid;grid-template-columns:1fr 1fr;gap:16px}
.controls{padding:18px 0 10px}.controls label{font-weight:650;display:flex;justify-content:space-between}
output{color:#006268}input{display:block;width:100%;margin:10px 0;accent-color:#006b70;cursor:pointer}
button{font:inherit;font-size:14px;border-radius:5px;border:1px solid #a1b6b8;background:white;
color:#164d57;padding:6px 12px;margin:0 5px 6px 0;cursor:pointer}
button[aria-pressed=true]{color:#fff;background:#005e65;border-color:#005e65}
.legend{display:flex;gap:15px;flex-wrap:wrap;margin:6px 0 12px;font-size:13px;align-items:center}
.key:before{display:inline-block;width:10px;height:10px;margin-right:5px;content:"";background:var(--c);border:1px solid #17374733}
figure{margin:0;background:white;border:1px solid #d3dfe0;border-radius:8px;padding:14px 16px 5px}
svg{display:block;width:100%;font:12px system-ui;fill:#4d6670}
.numbers{grid-template-columns:repeat(3,1fr);background:#123947;border-radius:8px;
padding:15px 20px;color:#d7ecec;margin:16px 0;gap:8px;font-size:14px}
.numbers strong{display:block;font-size:24px;font-weight:600;color:white}
table{border-spacing:0;width:100%;text-align:center;table-layout:fixed;margin:16px 0}
td,th{padding:10px 4px;border-bottom:1px solid #c8d5d4}th{color:#005e65;background:#e5eeed}
tbody tr:nth-child(2){background:#fff0dc}td{font-weight:600}
@media(max-width:680px){
main{padding:18px 14px 36px}.grid{grid-template-columns:1fr;gap:10px}
figure{padding:12px 10px 0}.numbers{font-size:12px;padding:10px;gap:5px}
.numbers strong{font-size:19px}.legend{gap:9px}table{font-size:13px}}
</style>
<main>
<header><strong>KASUMI</strong><small>連続体力学　/　三次元格子</small></header>
<h1>水面を曲げる二方向のせん断</h1>
<p>水の中に固体を置き、三相を同時に膨張させます。初期速度の x 成分は Y に、y 成分は Z に応じて変わります。
時刻と切断位置を動かすと、同じ粒子を追う断面がどう変わるかを確認できます。</p>
<div class="grid controls">
<div><label for="time">時刻 t <output id="t"></output></label>
<input id="time" type="range" min="0" max="16" value="16">
<button data-time="0">初期配置</button><button data-time="16">時刻 1/2</button></div>
<div><label for="slice">切断位置　初期座標 Z <output id="z"></output></label>
<input id="slice" type="range" min="0" max="32" value="8">
<button data-z="8">固体の中央</button><button data-z="17">誤差上限に達する点</button></div>
</div>
<div class="legend">
<span class="key" style="--c:#e6edf4">気体</span><span class="key" style="--c:#7ccdc6">液体</span>
<span class="key" style="--c:#e99554">固体</span>
<span style="color:#a6244b">━ 切断位置</span><span style="color:#005262">● 証明点 P</span></div>
<div class="grid">
<figure><h3>断面の変形　/　x–y</h3><small>初期座標 Z を固定した粒子の現在位置</small>
<svg id="xy" viewBox="0 0 365 358" aria-label="気液界面と固体の断面"></svg></figure>
<figure><h3>切断位置　/　y–z</h3><small>初期座標 X = −1/2 の層を側面に投影</small>
<svg id="yz" viewBox="0 0 365 358" aria-label="固体を含む層と断面位置"></svg></figure>
</div>
<div class="numbers">
<div>位置誤差上限<strong id="position"></strong></div>
<div>速度誤差上限<strong>@velocity</strong></div>
<div>体積倍率<strong id="ratio"></strong></div>
</div>
<p>初期座標 P = (0, 1/16, 1/16) は気液界面上にあります。「誤差上限に達する点」を選ぶと、
両方向の補間区間の中点に当たる P の再構成位置を表示します。時刻 1/2 では位置誤差が 1/512、速度誤差が 1/256 です。</p>
<p><small>膨張率 c = 1、Y と Z の補間幅 1/8。VTU の 5,445 節点と 4,096 六面体から、初期位置と初速度で各時刻を再構成しました。
格子線は一部を間引いています。誤差は各成分の絶対値の最大で、実数演算の線形補間が対象です。描画の丸めは含みません。</small></p>
<section>
<h2>二つの立方体が初めて触れる時刻</h2>
<p>別の初期配置で、初期間隔 2 の立方体が両側から速さ 3 で近づきます。初回接触は時刻 1/3 です。
液体の初期マッハ数は 3、気体では 3/√2 です。表は閉区間 [0, T] の解の有無を示します。</p>
<table><thead><tr><th>終端 T</th><th>面間距離</th><th>一価の速度</th><th>表面接触を許す</th></tr></thead>
<tbody>@contact</tbody></table>
<p>接触点では左右の速度が違うため、一つの位置に速度を一つだけ割り当てる条件は破れます。
表面接触を許す場合も、両面の中心で時空間写像が C¹ のまま接触を越えると、両内部が重なります。</p>
</section>
<footer>接触力を与えた衝突後の運動、衝撃波、加熱はこの表示の対象外です。</footer>
</main>
<script>
const d=@mesh, $=id=>document.getElementById(id), time=$("time"), slice=$("slice");
const point=([x,y])=>[39+(x+1.7)*79,328-(y+1.7)*79];
const path=(p,attrs)=>'<path d="M'+p.map(v=>point(v).join(",")).join("L")+'" '+attrs+'/>';
const text=(x,y,s)=>'<text x="'+x+'" y="'+y+'" text-anchor="middle">'+s+'</text>';
function plot(id,at,n,phase,marks){
  const side=id==="yz", colors=["#e6edf4","#7ccdc6","#e99554"], faces=["","",""];
  let out="", grid="";
  for(let j=0;j<32;j++)for(let i=0;i<n;i++){
    faces[phase(i,j)]+="M"+[at(i,j),at(i+1,j),at(i+1,j+1),at(i,j+1)].map(p=>point(p).join(",")).join("L")+"Z";
  }
  for(let i=0;i<3;i++)out+='<path d="'+faces[i]+'" fill="'+colors[i]+'"/>';
  const line='fill="none" stroke="#164358" stroke-width=".55" opacity=".44"';
  const seq=(n,f)=>Array.from({length:n+1},(_,i)=>f(i));
  for(let j=0;j<=32;j+=4)grid+=path(seq(n,i=>at(i,j)),line);
  for(let i=0;i<=n;i+=side?4:1)grid+=path(seq(32,j=>at(i,j)),line);
  out+=grid;
  if(!side)out+=path(seq(32,j=>at(3,j)),'fill="none" stroke="#087279" stroke-width="2"');
  out+=marks;
  out+='<path d="M39 15 V328 H349" fill="none" stroke="#81959b"/>';
  for(let s=-1;s<=2;s++){
    const [x,y]=point([s,s]);
    out+=text(x,346,s)+text(25,y+4,s);
  }
  $(id).innerHTML=out+text(351,346,side?"y":"x")+text(25,14,side?"z":"y");
}
function draw(){
  const n=+time.value,k=+slice.value,t=n/32,[now,pos,ratio]=d.frames[n];
  for(const [name,value] of Object.entries({t:now,z:d.cut[k],position:pos,ratio}))$(name).textContent=value;
  time.setAttribute("aria-valuetext",now);
  slice.setAttribute("aria-valuetext",d.cut[k]);
  for(const b of document.querySelectorAll("button"))
    b.setAttribute("aria-pressed",b.dataset.z==null?+b.dataset.time===n:+b.dataset.z===k);
  const {x,y,g}=d, a=1+t, cell=(i,j,l)=>+d.phase[128*l+4*j+i];
  const xy=(i,j)=>[a*x[i]+t*g[j],a*y[j]+t*g[k]];
  const yz=(j,l)=>[a*y[j]+t*g[l],a*y[l]];
  const cross=(i,j)=>Math.max(cell(i,j,Math.max(0,k-1)),cell(i,j,Math.min(31,k)));
  const [u,v]=point(xy(3,17));
  const dot='<circle cx="'+u+'" cy="'+v+'" r="4" fill="#005262" stroke="white" stroke-width="1.5"/>'+text(u+12,v-6,"P");
  plot("xy",xy,4,cross,k===17?dot:"");
  plot("yz",yz,32,(j,l)=>cell(1,j,l),path([yz(0,k),yz(32,k)],'stroke="#a6244b" stroke-width="2.5"'));
}
document.querySelectorAll("button").forEach(b=>b.onclick=()=>{
  if(b.dataset.z==null)time.value=b.dataset.time;else slice.value=b.dataset.z;
  draw();
});
time.oninput=slice.oninput=draw;
draw();
</script>
</html>"""


if __name__ == "__main__":
    print(page())
