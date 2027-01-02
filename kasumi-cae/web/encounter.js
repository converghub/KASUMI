import { h, el, fmt, boundText, ctx2d, clamp } from './util.js';
import { backdrop } from './scene.js';
import { drawCoupled, volume } from './coupled_scene.js';

function range(lo, hi) {
  return '[' + boundText(lo, false, 10) + ', ' + boundText(hi, true, 10) + ']';
}

function band(q) {
  return range(q.lo, q.hi);
}

// The arrival can be strictly between ticks. Never overlay its observations
// on the nearest saved state. Only the camera can change on this canvas.
async function eventView(canvas, caption, p, n, loadBytes) {
  try {
    const s = volume(await loadBytes());
    if (s.time !== p.time || s.n !== n || s.field !== 'overview')
      throw Error('到達時刻の場と記録が一致しません。');
    if (!canvas.isConnected) return;
    const view = { zoom: 1, amplify: 0, lines: true, mesh: false, site: p };
    const resize = new ResizeObserver(draw);
    function draw() {
      if (!canvas.isConnected) {
        resize.disconnect();
        return;
      }
      // Keep the arrival snapshot on one raster path across pixel reads.
      // Chromium can otherwise switch paths when the camera returns home.
      const env = ctx2d(canvas, { willReadFrequently: true });
      if (!env.w || !env.h) return;
      backdrop(env.c, env.w, env.h);
      drawCoupled(env, s, view);
      canvas.dataset.ready = 'true';
      canvas.dataset.time = String(s.time);
    }
    function reset() {
      view.yaw = -0.63;
      view.pitch = 0.36;
      draw();
    }
    function turn(dx, dy) {
      view.yaw += dx;
      view.pitch = clamp(view.pitch + dy, -1.35, 1.35);
      draw();
    }
    let drag;
    canvas.onpointerdown = (e) => {
      canvas.setPointerCapture(e.pointerId);
      drag = [e.clientX, e.clientY];
    };
    canvas.onpointermove = (e) => {
      if (!drag || !canvas.hasPointerCapture(e.pointerId)) return;
      turn((e.clientX - drag[0]) * 0.01, (e.clientY - drag[1]) * 0.01);
      drag = [e.clientX, e.clientY];
    };
    canvas.onlostpointercapture = () => {
      drag = null;
    };
    canvas.ondblclick = reset;
    canvas.onkeydown = (e) => {
      const delta = {
        ArrowLeft: [-0.16, 0],
        ArrowRight: [0.16, 0],
        ArrowUp: [0, -0.16],
        ArrowDown: [0, 0.16],
      }[e.key];
      if (e.key === 'Home') reset();
      else if (delta) turn(...delta);
      else return;
      e.preventDefault();
    };
    reset();
    resize.observe(canvas);
    caption.textContent =
      '物質座標で表示　ドラッグ・矢印キーで回転、ダブルクリック・Homeで初期視点';
  } catch (error) {
    caption.textContent = '到達時の立体図を表示できません。' + error.message;
    caption.setAttribute('role', 'alert');
    canvas.hidden = true;
  }
}

export function encounterCard(root, grid, seek, loadBytes) {
  const card = el('section', null, 'cgSite');
  root.append(card);
  const p = grid.encounter;
  if (!p) {
    card.append(
      el('h3', '同時成立の確認には至りませんでした'),
      el(
        'p',
        '気体と固体の共有面に入射波が着く瞬間に、正の仕事率、固体のひずみ、水面の変位・速度、気体の循環、5項すべての正の累積加熱を確認できる場合に限って表示します。検出できなくても現象がないとは限りません。',
      ),
    );
    return () => {};
  }
  const i = grid.samples.findLastIndex((s) => s.time < p.time);
  const t = el('strong', 't = ' + p.rational + ' ≈ ' + fmt(p.time, 8));
  t.className = 'cgInstant';
  const top = h('div', el('h3', '入射衝撃波が気固面に着いた瞬間'), t);
  top.className = 'cgSiteHead';
  const b = el('button');
  if (i >= 0) {
    b.type = 'button';
    b.className = 'cgBefore';
    b.textContent = '直前の保存場（第' + grid.samples[i].step + '段）へ';
    b.onclick = () => seek(i);
    top.append(b);
  }
  const canvas = el('canvas', null, 'cgContact');
  canvas.tabIndex = 0;
  canvas.setAttribute(
    'aria-label',
    '到達時刻の立体図。Aは気固面、Bは水面、Cは気体の渦度、Dは旋回の判定点。矢印キーで回転、Homeで視点を戻す。',
  );
  const caption = el('figcaption', '到達時の場を読み込み中…');
  const group = el('div', null, 'cgSignals');
  for (const [key, title] of [
    ['velocity', 'A　共有面の速度 x'],
    ['power', 'A　入射荷重の仕事率'],
    ['strain', 'A　固体のひずみ xx'],
    ['curl', 'C　気体の渦度 z'],
    ['elevation', 'B　水面の変位 y'],
    ['vertical', 'B　水面の速度 y'],
  ]) {
    const q = p[key];
    const item = h('div', el('span', title), el('strong', fmt(q.value, 7)), el('output', band(q)));
    item.dataset.signal = key;
    group.append(item);
  }
  const view = h('div', h('figure', canvas, caption), group);
  view.className = 'cgSiteView';
  const heat = el('div', null, 'cgAtHeat');
  p.heat.forEach(([lo, hi], j) => {
    const [key, label] = grid.channels[j];
    const item = h('div', el('span', label), el('output', range(lo, hi)));
    item.dataset.heat = key;
    heat.append(item);
  });
  const point = (a) => '(' + a.join(', ') + ')';
  const r = p.rotation;
  const rotation = h(
    'div',
    el(
      'strong',
      !r.gas
        ? 'D　周囲に気体以外の相あり'
        : r.confirmed
          ? 'D　気体の局所旋回を確認'
          : 'D　局所旋回は未確定',
    ),
  );
  rotation.className = 'cgRotation';
  rotation.dataset.confirmed = String(r.confirmed);
  if (r.gas) {
    for (const [key, label] of [
      ['start', '初期の判別式'],
      ['arrival', '到達時の判別式'],
    ]) {
      const value = el('output', band(r[key]));
      value.dataset.discriminant = key;
      rotation.append(h('div', el('span', label), value));
    }
  } else rotation.append(el('span', '気体8セルに囲まれた頂点に限って判定します。'));
  const note = el(
    'p',
    'この瞬間の6つの区間はどれもゼロを含みません。4分割した入射波のうち第' +
      (p.ray + 1) +
      '光線が、気体セル ' +
      point(p.gas) +
      ' の左端 x = ' +
      p.gas[0] +
      '/' +
      grid.n +
      ' に到達します。局所相対マッハ数は ' +
      fmt(p.mach, 7) +
      '、左向きの速さは ' +
      fmt(p.speed, 7) +
      ' です。',
  );
  const detail = h(
    'details',
    el('summary', '観測位置と誤差保証の読み方'),
    el(
      'p',
      '添字は (x, y, z) の0始まりです。A は気固共有面と左隣の固体、B は水セル ' +
        point(p.water) +
        ' の上面です。C は A の右上、気体4セルの間で測った単位面積あたりの循環です。同じ位置の初期渦度は ' +
        band(p.initial) +
        '。セル中心で求めた渦度の大きさとは測り方が違います。',
    ),
    el(
      'p',
      'D は初期渦の設定中心に最も近い格子頂点 ' +
        point(r.vertex) +
        ' / ' +
        grid.n +
        ' です。周囲8セルの面速度から三次元の速度勾配を求めます。初期・到達時とも特性多項式の判別式が負なら、非実の共役固有値があるため局所旋回と判定します。C の渦度だけでは単純せん断も検出します。',
    ),
    el(
      'p',
      '区間は同じ格子で入射荷重を4点積分した時間連続解に対するものです。仕事率は面に働く入射外力 ' +
        band(p.force) +
        ' と面速度の積です。物体全体が受け取る仕事率とは区別してください。累積加熱は前後の計算段で得た下限と上限で挟んでいます。',
    ),
    el(
      'p',
      'この立体図と各区間は再生時刻によらず到達時に固定しています。初期渦から指定した入射波の第' +
        (p.ray + 1) +
        '光線に対応する波面を、変形前の格子上に描きます。奥の観測点も示します。補正・保存後の全格子面で変位誤差は ' +
        boundText(p.bounds[0], true, 8) +
        ' 以下、速度誤差は ' +
        boundText(p.bounds[1], true, 8) +
        ' 以下です。',
    ),
  );
  card.append(
    top,
    view,
    rotation,
    note,
    el('h4', '到達時の累積加熱　全5項の下限が正'),
    heat,
    detail,
  );
  eventView(canvas, caption, p, grid.n, loadBytes);
  return (s) => {
    if (i >= 0) b.disabled = s.step === grid.samples[i].step;
  };
}
