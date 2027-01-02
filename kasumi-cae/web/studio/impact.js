// The figures use midpoints. Every printed endpoint is rounded outwards.
import { $, el, h, fmt, boundText, clamp } from './util.js';

const mid = ([a, b]) => (Math.sign(a) === Math.sign(b) ? a + (b - a) / 2 : (a + b) / 2);
const text = (x, n = 7) => fmt(mid(x), n);
const bounds = ([a, b], n = 7) => '[' + boundText(a, false, n) + ', ' + boundText(b, true, n) + ']';
const high = (x, n = 7) => boundText(x[1], true, n);
const low = (x, n = 7) => boundText(x[0], false, n);
const box = (cls, ...children) => {
  const div = h('div', ...children);
  div.className = cls;
  return div;
};

function svgNode(name, attrs, label) {
  const node = document.createElementNS('http://www.w3.org/2000/svg', name);
  for (const [k, v] of Object.entries(attrs)) node.setAttribute(k, v);
  if (label) node.textContent = label;
  return node;
}

// The figure goes to this time.
const seek = (t) => document.dispatchEvent(new CustomEvent('seek', { detail: t }));

let shownTime = null;
export function syncImpact(t) {
  shownTime = t;
  const trace = $('impactTrace');
  if (!trace) return;
  const [t0, t1, y0, y1] = trace.dataset.ends.split(',').map(Number),
    y = y0 + ((t - t0) / (t1 - t0)) * (y1 - y0);
  trace.setAttribute('y1', y);
  trace.setAttribute('y2', y);
  for (const b of document.querySelectorAll('[data-impact-step]'))
    b.setAttribute('aria-pressed', String(Math.abs(+b.dataset.impactStep - t) < 0.004 * (t1 - t0)));
}

// Vertical position is actual elapsed time. The three flight times can
// differ by orders of magnitude, so use numbered events instead of text
// at the collision coordinates.
function diagram(data) {
  const { state, reflection } = data.impact;
  const v = Object.fromEntries(Object.entries(state).map(([k, x]) => [k, mid(x)]));
  const { start, arrival: T, finish: F, depth: D, left, right } = v;
  const X = (x) => 18 + (424 * (x - left)) / (right - left);
  const Y = (t) => 184 - (162 * (t - start)) / (F - start);
  const s = svgNode('svg', {
    viewBox: '0 0 460 214',
    role: 'img',
    'aria-label': '横は位置 x、縦は時刻 t。気液と液固の界面と波の進行を表します。',
  });
  const add = (...params) => s.append(svgNode(...params));
  const path = (xy, options) =>
    add('polyline', {
      points: xy.map(([x, t]) => X(x) + ',' + Y(t)).join(' '),
      fill: 'none',
      ...options,
    });
  const block = (xy, color) => path(xy, { fill: color });
  const first = v.u * F,
    second = D + v.v * (F - T);
  block(
    [
      [left, start],
      [0, start],
      [0, 0],
      [first, F],
      [left, F],
    ],
    '#163747',
  );
  block(
    [
      [0, start],
      [D, start],
      [D, T],
      [second, F],
      [first, F],
      [0, 0],
    ],
    '#165252',
  );
  block(
    [
      [D, start],
      [right, start],
      [right, F],
      [second, F],
      [D, T],
    ],
    '#384051',
  );
  const face = { stroke: '#a1dacf', 'stroke-dasharray': '4 3', 'stroke-width': 1.4 };
  const front = { stroke: '#ffb96a', 'stroke-width': 2.6, 'stroke-linecap': 'round' };
  path(
    [
      [0, start],
      [0, 0],
      [first, F],
    ],
    face,
  );
  path(
    [
      [D, start],
      [D, T],
      [second, F],
    ],
    face,
  );
  path(
    [
      [v.s * start, start],
      [0, 0],
      [D, T],
    ],
    front,
  );
  path(
    [
      [D, T],
      [D + v.sound_solid * (F - T), F],
    ],
    { ...front, stroke: '#f6e6c7' },
  );
  function echo(x, t, mode, a, b) {
    if (!mode) return;
    if (mode > 0)
      return path(
        [
          [x, t],
          [x + a * (F - t), F],
        ],
        front,
      );
    block(
      [
        [x, t],
        [x + a * (F - t), F],
        [x + b * (F - t), F],
      ],
      '#51c3cf42',
    );
    for (let i = 0; i <= 6; i++) {
      path(
        [
          [x, t],
          [x + (a + ((b - a) * i) / 6) * (F - t), F],
        ],
        { stroke: '#74d2dc', 'stroke-width': i % 6 ? 0.6 : 1.5 },
      );
    }
  }
  echo(0, 0, reflection[0], v.gas_head, v.gas_tail);
  echo(D, T, reflection[1], v.liquid_head, v.liquid_tail);
  add('line', {
    id: 'impactTrace',
    'data-ends': [start, F, Y(start), Y(F)].join(','),
    x1: 13,
    x2: 447,
    y1: Y(F),
    y2: Y(F),
    stroke: '#fff',
    'stroke-width': 1.3,
  });
  for (const [x, t] of [
    [0, 0],
    [D, T],
  ])
    add('circle', { cx: X(x), cy: Y(t), r: 4, fill: '#ffbc69', stroke: '#0e2333', 'stroke-width': 1.8 });
  for (const [x, label] of [
    [(left + 0) / 2, '気体'],
    [D / 2, '液体'],
    [(D + right) / 2, '固体'],
  ]) {
    if (label === '液体' && X(D) - X(0) < 28) continue;
    add('text', { x: X(x), y: 204, fill: '#dcebed', 'text-anchor': 'middle', 'font-size': 13.6 }, label);
  }
  add('text', { x: 13, y: 15, fill: '#e2f1f1', 'font-size': 13.6 }, 't ↑');
  add('text', { x: 447, y: 15, fill: '#e2f1f1', 'text-anchor': 'end', 'font-size': 13.6 }, 'x →');
  s.onclick = (e) => {
    const r = s.getBoundingClientRect();
    const y = clamp((214 * (e.clientY - r.top)) / r.height, 22, 184);
    seek(start + ((184 - y) / 162) * (F - start));
  };
  const buttons = box('impactSteps');
  for (const [i, name] of ['当たる前', '液体に入る', '固体に入る', '最後'].entries()) {
    const b = el('button', name);
    const step = [start, 0, T, F][i];
    b.dataset.impactStep = step;
    b.onclick = () => seek(step);
    buttons.append(b);
  }
  const wave = (m) => ['広がる波が返る', '跳ね返りなし', '衝撃波が返る'][m + 1],
    [gas, liquid] = reflection.map(wave);
  return box(
    'impactDiagram',
    box(
      'impactTitle',
      h('strong', '波の進み方'),
      el('span', gas === liquid ? 'どちらの境目でも、' + gas : '気体の側は' + gas + '・液体の側は' + liquid),
    ),
    s,
    buttons,
    el(
      'p',
      '図か下のボタンを押すと、上の図の時刻が変わります。橙は衝撃波、水色は広がる波、破線は動く境目です。',
    ),
  );
}

function line(label, value, emphasis = false) {
  return box(emphasis ? 'impactLine emph' : 'impactLine', el('span', label), el('b', value));
}

function bars(q) {
  const entries = [
    ['shock', '衝撃波', 'var(--c2)'],
    ['drag', '混ざった二成分のこすれ', 'var(--c1)'],
    ['viscous', '液体の粘り', 'var(--c3)'],
    ['solid', '固体の粘り', 'var(--c5)'],
    ['slip', '液体と固体の境目の滑り', 'var(--c4)'],
  ];
  const strip = box('impactStrip');
  const table = box(
    'impactBudget',
    box('impactTitle', h('strong', '加熱の内訳'), el('span', '見ている時間の全体')),
    strip,
  );
  for (const [k, name, color] of entries) {
    const percent = (mid(q[k]) / mid(q.total)) * 100;
    const a = el('span'),
      dot = el('i');
    a.style.background = dot.style.background = color;
    a.style.width = percent + '%';
    a.title = name + ' ' + fmt(percent, 4) + '%';
    strip.append(a);
    const row = box(
      'impactLine',
      h('span', dot, name),
      el('small', fmt(percent, 3) + '%'),
      el('b', text(q[k], 5)),
    );
    row.title = bounds(q[k], 12);
    table.append(row);
  }
  table.append(
    line('加熱の合計', text(q.total, 5), true),
    line('＋ 圧縮の仕事', text(q.work, 5)),
    line('− 境目の外へ出た量', text(q.exterior, 5)),
    line('＝ 内部エネルギーの変化', text(q.storage, 5), true),
  );
  return table;
}

export function balanceView(out, data) {
  const { budget: q, recovery: rec } = data.impact;
  out.append(box('impactGrid', diagram(data), bars(q)));
  syncImpact(shownTime ?? data.frames.at(-1)[1]);
  const inference = el(
    'button',
    rec.pair ? '同じ圧力になる2つの材料を比べる' : '測定から、当たる波の加熱を絞る',
    'soft',
  );
  inference.onclick = () => document.querySelector('[data-tab="inference"]').click();
  out.append(
    box(
      'impactFoot',
      el('p', '入った量と出た量を足し引きすると、内部エネルギーの変化と一致します。'),
      inference,
    ),
  );
}

export function errorView(out, { budget: q, saved }) {
  const sign = (v) => (mid(v) > 0 ? '+' : '') + text(v, 9);
  const a = box(
    'impactBudget',
    h('strong', '加熱の読みを分ける'),
    line('物理加熱', text(q.total, 9)),
    line('空間　波面の平均化', sign(q.space)),
    line('時間　後退オイラー法', sign(q.time)),
    line('反復　打ち切り', sign(q.iteration)),
    line('数値処理後の読み（保存値）', String(saved.measured.value), true),
    line('三つの誤差の合計', sign(q.error)),
    line('三つの誤差の合計の範囲', bounds(q.error, 8), true),
  );
  const b = box(
    'impactBudget',
    h('strong', '波面位置が未知のときの保証'),
    line('初期の空間混合の上限', high(q.peak_start)),
    line('終端の空間混合の上限', high(q.peak_end)),
    line('時間誤差の絶対値上限', high(q.time_cap)),
    line('反復誤差の絶対値上限', high(q.iteration_cap)),
    line('保存時の丸め誤差上限', high(saved.measured.allowance)),
    line('保存した読みの誤差範囲', bounds(saved.measured.bounds), true),
    line('絶対誤差の上限（保存値）', high(saved.measured.radius)),
    line('八項の収支差の絶対値上限', high(q.defect_eight)),
  );
  out.append(
    box('impactGrid', a, b),
    h('h3', '波面位置を使わずに補正する'),
    line(
      '時間・反復の誤差を計算した後の取り得る範囲',
      '[' + low(q.attained_lower) + ', ' + high(q.attained_upper) + ']',
    ),
    line('読みから差し引く定数', sign(q.correction)),
    line('補正後の読み（保存値）', String(saved.corrected.value)),
    line('最悪誤差の最小値の上限（実数）', high(q.minimax_radius)),
    line('保存時の丸め誤差上限', high(saved.corrected.allowance)),
    line('補正後の絶対誤差上限（保存値）', high(saved.corrected.radius), true),
    line('補正から得た物理加熱の保証区間', bounds(q.recovered), true),
    el(
      'p',
      '初期と終端で波面がセル内の任意の位置を独立に取るとき、誤差範囲の中点を引けば、定数補正の中で最悪誤差が最小になります。保証区間は区間演算で元の加熱を囲みます。保存値の上限には、十進の表示値と倍精度で読み直した値の両方の丸めを加えました。',
    ),
    el(
      'p',
      '空間誤差は最終と初期の未解像運動エネルギーの差です。この抵抗更新では、時間誤差と反復誤差はいずれも負です。',
      'scope',
    ),
    el(
      'p',
      '波面の軸方向運動量だけを平均し、成分間抵抗だけを時間離散化しています。残りは解析積分です。保証の対象はこの測定手順です。表示用の標本、物性の誤差、一般の数値流体計算には適用しません。',
    ),
  );
}

function twin(rec, p, q) {
  const b = rec.pair;
  const comparison = box('impactPair');
  const title = ['比熱比 γ', '初回の圧力上昇', '再測定の圧力上昇', '入射加熱'];
  comparison.append(...title.map((name) => el('span', name)));
  const rows = [
    [p.gamma, b.first, rec.repeat, q.incident],
    [p.alternative, b.first, b.repeat, b.incident],
  ];
  for (const [g, x, y, heat] of rows) {
    comparison.append(
      el('strong', fmt(g)),
      el('b', text(x, 9)),
      el('b', text(y, 9)),
      el('b', text(heat, 9)),
    );
  }
  const status = b.guaranteed ? 'この精度で二候補を区別できます' : 'この精度での区別は保証されません';
  return box(
    'impactProof',
    box(
      'impactTitle',
      h('strong', '初回の圧力が一致する二物性の予測'),
      el('span', status, 'tag ' + (b.guaranteed ? 'ok' : 'warn')),
    ),
    box('tableWrap', comparison),
    el(
      'p',
      '入射加熱の差は約 ' +
        text(b.gap) +
        ' です。液体の波動抵抗を ' +
        fmt(p.sweep) +
        ' 倍にして再測定すると、圧力差は約 ' +
        text(b.separation) +
        ' です。測定誤差が ' +
        low(b.noise_threshold) +
        ' 未満なら、二候補の測定範囲は重なりません。',
    ),
  );
}

export function inferenceView(out, impact, p) {
  const { recovery: r, budget: q } = impact;
  if (r.pair) out.append(twin(r, p, q));
  const m = p.observation === 'manual';
  const note = m ? '入力した測定値' : '予測した圧力を中心とする測定';
  out.append(
    box(
      'impactTitle',
      h('strong', '観測に適合し得る入射加熱'),
      el('span', note + '　± ' + fmt(p.noise, 7)),
    ),
  );
  out.append(
    el(
      'p',
      '液体の密度を ' +
        text(impact.state.rho_liquid) +
        ' から ' +
        text(r.density2) +
        ' に変え、気液面の圧力上昇をもう一度測ります。観測値は順に ' +
        text(r.reading1, 9) +
        ' と ' +
        text(r.reading2, 9) +
        ' です。',
    ),
  );
  const band = box('impactBands');
  const [l, u] = r.prior.hull;
  const x = (a) => clamp((a - l) / (u - l), 0, 1) * 100;
  for (const [stage, heading, saved] of [
    [r.prior, '校正時', impact.saved.prior],
    [r.single, '初回測定後', impact.saved.single],
    [r.both, '再測定後', impact.saved.both],
  ]) {
    const rail = box('impactRail');
    for (const range of stage.heats) {
      const mark = el('i');
      mark.style.left = x(range[0]) + '%';
      mark.style.width = x(range[1]) - x(range[0]) + '%';
      mark.title = bounds(range, 10);
      rail.append(mark);
    }
    band.append(el('span', heading), rail, el('b', saved ? '± ' + high(saved.radius) : '候補なし'));
  }
  out.append(
    band,
    el(
      'p',
      '横軸は校正時の範囲 ' +
        bounds(r.prior.hull) +
        ' です。右端は、候補全体を囲む区間の中点を保存した値からの誤差上限です。細い区間は線で示します。',
    ),
  );
  if (r.feasibility === 'unresolved')
    out.append(
      el(
        'p',
        '共通の物性が存在するかは未確定です。下の区間は探索で除外できなかった範囲です。',
        'impactEmpty',
      ),
    );
  if (impact.saved.both) {
    const s = impact.saved.both;
    out.append(line('再測定後の推定値（保存値）', String(s.value) + ' ± ' + high(s.radius), true));
    if (r.feasibility === 'confirmed')
      out.append(el('p', '二つの観測を同時に説明できる物性が存在します。'));
  }
  if (!r.both.gamma.length)
    out.append(
      el(
        'p',
        '二回の測定をともに説明できる物性はありません。入射の校正条件と測定値を確認してください。',
        'impactEmpty',
      ),
    );
  for (const [stage, label] of [
    [r.single, '初回'],
    [r.both, '二回の共通部分'],
  ]) {
    if (!stage.gamma.length) continue;
    out.append(el('h3', label));
    const row = box('impactDetails');
    for (const [i, g] of stage.gamma.entries()) {
      row.append(
        el('span', '候補 ' + (i + 1)),
        el('b', 'γ  ' + bounds(g, 10)),
        el('b', '入射加熱  ' + bounds(stage.heats[i], 10)),
      );
    }
    out.append(row);
  }
  out.append(
    el(
      'p',
      '区間は外側から囲んだものです。端点を含め、区間内の全値が実現できるとは限りません。対象は入射波の加熱に限ります。' +
        (m ? ' 断面と収支には測定前の公称物性を使っています。' : ''),
    ),
  );
}

export function sensorView(out, { sensors: s }) {
  const q = s.bounds;
  const ok = s.status === 'positive';
  const textStatus = ok ? '正値を確認' : s.status === 'inconsistent' ? '入力に矛盾' : '正値は未確定';
  const table = (title, keys) => {
    const col = box('impactBudget', h('strong', title));
    for (const [label, key] of keys) col.append(line(label, bounds(q[key], 9)));
    return col;
  };
  out.append(
    box(
      'impactTitle',
      h('strong', '外壁だけで粘性と滑りを区別できるか'),
      el('span', textStatus, 'tag ' + (ok ? 'ok' : 'warn')),
    ),
    el(
      'p',
      '外壁の同じ点を入射時と時刻 0 に測ると、成分間抵抗を分離できます。液体の粘性と滑りは和だけが決まります。二つを分けるため、入射時の液層間の接合面でも片側の熱流束を測ります。',
    ),
    box(
      'impactGrid',
      box(
        'impactBudget',
        h('strong', '3回の模擬観測'),
        line('① 入射時・外壁', text(s.first, 10)),
        line('② 時刻 0・外壁', text(s.second, 10)),
        line('③ 入射時・接合面', text(s.seam, 10)),
        line('各測定の絶対誤差上限', high(s.noise)),
      ),
      box(
        'impactBudget',
        h('strong', '測定を加えた効果'),
        line('①② 粘性と滑りの和', bounds(q.combined, 8)),
        line('③ 滑り', bounds(q.slip, 8), true),
        line('差から求めた粘性', bounds(q.viscous, 8), true),
        line('①② 初期速度差の半分の二乗', bounds(q.drift_square, 8)),
      ),
    ),
    el(
      'p',
      '観測位置は初期液層の中央 x = D / 2、上層の y = 1 と y = 0⁺ です。y 方向の熱流束を初期液体密度で割っています。各流束の誤差は独立に指定範囲を動けます。',
    ),
    h('h3', '3回の測定と数値処理後の全量から求めた範囲'),
    box(
      'impactGrid',
      table('物理加熱', [
        ['衝撃波', 'shock'],
        ['成分間抵抗', 'drag'],
        ['液体の粘性', 'viscous'],
        ['固体の粘性', 'solid'],
        ['界面の滑り', 'slip'],
      ]),
      table('符号付き誤差', [
        ['空間', 'space'],
        ['時間', 'time'],
        ['反復', 'iteration'],
      ]),
    ),
    el(
      'p',
      '入射波と物性、観測期間、波面のセル内位置、分割数を既知とし、全量に追加の測定誤差がない場合の範囲です。衝撃と空間誤差は既知の条件から計算します。圧力の物性識別とは独立した合成実験です。',
      'scope',
    ),
  );
  if (!ok)
    out.append(
      el(
        'p',
        'この測定精度では熱の正値を保証できません。推定範囲を正の値に切り詰めず表示しています。',
        'impactEmpty',
      ),
    );
}
