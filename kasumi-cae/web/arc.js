// A counterfactual allocation changes the work and heat together. It never
// edits the saved row. Error guarantees apply only to the exported readings.
import { $, el, h, fmt, boundText } from './util.js';

const mid = ([a, b]) => a + (b - a) / 2;
const number = (v) => fmt(v, 9);
const upper = (x) => boundText(x[1], true, 10);
const lower = (x) => boundText(x[0], false, 10);
const block = (cls, ...nodes) => {
  const node = h('div', ...nodes);
  node.className = cls;
  return node;
};
const line = (name, value, strong = false) =>
  block('impactLine' + (strong ? ' emph' : ''), el('span', name), el('b', value));
const title = (name, sub) => block('impactTitle', el('strong', name), el('span', sub));

const channels = [
  ['shock', '衝撃波', '#075e71'],
  ['drag', '成分間の抵抗', '#0b9882'],
  ['viscous', '液体の粘性', '#72c7ab'],
  ['solid', '固体の粘性', '#eda248'],
  ['slip', '液固面の滑り', '#ad5774'],
];

function section(label, axis, pos, field) {
  const b = el('button', label);
  b.type = 'button';
  b.onclick = () => {
    $('field').value = field;
    $('slice').value = pos * $('slice').max;
    $('axis').value = axis;
    $('axis').dispatchEvent(new Event('change'));
  };
  return b;
}

function forceBalance(q) {
  const out = el('div');
  const rows = channels.map(([key, label, color]) => {
    const mark = el('i');
    mark.style.backgroundColor = color;
    const name = h('span', mark, label);
    const amount = el('b', number(mid(q[key])));
    const percent = el('small');
    const bar = el('span');
    bar.style.backgroundColor = color;
    return { key, bar, amount, percent, tr: block('impactLine', name, percent, amount) };
  });
  const strip = block('impactStrip', ...rows.map((r) => r.bar));
  const total = line('五項の合計', '', true);
  const work = line('＋ 圧縮仕事', '');
  out.append(
    title('加熱と圧縮仕事', '全観測時間 · 二成分計'),
    strip,
    ...rows.map((r) => r.tr),
    total,
    work,
    line('＝ 内部エネルギー変化 ＋ 正味流出', number(mid(q.storage) + mid(q.exterior)), true),
  );
  const update = (fraction) => {
    const width = mid(q.width);
    const heat = mid(q.total_lower) + fraction * width;
    for (const { key, bar, amount, percent } of rows) {
      const v = key === 'shock' ? mid(q.shock_lower) + fraction * width : mid(q[key]);
      amount.textContent = number(v);
      percent.textContent = fmt((100 * v) / heat, 4) + '%';
      bar.style.width = (100 * v) / heat + '%';
    }
    total.lastChild.textContent = number(heat);
    work.lastChild.textContent = number(mid(q.work_upper) - fraction * width);
  };
  return { out, update };
}

export function arcView(out, arc, parameters) {
  const { budget: q } = arc;
  const ledger = forceBalance(q);
  const right = el('div');
  const reset = el('button', '保存時に戻す');
  reset.type = 'button';
  const frac = el('output');
  const slider = el('input');
  Object.assign(slider, { type: 'range', min: 1, max: 999999, step: 1, id: 'arcFraction' });
  slider.setAttribute('aria-label', '固体の衝撃加熱率を上限に対する割合で試す');
  const status = el('span');
  status.role = 'status';
  const note = block('arcTrial', status, reset);
  const readout = block('impactTitle', el('strong', '固体の衝撃加熱を変える'), frac);
  const limits = block('arcLimits', el('span', '0%'), el('span', '上限の50%'), el('span', '100%'));
  const scene = block(
    'arcCuts',
    section('上流の円弧', 'x', 0.25, 'material'),
    section('下流の圧力', 'x', 0.75, 'pressure'),
    section('渦度 z', 'z', 0.5, 'vorticity'),
    section('固体の変形', 'z', 0.5, 'strain'),
  );
  right.append(
    readout,
    slider,
    limits,
    note,
    el(
      'p',
      '五項と仕事の内訳だけを動かせます。圧力・温度・流速と外部への正味流出は変わりません。試算は保存されません。',
    ),
    line(
      '五項の範囲（端点を除く）',
      '(' + lower(q.total_lower) + ', ' + upper(q.total_upper) + ')',
      true,
    ),
    line('保存した中点', String(arc.printed.total.value)),
    line('中点の絶対誤差上限', upper(arc.printed.total.radius)),
    scene,
  );
  const draw = (x, preview) => {
    reset.disabled = !preview;
    status.textContent = preview ? '試算中 · 近似表示' : '保存条件 · 近似表示';
    frac.textContent = fmt(100 * x, 8) + '%';
    ledger.update(x);
  };
  slider.oninput = () => draw(+slider.value / 1e6, true);
  reset.onclick = () => {
    slider.value = parameters.fraction * 1e6;
    draw(parameters.fraction, false);
  };
  reset.onclick();
  if (!arc.within_horizon)
    out.append(
      el(
        'p',
        '観測時間の一部で固体の強楕円性を未確認です。検査欄で保証時間を確認できます。',
        'arcWarning',
      ),
    );
  out.append(block('impactGrid arcGrid', ledger.out, right));
  if (arc.state.weight) {
    const s = arc.state;
    const full = arc.reinforcement === 'certified';
    const info = h(
      'details',
      el(
        'summary',
        (full ? '全期間補強' : '基準材') +
          '　w ≈ ' +
          number(mid(s.weight)) +
          '　／　強楕円性の保証時間幅 ≥ ' +
          lower(s.horizon) +
          (arc.within_horizon ? '　観測区間 0 < t < ' + String(parameters.duration) + ' を保証' : ''),
      ),
      line('基準材で保証できる時間幅 ≥', lower(s.unit_horizon)),
      line('選択した材料の横せん断試験剛性 2wk ≈', number(mid(s.transverse_stiffness))),
      line('粘性が消える時刻 ν/k ≥', lower(s.viscous_limit)),
      full
        ? line('変形とエントロピーに対する強楕円性 ≥', lower(s.certified_mixed_margin), true)
        : line('全期間を保証する十分な補強係数 w', upper(s.certified_weight)),
      el(
        'p',
        '保証は開時間区間に対するものです。変形とエントロピーに対する材料の局所的な性質を調べています。',
      ),
    );
    info.className = 'arcMaterial';
    info.open = full;
    out.append(info);
  }
}

export function arcBounds(out, arc) {
  const { budget: q, printed, state } = arc;
  out.append(
    el(
      'p',
      '圧力・温度などを同じに保つ安定な固体の状態式を動かしたときの限界です。開区間の端を外向きに表示しています。中点は保存値で、絶対誤差上限に丸めを含みます。',
      'scope',
    ),
  );
  const cells = block('arcBounds');
  for (const [k, label] of [
    ['total', '五項合計'],
    ['shock', '衝撃加熱'],
    ['work', '圧縮仕事'],
  ]) {
    const p = printed[k];
    cells.append(
      block(
        '',
        title(label, '端点を除く'),
        line('下限', lower(q[k + '_lower'])),
        line('上限', upper(q[k + '_upper'])),
        line('保存中点', String(p.value), true),
        line('絶対誤差上限', upper(p.radius), true),
        line('うち丸めの余裕', upper(p.allowance)),
      ),
    );
  }
  out.append(
    cells,
    line('固体の衝撃加熱率の上限（力学・熱力学の小さい方）', upper(state.cap)),
    el(
      'p',
      '五項合計と圧縮仕事は同じ量だけ逆向きに動きます。両者を足したときにこの不確かさは消えます。表示格子の解像度とは独立です。',
    ),
    el(
      'p',
      arc.survey
        ? 'この欄には固体の材料則による不確かさを示します。比較計算の空間・時間・反復の誤差は「八項の復元」で調べられます。'
        : '対象はこの解析解の材料則による不確かさです。任意の流れの計算誤差や、空間・時間離散化、反復停止の誤差はここでは評価していません。',
    ),
  );
}
