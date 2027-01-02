// A counterfactual allocation changes the work and heat together. It never
// edits the saved row. Error guarantees apply only to the exported readings.
import { $, el, h, fmt, boundText } from './util.js';
import { fillRange } from './ui.js';

const mid = ([a, b]) => a + (b - a) / 2;
const number = (v) => fmt(v, 5);
const upper = (x, n = 10) => boundText(x[1], true, n);
const lower = (x, n = 10) => boundText(x[0], false, n);
// A value cut to a few digits, with the bound widened by what was cut off.
export const brief = ({ value, radius }) => {
  const short = Number(value.toPrecision(5));
  return [fmt(value, 5), boundText(radius[1] + Math.abs(value - short), true, 3)];
};
const block = (cls, ...nodes) => {
  const node = h('div', ...nodes);
  node.className = cls;
  return node;
};
const line = (name, value, strong = false) =>
  block('impactLine' + (strong ? ' emph' : ''), el('span', name), el('b', value));
const title = (name, sub) => block('impactTitle', el('strong', name), el('span', sub));

const channels = [
  ['shock', '衝撃波', 'var(--c2)'],
  ['drag', '混ざった二成分のこすれ', 'var(--c1)'],
  ['viscous', '液体の粘り', 'var(--c3)'],
  ['solid', '固体の粘り', 'var(--c5)'],
  ['slip', '液体と固体の境目の滑り', 'var(--c4)'],
];

// Jump to a section that shows one thing well.
function section(label, axis, pos, field) {
  const b = el('button', label, 'soft');
  b.type = 'button';
  b.onclick = () => {
    $('modes').querySelector('[data-key=section]')?.click();
    $('field').value = field;
    $('slice').value = pos * $('slice').max;
    $('axis').value = axis;
    $('axis').dispatchEvent(new Event('change'));
    $('display').scrollIntoView({ block: 'nearest', behavior: 'smooth' });
  };
  return b;
}

function forceBalance(q) {
  const out = el('div');
  const rows = channels.map(([key, label, color]) => {
    const mark = el('i');
    mark.style.background = color;
    const name = h('span', mark, label);
    const amount = el('b', number(mid(q[key])));
    const percent = el('small');
    const bar = el('span');
    bar.style.background = color;
    return { key, bar, amount, percent, tr: block('impactLine', name, percent, amount) };
  });
  const strip = block('impactStrip', ...rows.map((r) => r.bar));
  const total = line('加熱の合計', '', true);
  const work = line('＋ 圧縮の仕事', '');
  out.append(
    title('加熱と仕事の内訳', '見ている時間の全体 · 二成分の合計'),
    strip,
    ...rows.map((r) => r.tr),
    total,
    work,
    line('＝ 内部エネルギーの変化 ＋ 外へ出た量', number(mid(q.storage) + mid(q.exterior)), true),
  );
  const update = (fraction) => {
    const width = mid(q.width);
    const heat = mid(q.total_lower) + fraction * width;
    for (const { key, bar, amount, percent } of rows) {
      const v = key === 'shock' ? mid(q.shock_lower) + fraction * width : mid(q[key]);
      amount.textContent = number(v);
      percent.textContent = fmt((100 * v) / heat, 3) + '%';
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
  const reset = el('button', '元に戻す', 'soft');
  reset.type = 'button';
  const frac = el('output');
  const slider = el('input');
  Object.assign(slider, { type: 'range', min: 1, max: 999999, step: 1, id: 'arcFraction' });
  slider.setAttribute('aria-label', '固体の発熱を上限に対する割合で試す');
  const status = el('span');
  status.role = 'status';
  const note = block('arcTrial', status, reset);
  const readout = block('impactTitle', el('strong', '固体の発熱だけを変えてみる'), frac);
  const limits = block('arcLimits', el('span', '0%'), el('span', '上限の半分'), el('span', '100%'));
  const scene = block(
    'arcCuts',
    section('曲がった境目', 'x', 0.25, 'material'),
    section('波が通った後の圧力', 'x', 0.75, 'pressure'),
    section('気体の渦', 'z', 0.5, 'vorticity'),
    section('固体のゆがみ', 'z', 0.5, 'strain'),
  );
  right.append(
    readout,
    slider,
    limits,
    note,
    el(
      'p',
      '動かしても、上の図の圧力・温度・流れは変わりません。変わるのは、加熱と仕事の分け方だけです。だから測定だけでは、どの材料かを見分けられません。',
    ),
    line('加熱の合計がとり得る範囲', lower(q.total_lower, 5) + ' 〜 ' + upper(q.total_upper, 5), true),
    line('範囲の真ん中', brief(arc.printed.total)[0]),
    line('真ん中を答えにしたときの誤差の上限', brief(arc.printed.total)[1]),
    scene,
  );
  const draw = (x, preview) => {
    reset.disabled = !preview;
    status.textContent = preview ? '試している値' : '計算したときの値';
    frac.textContent = fmt(100 * x, 4) + '%';
    fillRange(slider);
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
        '見ている時間の一部で、固体が安定であること（強楕円性）を確かめられていません。確かめられた時間は「検査」にあります。',
        'arcWarning',
      ),
    );
  out.append(block('impactGrid arcGrid', ledger.out, right));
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
      '対象はこの解析解の材料則による不確かさです。任意の流れの計算誤差や、空間・時間離散化、反復停止の誤差はここでは評価していません。',
    ),
  );
}
