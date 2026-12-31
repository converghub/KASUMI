import { $, h, el, fmt, boundText, show, checkedFile, saveFile, toast, request } from './util.js';

import { encounterCard } from './encounter.js';

// Every frame has its own ledger. Keep the loaded frame during asynchronous seeks.
const views = new WeakMap();
const swatches = ['#c6761b', '#247bab', '#15907f', '#bb553d', '#7261b0'];
const interval = (q, digits = 10) =>
  '[' + boundText(q.lo, false, digits) + ', ' + boundText(q.hi, true, digits) + ']';
// Keep compact labels inside the directed ten-digit interval, even
// for one-sided shock bounds with the estimate at the lower end.
export function estimate(q, digits = 5) {
  for (let d = digits; d < 10; d++) {
    const shown = Number(q.value.toPrecision(d));
    if (q.lo < shown && shown < q.hi) return fmt(q.value, d);
  }
  return fmt(q.value, 10);
}
const polarity = (q) =>
  q.lo > 0 ? '正' : q.hi < 0 ? '負' : q.hi === 0 && q.lo === 0 ? 'ゼロ' : '符号未確定';
const upper = (q, n = 6) => boundText(q, true, n);

function fieldLink(key, label) {
  const b = el('button', label);
  b.type = 'button';
  b.dataset.reading = key;
  b.title = '分布を表示　' + label;
  b.onclick = () => {
    const field = $('field');
    field.value = field.value === key ? 'overview' : key;
    field.dispatchEvent(new Event('change'));
  };
  return b;
}

function formRow(key, label, k) {
  const b = fieldLink(key);
  const line = el('span', null, 'cgTrack');
  const part = el('i');
  const val = el('output');
  b.className = 'cgLine';
  b.append(el('span', label), line, val);
  const signed = k >= 5;
  if (signed) line.classList.add('cgSigned');
  line.append(part);
  const update = (q, scale, field) => {
    const width = ((signed ? 50 : 100) * Math.abs(q.value)) / (scale || 1);
    const color = !signed ? swatches[k] : q.lo > 0 ? '#ac591f' : q.hi < 0 ? '#2267a7' : '#79858e';
    part.style.width = width + '%';
    part.style.left = (signed ? 50 : 0) - (q.value < 0 ? width : 0) + '%';
    part.style.background = color;
    b.style.setProperty('--swatch', color);
    b.title =
      label + '　' + interval(q) + (signed ? '　' + polarity(q) : '') + '　クリックで分布を表示';
    b.setAttribute('aria-pressed', String(key === field));
    val.textContent = (signed && q.value > 0 ? '+' : '') + estimate(q);
    if (signed) val.classList.toggle('cgIndeterminate', polarity(q) === '符号未確定');
    val.title = b.title;
  };
  return { node: b, update };
}

function lineHeading(title, legend) {
  const line = h('div', el('strong', title), el('small', legend));
  line.className = 'cgLineHead';
  return line;
}

function summaryCell(box, label, value, title) {
  box.firstChild.textContent = label;
  box.lastChild.textContent = value;
  box.title = title;
}

function live(grid) {
  const panel = $('liveGrid');
  const clock = el('span');
  const back = fieldLink('overview', '全体像');
  back.className = 'cgOverview';
  const head = h('div', el('h3', '熱収支'), clock, back);
  head.className = 'cgHead';
  const rows = grid.channels.map(([key, label], k) => formRow(key, label, k));
  const total = el('strong');
  const totalLine = h('div', el('span', '合計'), total);
  totalLine.className = 'cgTotal';
  const note = el('small', null, 'cgNote');
  const fields = ['vorticity', 'strain', 'velocity_bound', 'displacement_bound'].map((key, k) =>
    fieldLink(key, ['気体渦度', '固体ひずみ', '速度誤差上限', '変位誤差上限'][k]),
  );
  for (const b of fields) b.append(el('b'));
  const tools = h('div', ...fields);
  tools.className = 'cgTools';
  const heatHead = lineHeading('物理加熱', '5項 · 全域積分');
  const errorHead = lineHeading('数値差', '3項 · 左が負');
  const nodes = rows.map((r) => r.node);
  panel.replaceChildren(
    head,
    heatHead,
    ...nodes.slice(0, 5),
    totalLine,
    errorHead,
    ...nodes.slice(5),
    note,
    tools,
  );
  const summary = $('summary').children;
  return (s, field) => {
    clock.textContent = 't = ' + fmt(s.time, 4);
    back.setAttribute('aria-pressed', String(field === 'overview'));
    const mx = Math.max(...s.channels.slice(5).map((x) => Math.abs(x.value)));
    rows.forEach((r, k) => r.update(s.channels[k], k < 5 ? s.total.value : mx, field));
    total.textContent = estimate(s.total, 7);
    total.title = interval(s.total);
    const ambiguous = s.channels.slice(5).some((q) => polarity(q) === '符号未確定');
    note.textContent = ambiguous
      ? '◇ 区間が0を含み、符号は未確定です。'
      : '項目を押すと分布に切り替わります。';
    const text = [
      fmt(s.curl, 4),
      fmt(s.strain, 4),
      upper(s.reported.velocity, 4),
      upper(s.reported.displacement, 4),
    ];
    fields.forEach((b, k) => {
      b.setAttribute('aria-pressed', String(b.dataset.reading === field));
      b.lastChild.textContent = text[k];
    });
    summaryCell(summary[0], '物理加熱の推定値', String(s.total.value), interval(s.total));
    summaryCell(summary[1], '加熱合計の誤差上限', upper(s.total.radius), String(s.total.radius));
    summaryCell(summary[2], '停止時の読み値', String(s.stopped), String(s.stopped));
    summaryCell(summary[3], '停止値の総誤差上限', upper(s.net_error), String(s.net_error));
    panel.dataset.step = s.step;
    panel.dataset.field = field;
  };
}

export function attachGrid(report) {
  const grid = report.coupled;
  show('liveGrid', Boolean(grid));
  $('stageView').classList.toggle('cgStage', Boolean(grid));
  if (!grid) {
    $('liveGrid').replaceChildren();
    return;
  }
  views.set(grid, { refresh: live(grid) });
  syncGrid(grid, grid.samples.length - 1, 'overview');
}

export function syncGrid(grid, i, field) {
  const state = views.get(grid);
  if (!state) return;
  const s = grid.samples[i];
  Object.assign(state, { s, field });
  state.refresh(s, field);
  if (state.out?.isConnected) state.refreshDetail(s, field);
}

function csvLink(id, file, label) {
  const link = el('button', label, 'soft');
  link.dataset.csv = file;
  link.onclick = async () => {
    link.disabled = true;
    try {
      const response = await fetch(id + '/' + file, { redirect: 'error' });
      const data = await checkedFile(response, false);
      if (link.isConnected) saveFile(data, file);
    } catch (err) {
      if (link.isConnected) toast('保存できません。' + err.message);
    } finally {
      link.disabled = false;
    }
  };
  return link;
}

function ledger(grid, id, root) {
  const title = el('h3');
  const header = h(
    'div',
    title,
    csvLink(id, 'coupled-heat.csv', '収支 CSV'),
    csvLink(id, 'coupled-motion.csv', '運動 CSV'),
  );
  header.className = 'cgTableHead';
  const headerRow = h(
    'tr',
    ...['累積量', '推定値', '保証区間', '符号'].map((name) => el('th', name)),
  );
  const body = el('tbody');
  const wrap = h('div', h('table', h('thead', headerRow), body));
  wrap.className = 'tableWrap cgTable';
  const rows = grid.channels.map(([k, label]) => {
    const button = fieldLink(k, label);
    const tr = h('tr', h('td', button), el('td'), el('td'), el('td'));
    body.append(tr);
    return { button, tr };
  });
  rows[5].tr.className = 'cgBreak';
  const eq = el('p', null, 'cgEquation');
  const scope = el('p', null, 'scope');
  root.append(
    header,
    eq,
    scope,
    wrap,
    el(
      'p',
      '面積積分差は4点照射から指定の積分則への変更分です。時間離散化差は中点法と衝撃加熱の標本化を合わせた量です。反復停止差は残差の仕事を含みます。各図の色は共有する熱や差をセルに配分した目安です。',
    ),
    el(
      'p',
      '推定値は短く丸めています。判定には外向きに丸めた区間を使用してください。CSVには初期状態から終端まで、保存した全段が含まれます。',
    ),
  );
  return (s, field) => {
    title.textContent = '第' + s.step + '段の収支　t = ' + fmt(s.time, 5);
    eq.textContent = '停止値 ＝ 物理加熱の合計 ＋ 面積積分差 ＋ 時間離散化差 ＋ 反復停止差';
    scope.textContent =
      '同じ格子での物理加熱は ' +
      interval(s.total) +
      ' です。停止値 ' +
      String(s.stopped) +
      ' からのずれは ' +
      upper(s.net_error, 10) +
      ' 以下です。連続体の空間離散化誤差は含みません。';
    rows.forEach(({ tr, button }, k) => {
      const q = s.channels[k];
      button.setAttribute('aria-pressed', String(field === grid.channels[k][0]));
      const cells = tr.cells;
      cells[1].textContent = estimate(q, 7);
      cells[1].title = String(q.value);
      cells[2].textContent = interval(q);
      cells[3].textContent = k < 5 ? (q.lo > 0 ? '正' : q.hi === 0 ? 'ゼロ' : '非負') : polarity(q);
      cells[3].classList.toggle('cgUncertain', cells[3].textContent === '符号未確定');
    });
  };
}

function envelopes(grid, root) {
  const time = el('h3');
  const table = h(
    'table',
    h(
      'thead',
      h('tr', el('th', '比較対象'), el('th', '法線速度の誤差上限'), el('th', '法線変位の誤差上限')),
    ),
  );
  const rows = [
    '停止値 → 目標の時間連続解',
    '補正値 → 目標の時間連続解',
    '停止値 → 中点法の厳密解',
  ].map((s, i) => {
    const tr = h('tr', el('td', s), el('td'), el('td'));
    table.append(tr);
    return { tr, prefix: ['', 'corrected_', 'midpoint_'][i] };
  });
  const wrap = h('div', table);
  wrap.className = 'tableWrap cgTable';
  const raw = el('p', null, 'scope');
  const tools = h(
    'div',
    fieldLink('velocity_bound', '速度誤差の上限を見る'),
    fieldLink('displacement_bound', '変位誤差の上限を見る'),
  );
  tools.className = 'cgTableHead';
  root.append(
    time,
    raw,
    wrap,
    tools,
    el(
      'p',
      '全ての内部面に対する同時上限です。場の表示では各セルに接する6面で最大の上限を採ります。セル中心の速度ベクトルの大きさや熱の分布に対する局所上限ではありません。',
    ),
    el(
      'p',
      '目標は各面4点の照射を使い、圧力節点を線形に補間する同じ格子の運動です。変形は微小、入射波面は指定です。連続体の空間誤差、形状の格子化誤差、非線形な反射波の物理誤差は含みません。',
    ),
    el(
      'p',
      grid.dof.toLocaleString('ja-JP') +
        ' 面 · ' +
        grid.rows.toLocaleString('ja-JP') +
        ' 行 · ' +
        grid.order +
        ' 次再構成 · ' +
        grid.bits +
        ' ビットで平方根を切り上げ',
    ),
    el(
      'p',
      'Lean 定理　' +
        grid.theorem +
        '。記録の再検査ではCAEが全時刻を再計算します。Leanでの独立照合には結果一式の coupled-grid.txt を使います。',
    ),
  );
  return (s, field) => {
    time.textContent = '面ごとの誤差上限　t = ' + fmt(s.time, 5);
    raw.textContent =
      '水面の最大変位 ' +
      fmt(s.surface, 6) +
      '　固体の最大垂直ひずみノルム ' +
      fmt(s.strain, 6) +
      '　入射圧を受けている気固界面 ' +
      s.contacts +
      ' 面';
    for (const { tr, prefix } of rows) {
      tr.cells[1].textContent = upper(s.reported[prefix + 'velocity'], 10);
      tr.cells[2].textContent = upper(s.reported[prefix + 'displacement'], 10);
    }
    for (const b of tools.children)
      b.setAttribute('aria-pressed', String(field === b.dataset.reading));
  };
}

export function gridDetail(out, grid, id, mode) {
  const state = views.get(grid);
  const root = el('div', null, 'cgDetail');
  out.append(root);
  state.out = root;
  if (mode === 'encounter') {
    state.refreshDetail = encounterCard(
      root,
      grid,
      (i) => {
        $('viewport').dispatchEvent(new CustomEvent('encounter', { detail: { grid, i } }));
      },
      () => request(id + '/contact', undefined, true),
    );
  } else state.refreshDetail = mode === 'bound' ? envelopes(grid, root) : ledger(grid, id, root);
  state.refreshDetail(state.s, state.field);
}
