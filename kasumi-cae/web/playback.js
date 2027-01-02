import {
  $,
  el,
  icons,
  icon,
  setText,
  show,
  option,
  setPressed,
  pressed,
  fmt,
  boundText,
  clamp,
  ctx2d,
} from './util.js';
import { backdrop, colors } from './scene.js';
import { encounterCard } from './encounter.js';
import { drawCoupled, volume } from './coupled_scene.js';

const record = JSON.parse($('record').textContent);
$('record').remove();
const { grid, frames, fields, quality } = record;
const last = frames.length - 1;
const canvas = $('viewport');
const upper = (x, n = 7) => boundText(x, true, n);
const interval = (q) => '[' + boundText(q.lo, false, 9) + ', ' + upper(q.hi, 9) + ']';
const sign = (q) =>
  q.lo > 0 ? '正' : q.hi < 0 ? '負' : q.lo === 0 && q.hi === 0 ? 'ゼロ' : '符号未確定';
const heatColors = ['#c6761b', '#247bab', '#15907f', '#bb553d', '#7261b0'];

function metadata() {
  icons();
  setText(
    'model',
    2 * grid.n + ' × ' + grid.n + ' × ' + grid.n + ' 格子　' + frames.length + ' 時刻',
  );
  setText('parameters', '基準相対マッハ数 ' + record.mach + '　初期渦の強さ ' + record.swirl);
  setText(
    'quality',
    '計算の検査 ' +
      (quality.count - quality.missed.length) +
      ' / ' +
      quality.count +
      (quality.passed ? ' 達成' : ' 未達あり'),
  );
  $('quality').classList.toggle('missed', !quality.passed);
  show('missed', !quality.passed);
  setText('missed', '未達の検査　' + quality.missed.join('、'));
  setText('scope', record.scope);
  for (const note of record.notes) $('notes').append(el('li', note));
  setText(
    'sources',
    '作成時に数値記録と保存した場を再計算して照合しました。' +
      (record.sourceMatch ? '' : '計算時と照合時でソースの版が異なります。') +
      'この画面では保存済みの値を表示します。Lean の再検査は含みません。',
  );
  setText('theorem', grid.theorem);
  setText('digest', record.digest);
  if (grid.four) setText('incident', '入射衝撃波（4点平均）');
  option($('field'), '三相の運動', 'overview');
  for (const [key, label] of fields) option($('field'), label, key);
  $('frame').max = last;
}

// Decompress just the requested time. Use the same binary64 packet as
// the desktop viewer, followed by the additional fields in display order.
async function inflate(encoded) {
  const source = Uint8Array.from(atob(encoded), (c) => c.charCodeAt(0));
  // Keep bytes in memory. WebKit treats a Blob stream as I/O in offline mode.
  const stream = new Response(source).body.pipeThrough(new DecompressionStream('gzip'));
  return new Response(stream).arrayBuffer();
}
async function unpack(i) {
  const bytes = await inflate(frames[i]);
  const cells = 2 * grid.n ** 3;
  const size = fields.length * cells * Float64Array.BYTES_PER_ELEMENT;
  const base = volume(bytes.slice(0, -size));
  const values = new Float64Array(bytes.slice(-size));
  if (base.time !== grid.samples[i].time || base.n !== grid.n)
    throw Error('記録時刻または格子が一致しません。');
  return { base, values, cells };
}

function entry([key, label], k) {
  const signed = k >= 5;
  const b = el('button', null, 'entry');
  b.dataset.field = key;
  const line = el('span', null, signed ? 'track signed' : 'track');
  const bar = el('i');
  const value = el('b');
  const status = el('small');
  const limits = el('span', null, 'interval');
  const detail = el('span', null, 'detail');
  detail.append(status, limits);
  line.append(bar);
  b.append(el('span', label), line, value, detail);
  $(signed ? 'errors' : 'heat').append(b);
  return (q, scale) => {
    const direction = sign(q);
    const width = (Math.abs(q.value) / (scale || 1)) * (signed ? 50 : 100);
    bar.style.left = (signed ? 50 : 0) - (q.value < 0 ? width : 0) + '%';
    bar.style.width = width + '%';
    bar.style.background = !signed
      ? heatColors[k]
      : q.lo > 0
        ? '#ac591f'
        : q.hi < 0
          ? '#2267a7'
          : '#79858e';
    value.textContent = (signed && q.value > 0 ? '+' : '') + fmt(q.value, 9);
    limits.textContent = interval(q);
    status.textContent = signed ? direction : q.lo > 0 ? '正' : q.hi === 0 ? 'ゼロ' : '非負';
    status.classList.toggle('uncertain', signed && direction === '符号未確定');
    b.title = '分布を表示　' + label + '　推定値 ' + q.value;
  };
}
const rows = grid.channels.map(entry);

function ledger(s) {
  refreshSite(s);
  setText('time', 't = ' + fmt(s.time, 6));
  setText('step', s.step + ' / ' + grid.samples[last].step + ' 段');
  setText('sum', fmt(s.total.value, 9));
  setText('total', interval(s.total));
  const errors = s.channels.slice(5);
  const scale = Math.max(...errors.map((q) => Math.abs(q.value)));
  rows.forEach((update, k) => update(s.channels[k], k < 5 ? s.total.value : scale));
  setText(
    'uncertain',
    errors.some((q) => sign(q) === '符号未確定')
      ? '「符号未確定」は区間が0を含む項です。'
      : '項目を選ぶとセルごとの分布を表示します。',
  );
  setText('velocity', upper(s.reported.velocity));
  setText('displacement', upper(s.reported.displacement));
  // Do not round the two centres used for the reported radii.
  setText('center', String(s.total.value));
  setText('radius', upper(s.total.radius, 10));
  setText('stopped', String(s.stopped));
  setText('net', upper(s.net_error, 10));
  setText('surface', fmt(s.surface, 5));
  setText('strain', fmt(s.strain, 5));
  setText('curl', fmt(s.curl, 5));
  setText('contacts', s.contacts + ' 面');
}

const camera = () => ({ yaw: -0.63, pitch: 0.36, zoom: 1 });
let view = camera();
let current, field, pick;
let index = -1;
let revision = 0;
let timer;

function draw() {
  if (!field || canvas.clientWidth === 0) return;
  // A saved scene should return to the same pixels after a camera reset.
  const env = ctx2d(canvas, { willReadFrequently: true });
  backdrop(env.c, env.w, env.h);
  show('probe', false);
  const overview = field.field === 'overview';
  const amplify = Number($('gain').value);
  const lines = pressed('lines') && overview;
  pick = drawCoupled(env, field, { ...view, amplify, lines, mesh: pressed('mesh') });
  $('lines').disabled = !overview;
  show('flow', lines);
  const gain = amplify === 0 ? '参照形状' : amplify === 1 ? '実寸' : '変位のみ ' + amplify + ' 倍';
  setText(
    'hint',
    (overview ? '' : '各視線の最大絶対値を符号付きで表示 · ') + gain + ' · ドラッグで回転',
  );
}

function selectField() {
  if (!current) return;
  const key = $('field').value;
  const { base, values, cells } = current;
  const k = fields.findIndex(([name]) => name === key);
  field = base;
  if (k >= 0) {
    const v = values.subarray(k * cells, (k + 1) * cells);
    const palette = colors(key, v);
    field = { ...base, field: key, values: v, palette };
    $('gradient').style.background = palette.gradient;
    setText('low', boundText(palette.lo, false, 5));
    setText('high', upper(palette.hi, 5));
  }
  show('legend', k >= 0);
  show('phases', k < 0);
  setPressed('overview', k < 0);
  for (const b of document.querySelectorAll('button[data-field]')) {
    b.setAttribute('aria-pressed', String(b.dataset.field === key));
  }
  draw();
  canvas.dataset.field = key;
}

function pause() {
  clearTimeout(timer);
  setPressed('play', false);
  $('play').replaceChildren(icon('play'), '再生');
}

async function seek(i) {
  const token = ++revision;
  $('frame').value = i;
  try {
    const data = await unpack(i);
    if (token !== revision) return;
    current = data;
    index = i;
    show('status', false);
    show('app');
    ledger(grid.samples[i]);
    selectField();
    canvas.dataset.step = grid.samples[i].step;
    if (pressed('play')) {
      if (i === last) pause();
      else timer = setTimeout(() => seek(i + 1), 135);
    }
  } catch (error) {
    if (token !== revision) return;
    pause();
    show('app', false);
    setText('status', '保存したデータを表示できません。' + error.message);
    show('status');
  }
}

function probe(e) {
  if (!pick) return;
  const result = pick(e.offsetX, e.offsetY);
  show('probe', Boolean(result));
  if (!result) return;
  const pop = $('probe');
  const v = field.field.endsWith('_bound') ? upper(result.value) : fmt(result.value);
  pop.textContent =
    result.position +
    '\n' +
    (field.field === 'overview' ? '速さ' : $('field').selectedOptions[0].textContent) +
    '　' +
    v;
  pop.style.left = clamp(e.offsetX + 12, 4, canvas.clientWidth - pop.offsetWidth - 5) + 'px';
  pop.style.top = clamp(e.offsetY + 12, 4, canvas.clientHeight - pop.offsetHeight - 5) + 'px';
}

function rotate(yaw, pitch) {
  view.yaw += yaw;
  view.pitch = clamp(view.pitch + pitch, -1.5, 1.5);
  draw();
}

function controls() {
  $('frame').oninput = () => {
    pause();
    seek(Number($('frame').value));
  };
  $('last').onclick = () => {
    pause();
    seek(last);
  };
  $('play').onclick = () => {
    if (pressed('play')) return pause();
    setPressed('play', true);
    setText('play', '一時停止');
    seek(index === last ? 0 : index + 1);
  };
  $('field').onchange = selectField;
  $('gain').onchange = draw;
  $('overview').onclick = () => {
    $('field').value = 'overview';
    selectField();
  };
  for (const b of document.querySelectorAll('button[data-field]')) {
    b.onclick = () => {
      $('field').value = $('field').value === b.dataset.field ? 'overview' : b.dataset.field;
      selectField();
      if (canvas.getBoundingClientRect().top < 0) $('scene').scrollIntoView({ block: 'start' });
    };
  }
  for (const id of ['mesh', 'lines']) {
    $(id).onclick = () => {
      setPressed(id, !pressed(id));
      draw();
    };
  }
  $('fit').onclick = canvas.ondblclick = () => {
    view = camera();
    draw();
  };
  canvas.onkeydown = (e) => {
    const delta = {
      ArrowLeft: [-1, 0],
      ArrowRight: [1, 0],
      ArrowUp: [0, -1],
      ArrowDown: [0, 1],
    }[e.key];
    if (delta) {
      e.preventDefault();
      rotate(delta[0] * 0.15, delta[1] * 0.15);
    }
  };
  let prev;
  canvas.onpointerdown = (e) => {
    if (!e.isPrimary) return;
    show('probe', false);
    canvas.setPointerCapture(e.pointerId);
    prev = [e.clientX, e.clientY];
  };
  canvas.onpointermove = (e) => {
    if (e.isPrimary && prev && canvas.hasPointerCapture(e.pointerId)) {
      rotate((e.clientX - prev[0]) * 0.011, (e.clientY - prev[1]) * 0.01);
      prev = [e.clientX, e.clientY];
    } else if (e.pointerType === 'mouse') probe(e);
  };
  canvas.onpointerleave = () => show('probe', false);
  new ResizeObserver(draw).observe(canvas);
}

const refreshSite = encounterCard(
  $('encounter'),
  grid,
  (i) => {
    pause();
    view = camera();
    $('field').value = 'overview';
    seek(i);
    canvas.scrollIntoView({ block: 'center' });
  },
  () => inflate(record.contact),
);
metadata();
controls();
pause();
seek(last);
