import {
  $,
  el,
  h,
  setText,
  setPressed,
  option,
  show,
  request,
  modelNames,
  modelDim,
  icons,
  icon,
  fmt,
  units,
  settings,
  loadSettings,
  keep,
} from './util.js';
import { tabThumb, slide, pretty, menu, togglePopover, toast, hints, commander, dismissable } from './ui.js';
import { topics, cards, kindTexts, titleOf, shortName, shown as inUnits, plainStep } from './guide.js';
import { Inspector, presetValues } from './input.js';
import { Viewer, download } from './view.js';
import { Results } from './results.js';
import { openThermo } from './thermo.js';

let specs,
  inspector,
  viewer,
  results,
  rows = [],
  current = null,
  finished,
  version = 0,
  poll,
  watched = new Set(),
  shown = {};
// The example on the stage of the first screen, and the last one of each topic.
let topic = 'aero';
const chosen = {};
const compact = matchMedia('(max-width: 1040px)');
const roomy = matchMedia('(min-width: 1560px)');
const stamp = (r) =>
  new Date(r.case.created).toLocaleString('ja-JP', {
    month: '2-digit',
    day: '2-digit',
    hour: '2-digit',
    minute: '2-digit',
  });
const state = (r) =>
  ({
    done: r.quality?.passed ? '検査に合格' : '検査 ' + r.quality?.missed.length + ' 件が未達',
    error: '計算できませんでした',
    running: Math.floor(r.fraction * 100) + '% 計算中',
    queued: '待機中',
    cancelled: '中止',
  })[r.state];
// The precision workspace owns the three-phase grid and its contact viewer.
const historyNames = { ...modelNames, coupled: '三相連成' };
const active = (r) => ['running', 'queued'].includes(r.state);
const tone = (r) => (active(r) ? 'note' : r.quality?.passed ? 'ok' : 'warn');
const find = (id) => rows.find((r) => r.id === id);
function note(err) {
  setText('error', err.message);
  show('error');
  openSetup(true);
}

// ---- views ----------------------------------------------------------------
function view(name, push = true) {
  if (document.body.dataset.view !== name) document.body.dataset.view = name;
  show('home', name === 'home');
  show('work', name === 'work');
  if (name === 'home') {
    current = finished = null;
    viewer.clear();
    document.title = 'KASUMI CAE';
    if (push) remember({ view: 'home' });
    stage();
  }
  $('goHome').classList.toggle('on', name === 'home');
  recent();
}
function remember(to) {
  const now = history.state;
  if (JSON.stringify(now) !== JSON.stringify(to)) history.pushState(to, '');
}
addEventListener('popstate', (e) => {
  const to = e.state || { view: 'home' };
  if (to.run && find(to.run)) focusRun(to.run, true, false);
  else if (to.kind) plan(to.kind, to.index, false);
  else view('home', false);
});
function openSetup(on) {
  document.body.classList.toggle('noSetup', !on);
  setPressed('toggleSetup', on);
  $('toggleSetup').lastElementChild.textContent = on ? '条件を閉じる' : '条件を変える';
}
// The figure keeps the whole width unless the window is wide, or the person
// left the conditions open the last time.
const asLeft = () => !compact.matches && (settings.panel ? settings.panel === 'open' : roomy.matches);
function pressSetup(on) {
  openSetup(on);
  if (!compact.matches) keep('panel', on ? 'open' : 'closed');
}
// An example with its conditions open and nothing computed yet.
function plan(kind, index, push = true) {
  current = finished = null;
  viewer.clear();
  view('work');
  inspector.select(kind, index);
  for (const id of ['readings', 'opening', 'progressArea', 'series', 'edited', 'reuse', 'share']) show(id, false);
  const [, title, text, , file] = cards[kind].find((c) => c[0] === index);
  setText('title', topics[kind][0]);
  setText('blankTitle', file ? '形のファイルを選んでください' : title);
  setText(
    'blankText',
    file
      ? text + '右の欄でファイルを選んで「この条件で計算」を押すと、ここに結果が出ます。'
      : '右の欄で条件を決めて「この条件で計算」を押すと、ここに結果が出ます。',
  );
  $('blankPicture').src = picture(kind, index);
  show('blank');
  openSetup(true);
  $('result').scrollTop = 0;
  document.title = modelNames[kind] + ' · KASUMI CAE';
  if (push) remember({ kind, index });
}

// ---- first screen ----------------------------------------------------------
const picture = (kind, index) => 'pic-' + kind + '-' + index + '.webp';
const matches = (r, model, p) =>
  r.case.model === model &&
  !r.case.geometry &&
  !r.case.study &&
  Object.keys(p).every((k) => r.case.parameters[k] === p[k]);
const saved = (model, p) => rows.find((r) => r.state === 'done' && matches(r, model, p));
const twin = (kind, [index, , , , file]) =>
  specs[kind] && !file ? saved(kind, presetValues(specs[kind], index)) : null;
const still = matchMedia('(prefers-reduced-motion: reduce)');
const arrive = (node, delay = 0) =>
  still.matches ||
  node.animate(
    [{ opacity: 0, filter: 'blur(7px)', transform: 'translateY(7px)' }, { opacity: 1, filter: 'blur(0)', transform: 'none' }],
    { duration: 420, delay, easing: 'cubic-bezier(0.22, 1, 0.36, 1)', fill: 'backwards' },
  );
function home() {
  for (const [kind, [question, inside]] of Object.entries(topics)) {
    const words = h('span', el('b', question), el('small', inside));
    words.className = 'words';
    const b = h('button', icon(kind), words);
    b.type = 'button';
    b.className = 'topic';
    b.dataset.type = kind;
    b.onclick = () => pickTopic(kind);
    $('models').append(b);
  }
  tabThumb($('models'));
  tabThumb($('cards'));
  $('poster').onclick = $('begin').onclick = () => begin(topic, chosen[topic]);
  $('plan').onclick = () => plan(topic, chosen[topic]);
  // Up and down change the topic, left and right the example, Return starts.
  document.addEventListener('keydown', (e) => {
    if (document.body.dataset.view !== 'home' || e.defaultPrevented || e.metaKey || e.ctrlKey || e.altKey) return;
    if (document.querySelector('dialog[open], .pop') || e.target.matches('input, select, textarea')) return;
    const kinds = Object.keys(topics),
      list = cards[topic].map((c) => c[0]);
    const step = (all, at, by) => all[(all.indexOf(at) + by + all.length) % all.length];
    const by = { ArrowDown: 1, ArrowUp: -1, ArrowRight: 1, ArrowLeft: -1 }[e.key];
    if (!by) {
      if (e.key === 'Enter' && e.target === document.body) $('begin').click();
      return;
    }
    e.preventDefault();
    const held = $('models').contains(e.target) || $('cards').contains(e.target);
    if (e.key === 'ArrowDown' || e.key === 'ArrowUp') pickTopic(step(kinds, topic, by));
    else pickSample(step(list, chosen[topic], by));
    if (held) document.querySelector((e.key.endsWith('t') ? '#cards' : '#models') + ' .on')?.focus();
  });
  pickTopic(topic);
}
function pickTopic(kind) {
  topic = kind;
  chosen[kind] ??= cards[kind][0][0];
  for (const b of $('models').querySelectorAll('button')) mark(b, b.dataset.type === kind);
  slide($('models'));
  const thumb = $('cards').querySelector('.thumb');
  $('cards').replaceChildren(
    thumb,
    ...cards[kind].map((c, i) => {
      const img = el('img');
      Object.assign(img, { src: picture(kind, c[0]), alt: '', draggable: false });
      const b = h('button', img, el('span', c[1]));
      b.type = 'button';
      b.className = 'card';
      b.dataset.card = kind + '-' + c[0];
      // A second press on the chosen example starts it.
      b.onclick = () => (chosen[topic] === c[0] ? $('begin').click() : pickSample(c[0]));
      arrive(b, 26 * i);
      return b;
    }),
  );
  pickSample(chosen[kind]);
}
const mark = (b, on) => {
  b.classList.toggle('on', on);
  b.setAttribute('aria-pressed', String(on));
  b.tabIndex = on ? 0 : -1;
};
function pickSample(index) {
  chosen[topic] = index;
  for (const b of $('cards').querySelectorAll('button')) mark(b, b.dataset.card === topic + '-' + index);
  slide($('cards'));
  stage(true);
}
// The large picture with its words. Called again when results come in.
function stage(fresh = false) {
  const card = cards[topic].find((c) => c[0] === chosen[topic]);
  if (!card || !specs) return;
  const [index, title, text, hue, file] = card;
  const go = file ? 'ファイルを選ぶ' : topic === 'thermo' ? '範囲を見る' : twin(topic, card) ? '結果を見る' : '計算して見る';
  $('begin').lastElementChild.textContent = go;
  show('plan', topic !== 'thermo' && !file);
  if (!fresh) return;
  setText('sampleTitle', title);
  setText('sampleText', text);
  arrive($('sampleTitle'));
  arrive($('sampleText'), 40);
  const box = $('poster'),
    img = el('img');
  Object.assign(img, { src: picture(topic, index), alt: '', draggable: false });
  const note = el('span', hue, 'hue'),
    round = h('span', icon('play'));
  round.className = 'start';
  const face = h('span', img, note, round);
  face.className = 'face';
  face.dataset.of = topic + '-' + index;
  // Swap the pictures only after the new one can be drawn.
  img.decode().catch(() => {}).then(() => {
    if (face.dataset.of !== topic + '-' + chosen[topic]) return;
    const old = [...box.children];
    box.append(face);
    if (still.matches || !old.length) return old.forEach((n) => n.remove());
    const ease = { duration: 560, easing: 'cubic-bezier(0.22, 1, 0.36, 1)' };
    face.animate([{ opacity: 0, filter: 'blur(18px)', scale: 1.05 }, { opacity: 1, filter: 'blur(0)', scale: 1 }], ease);
    for (const n of old) {
      n.animate([{ opacity: 1 }, { opacity: 0 }], { ...ease, fill: 'forwards' }).onfinish = () => n.remove();
      setTimeout(() => n.remove(), 700);
    }
  });
}
async function begin(kind, index) {
  if (kind === 'thermo') return openThermo(index);
  const card = cards[kind].find((c) => c[0] === index),
    done = twin(kind, card);
  if (done) return focusRun(done.id, true);
  plan(kind, index, Boolean(card[4]));
  if (card[4]) return;
  // Answer the click at once; the server confirms the job a moment later.
  show('blank', false);
  openSetup(asLeft());
  backdrop(picture(kind, index));
  progress('準備中', '計算を始めています', 0);
  show('stop', false);
  if (!(await submit()) && !current) {
    show('progressArea', false);
    show('blank');
  }
}
// The picture behind the progress ring: the example, or the last result.
function backdrop(src) {
  const img = $('progressPicture');
  img.hidden = !src;
  if (src && img.getAttribute('src') !== src) img.src = src;
}
function progress(words, step, fraction, going = true) {
  const [doing, far] = going ? plainStep(step) : [step];
  setText('waiting', words);
  setText('stage', doing);
  $('stage').title = step;
  setText('percent', Math.floor(fraction * 100) + '%');
  setText('hint', (far ? far + '。' : '') + '終わると、ここに結果が出ます。待つ間にほかの結果も見られます。');
  $('progress').value = fraction;
  $('arc').style.strokeDashoffset = 100 - 100 * fraction;
  $('progressArea').classList.remove('stopped');
  for (const id of ['progressArea', 'progress', 'stop']) show(id);
  show('retry', false);
}
// The place of the coming result, with its small picture if there is one.
function opening(row) {
  const frame = $('opening').lastElementChild;
  const deep = modelDim(row.case.model, row.case.parameters) === 3;
  frame.style.height = (deep ? Math.min(780, Math.max(320, innerHeight * 0.62)) : 372) + 'px';
  frame.replaceChildren();
  if (row.preview) {
    const img = el('img');
    img.src = row.id + '/preview';
    img.alt = '';
    frame.append(img);
  }
  show('opening');
}
// ---- lists ----------------------------------------------------------------
function face(r) {
  if (!r.preview) {
    const box = h('span', icon(r.case.model));
    box.className = 'thumbnail';
    return box;
  }
  const img = el('img');
  img.src = r.id + '/preview';
  img.alt = '';
  img.draggable = false;
  const box = h('span', img);
  box.className = 'thumbnail';
  return box;
}
// Rebuild a list only if something in it changed.
function fresh(name, value) {
  const key = JSON.stringify(value);
  if (shown[name] === key) return false;
  shown[name] = key;
  return true;
}
// The one value of a run that says most, with its plain name.
function mainValue({ case: c, primary: [id, name, unit, value] }) {
  const [v, u] = inUnits(value, unit);
  return shortName(c.model, id, name).split('|')[0] + ' ' + fmt(v, 4) + units(u);
}
const brief = (r) => [r.id, r.state, r.preview, Math.floor(r.fraction * 100), r.name, r.quality?.passed];
function recent() {
  const list = rows.slice(0, 4);
  if (!fresh('recent', list.map(brief))) return;
  show('lately', list.length > 0);
  $('recent').replaceChildren(
    ...list.map((r) => {
      const words = h('span', el('b', r.name), el('small', active(r) || r.state !== 'done' ? state(r) : stamp(r)));
      words.className = 'words';
      const b = h('button', face(r), words);
      b.className = 'recent ' + r.state;
      if (active(r)) b.style.setProperty('--p', r.fraction * 100 + '%');
      b.onclick = () => focusRun(r.id, true);
      return b;
    }),
  );
}
function historyList(force = false) {
  if (!$('history').open) return;
  const model = $('filter').value,
    words = $('search').value.normalize('NFKC').trim().toLowerCase().split(/\s+/);
  const list = rows.filter(
    (r) =>
      (!model || model === r.case.model) &&
      words.every((w) => (r.name + ' ' + historyNames[r.case.model]).normalize('NFKC').toLowerCase().includes(w)),
  );
  if (!fresh('history', [current, list.map(brief)]) && !force) return;
  $('past').replaceChildren();
  for (const r of list) {
    const status = el('span', state(r), 'tag ' + tone(r));
    const text = h(
      'span',
      el('b', r.name),
      el('small', historyNames[r.case.model] + ' · ' + stamp(r) + (r.case.study ? ' · 格子 ' + (r.case.study.index + 1) + '/3' : '')),
    );
    text.className = 'words';
    const value = el(
      'span',
      r.primary ? mainValue(r) : '',
      'primaryValue',
    );
    const open = h('button', face(r), text, value, status);
    open.className = 'entry';
    open.classList.toggle('on', r.id === current);
    open.onclick = () => {
      $('history').close();
      focusRun(r.id, true);
    };
    const line = h('div', open);
    line.className = 'entryLine';
    if (!active(r)) {
      const drop = h('button', icon('trash'));
      drop.className = 'ghost icon';
      drop.dataset.tip = '履歴から消す';
      drop.setAttribute('aria-label', r.name + ' を履歴から消す');
      drop.onclick = () => removeRun(r);
      line.append(drop);
    }
    $('past').append(line);
  }
  if (!list.length) $('past').append(el('p', rows.length ? '当てはまる計算はありません。' : 'まだ計算がありません。', 'fine'));
}
async function removeRun(r) {
  try {
    await request(r.id + '/remove', '');
    if (current === r.id) view('home');
    await refresh();
    toast('「' + r.name + '」を履歴から消しました。', [
      '元に戻す',
      async () => {
        try {
          await request(r.id + '/restore', '');
          await refresh();
        } catch (e) {
          toast(e.message);
        }
      },
    ]);
  } catch (e) {
    toast(e.message);
  }
}

// ---- one result -----------------------------------------------------------
function modified() {
  if (!inspector?.p) return;
  const same = !inspector.file && !inspector.reuse && saved(inspector.id, inspector.p);
  const box = $('promise');
  if (same && same.id !== current && !$('study').checked) {
    const open = el('button', '結果を開く', 'link');
    open.onclick = () => focusRun(same.id, true);
    box.replaceChildren('この条件は計算済みです。', open);
  } else box.replaceChildren('この Mac の中だけで計算します');
  const r = find(current);
  if (!r) {
    show('edited', false);
    show('reuse', false);
    return;
  }
  const cfg = r.case;
  const dirty =
    cfg.model !== inspector.id ||
    r.name !== $('label').value.trim() ||
    Object.keys(cfg.parameters).some((k) => inspector.p[k] !== cfg.parameters[k]) ||
    Boolean(inspector.file) ||
    cfg.geometry_sha256 !== inspector.reuse?.case.geometry_sha256;
  show('edited', dirty);
  show('reuse', dirty);
}
function series(row) {
  const batch = row.case.study;
  show('series', Boolean(batch));
  if (!batch) return;
  const group = rows
    .filter((r) => r.case.study?.id === batch.id)
    .sort((a, b) => a.case.study.index - b.case.study.index);
  if (!fresh('series', [current, group.map(brief)])) return;
  const out = $('series'),
    bar = el('div', null, 'row');
  const key = specs[row.case.model].refine;
  const label = specs[row.case.model].parameters.find((r) => r[0] === key)[1];
  const head = el('h3', ({ arc: '図の細かさの比較 · ', impact: '時間刻みの比較 · ' }[row.case.model] || '格子の比較 · ') + label);
  const values = [];
  for (const r of group) {
    const desc = r.primary ? r.primary[1] + ' ' + fmt(r.primary[3], 7) + units(r.primary[2]) : state(r);
    const b = h(
      'button',
      el(
        'small',
        r.case.parameters[key] +
          (r.cells ? '  /  ' + fmt(r.cells) + ' 要素' : '') +
          (r.primary ? '   ' + state(r) : ''),
      ),
      el('b', desc),
    );
    b.classList.toggle('on', r.id === current);
    b.onclick = () => focusRun(r.id, true);
    bar.append(b);
    if (r.primary) values.push(r.primary[3]);
  }
  out.replaceChildren(head, bar);
  if (values.length === 3 && row.primary) {
    const [a, b, c] = values;
    const unit = row.primary[2];
    const trend = '前段との差は ' + fmt(b - a) + units(unit) + '、' + fmt(c - b) + units(unit) + '。';
    out.append(el('p', trend + '各格子の主要量を比較しています。差は連続解の誤差上限にはなりません。'));
  }
}
function focusRun(id, restore, push = true) {
  const row = find(id);
  if (!row) return;
  if (row.case.model === 'coupled') {
    location.assign('analysis.html#case=' + encodeURIComponent(id));
    return;
  }
  view('work');
  current = id;
  finished = null;
  delete shown.series;
  viewer.clear();
  show('readings', false);
  show('blank', false);
  show('opening', false);
  // A result opened from a list starts with its conditions as they were left.
  if (restore) {
    inspector.select(row.case.model, 0, row);
    openSetup(asLeft());
  }
  $('result').scrollTop = 0;
  if (push) remember({ run: id });
  recent();
  display(row);
}
async function display(row) {
  const cfg = row.case;
  const deep = modelDim(cfg.model, cfg.parameters);
  const meta = [modelNames[cfg.model], deep === 3 ? '立体' : deep === 2 ? '平面' : '一次元', stamp(row)];
  if (row.elapsed != null) meta.push('計算時間 ' + fmt(row.elapsed, 3) + ' 秒');
  setText('stamp', meta.join(' · '));
  setText('title', row.name);
  show('share', row.state === 'done');
  modified();
  series(row);
  document.title = (active(row) ? Math.floor(row.fraction * 100) + '% · ' : '') + row.name + ' · KASUMI CAE';
  if (finished === row.id) return;
  const done = row.state === 'done';
  show('progressArea', !done);
  if (!done) {
    const on = active(row);
    if (row.case.parameters) {
      const card = cards[cfg.model].find(([i, , , , file]) => !file && matches(row, cfg.model, presetValues(specs[cfg.model], i)));
      const last = rows.find((r) => r.preview && r.case.model === cfg.model);
      backdrop(card ? picture(cfg.model, card[0]) : last && last.id + '/preview');
    }
    progress(row.state === 'running' ? '計算中' : state(row), row.message, row.fraction, on);
    if (on) return;
    setText('percent', '');
    setText('hint', '条件を見直して計算し直せます。この記録も残ります。');
    $('progressArea').classList.add('stopped');
    show('progress', false);
    show('stop', false);
    show('retry');
    return;
  }
  finished = row.id;
  opening(row);
  try {
    const data = await request(row.id + '/result');
    if (row.id !== current) return;
    show('opening', false);
    show('readings');
    results.show(row, data, specs[cfg.model]);
    await viewer.show(row, data, specs[cfg.model]);
  } catch (e) {
    if (row.id === current) {
      finished = null;
      show('opening', false);
      note(e);
    }
  }
}
// Offer the same case on a finer grid when a check was missed.
function finer(row) {
  const m = specs[row.case.model],
    key = m.refine;
  const now = row.case.parameters[key],
    top = key === 'mesh' ? 6 : m.parameters.find((r) => r[0] === key)[5];
  const next = key === 'mesh' ? now + 1 : Math.min(top, Math.ceil(now * 1.4));
  if (!(next > now) || next > top) return null;
  return () => {
    inspector.select(row.case.model, 0, row);
    inspector.put({ [key]: next });
    submit();
  };
}
function shareMenu() {
  const row = find(current);
  const link = (path, name) => {
    const a = el('a');
    a.href = path;
    a.download = name;
    document.body.append(a);
    a.click();
    a.remove();
  };
  const list = menu([
    { label: '図を画像にする', note: 'PNG', icon: 'camera', act: () => viewer.savePicture() },
    { label: '図を動画にする', note: '動きや回転を録画', icon: 'film', act: () => viewer.saveFilm() },
    { label: '結果の文章をコピー', note: '見出しと主な数値', icon: 'file', act: copyText },
    { label: '数値の表', note: 'CSV。表計算ソフトで開けます', icon: 'chart', act: saveTable },
    {
      label: '結果一式',
      note: 'ZIP。元の場・条件・検査の記録',
      icon: 'save',
      act: () => link(row.id + '/bundle', 'KASUMI-' + row.id + '.zip'),
    },
  ]);
  list.lastChild.id = 'save';
  return list;
}
async function copyText() {
  const lines = [$('title').textContent, $('headline').textContent, $('detail').textContent, ''];
  for (const box of $('summary').children)
    lines.push(box.firstChild.textContent + '　' + box.querySelector('strong').firstChild.textContent + units(box.querySelector('small').textContent));
  const text = lines.join('\n');
  let done = await navigator.clipboard?.writeText(text).then(
    () => true,
    () => false,
  );
  if (!done) {
    // Some web views only allow the older way.
    const box = el('textarea');
    box.value = text;
    document.body.append(box);
    box.select();
    done = document.execCommand('copy');
    box.remove();
  }
  toast(done ? 'コピーしました。' : 'コピーできませんでした。');
}
function saveTable() {
  const cell = (v) => (/[",\n]/.test(v) ? '"' + String(v).replaceAll('"', '""') + '"' : v);
  const text = [['項目', '値', '単位'], ...results.data.metrics.map(([, name, unit, v]) => [name, v, unit === '1' ? '' : unit])]
    .map((r) => r.map(cell).join(','))
    .join('\r\n');
  download(new Blob(['\ufeff' + text], { type: 'text/csv' }), $('title').textContent.replace(/[\\/:*?"<>|\s]+/g, '_') + '.csv');
}

// ---- polling --------------------------------------------------------------
function status(text, bad = false) {
  show('activity', Boolean(text));
  $('activity').lastElementChild.textContent = text;
  $('activity').classList.toggle('bad', bad);
}
// Older results of an unchanged example carry the formal name of that example.
function nameOf(r) {
  const at = specs[r.case.model]?.presets.findIndex((s) => s.name === r.case.label) ?? -1;
  return (at >= 0 && titleOf(r.case.model, at)) || r.case.label;
}
async function refresh(open = null) {
  clearTimeout(poll);
  const ticket = ++version;
  try {
    const updates = await request('list');
    if (ticket !== version) return;
    rows = updates;
    for (const r of rows) r.name = nameOf(r);
    const busy = rows.filter(active);
    setText('total', rows.length || '');
    status(busy.length ? '計算中 ' + busy.length : '');
    for (const r of rows) {
      if (active(r)) watched.add(r.id);
      else if (watched.delete(r.id) && r.id !== current && !r.case.study)
        toast('「' + r.name + '」' + (r.state === 'done' ? 'の計算が終わりました。' : 'は計算できませんでした。'), [
          '開く',
          () => focusRun(r.id, true),
        ]);
    }
    if (open) focusRun(open, false);
    else if (current) {
      const row = find(current);
      if (row) display(row);
      else view('home', false); // A different tab removed this run.
    } else modified();
    recent();
    stage();
    historyList();
    poll = setTimeout(() => refresh(), busy.length ? 450 : 5000);
  } catch (e) {
    status('接続なし', true);
    poll = setTimeout(() => refresh(), 3500);
  }
}
async function submit() {
  if ($('solve').disabled) return false;
  $('solve').disabled = true;
  show('error', false);
  try {
    const file = inspector.file;
    const added = await request('run', inspector.payload());
    await refresh(added[0]);
    if (file && inspector.file === file) {
      inspector.reuse = find(added[0]);
      inspector.file = null;
      inspector.fileSection();
      modified();
    }
    if (added.length > 1) toast('3段階の格子を順番に計算します。');
    if (compact.matches) openSetup(false);
    return true;
  } catch (e) {
    note(e);
    return false;
  } finally {
    $('solve').disabled = false;
  }
}

// ---- appearance, help, search ---------------------------------------------
// The Mac app takes the colour of its title bar from the meta element.
function dress(name) {
  document.documentElement.dataset.theme = name;
  document.querySelector('meta[name=theme-color]').content = name === 'light' ? '#e8e8e6' : '#0a0a0b';
}
function theme(name) {
  dress(name);
  keep('theme', name);
  inspector?.sketch();
  results?.chart();
}
function help() {
  const box = $('help');
  if (!box.firstChild) {
    const keys = (rows) =>
      h(
        'dl',
        ...rows.flatMap(([k, text]) => [h('dt', ...k.split(' ').map((s) => el('kbd', s))), el('dd', text)]),
      );
    const close = h('button', icon('close'));
    close.className = 'soft icon';
    close.setAttribute('aria-label', '閉じる');
    close.onclick = () => box.close();
    const head = h('div', el('h2', '使い方'), close);
    head.className = 'dialogHead';
    const body = h(
      'div',
      h(
        'ol',
        h('li', el('b', '知りたいことを選ぶ'), '「はじめる」の左の並びから選び、下の小さな絵で例を決めて、大きなボタンを押します。'),
        h('li', el('b', '答えを読む'), 'いちばん上の文が答えです。その下の図の色は値、動く線は流れを表します。'),
        h('li', el('b', '見どころを見る'), '図の右上の「見どころ」を押すと、図が動きながら、どこを見ればよいかを順に話します。約20秒です。'),
        h('li', el('b', '条件を変える'), '右上の「条件を変える」で速さや大きさを動かし、「この条件で計算」を押します。元の結果は残ります。'),
      ),
      el('h3', '図の操作'),
      keys([
        ['ドラッグ', '平面は移動、立体は回転'],
        ['⌘ スクロール', '拡大・縮小'],
        ['⇧ ドラッグ', '立体を移動'],
        ['クリック', '値の札を付ける。もう一度押すと外す'],
        ['ダブルクリック', 'その場所を拡大'],
      ]),
      el('h3', 'キー'),
      keys([
        ['⌘ K', '例題・履歴・操作を探す'],
        ['⌘ ↵', 'この条件で計算'],
        ['Space', '時間の再生と停止'],
        ['Esc', '見どころや大きな表示を終える'],
      ]),
      el('h3', '数値の読み方'),
      el(
        'p',
        '図の色とカーソルの値は表示用です。力や熱の値は、保存した元の場から計算しています。「検査」は計算の手続きが基準を満たしたかを示し、現実との一致までは保証しません。',
      ),
    );
    body.className = 'helpBody';
    box.append(head, body);
    dismissable(box);
  }
  box.showModal();
}
function commands() {
  const acts = [
    { label: '三相連成を精密解析で開く', icon: 'coupled', words: '固気液 格子 水面 衝撃波', act: () => location.assign('analysis.html#coupled') },
    { label: 'はじめの画面', icon: 'home', words: '新しい計算 ホーム', act: () => view('home') },
    { label: '計算の履歴をすべて見る', icon: 'layers', words: 'りれき 過去', act: openHistory },
    { label: '測定値から加熱を絞る', icon: 'table', words: '物性表 熱力学 エントロピー CSV 証明 範囲', act: () => openThermo() },
    ...($('papers').hidden
      ? []
      : [{ label: '論文を読む', icon: 'book', words: '論文 解説 証明 研究 PDF', act: () => $('papers').click() }]),
    { label: '明るさを切り替える', icon: 'half', words: 'テーマ ダーク ライト', act: flip },
    { label: '使い方', icon: 'help', words: 'ヘルプ', act: help },
  ];
  if (finished) {
    acts.unshift(
      ...($('tour').hidden ? [] : [{ label: '見どころを見る', icon: 'play', words: '説明 案内 自動 再生 ツアー', act: () => $('tour').click() }]),
      { label: '図を画像にする', icon: 'camera', words: 'png 保存', act: () => viewer.savePicture() },
      { label: '図を動画にする', icon: 'film', words: 'mp4 保存 録画', act: () => viewer.saveFilm() },
      { label: '図を大きく表示', icon: 'expand', words: '全画面', act: () => $('expand').click() },
    );
  }
  const examples = Object.entries(cards).flatMap(([kind, list]) =>
    list.map(([index, title, text]) => ({
      label: title,
      note: modelNames[kind] || '測定値から',
      icon: kind,
      words: [text, ...topics[kind], modelNames[kind], specs[kind]?.presets[index].name].join(' '),
      act: () => begin(kind, index),
    })),
  );
  const kinds = Object.entries(modelNames).map(([k, name]) => ({
    label: topics[k][0] + '：条件を決めて計算',
    icon: k,
    words: kindTexts[k] + ' ' + name,
    act: () => plan(k, cards[k][0][0]),
  }));
  const past = rows.map((r) => ({
    label: r.name,
    note: stamp(r),
    icon: r.case.model,
    words: historyNames[r.case.model],
    act: () => focusRun(r.id, true),
  }));
  return [
    ['操作', acts],
    ['例題', examples],
    ['履歴', past],
    ['種類', kinds],
  ];
}
function openHistory() {
  $('history').showModal();
  historyList(true);
}
const flip = () => theme(document.documentElement.dataset.theme === 'light' ? 'dark' : 'light');

async function start() {
  const system = matchMedia('(prefers-color-scheme: light)');
  const follow = () => dress(settings.theme || (system.matches ? 'light' : 'dark'));
  follow();
  await loadSettings();
  follow();
  system.addEventListener('change', follow);
  compact.addEventListener('change', () => compact.matches && find(current) && openSetup(false));
  icons();
  hints();
  specs = await request('models');
  inspector = new Inspector(specs, modified);
  results = new Results({ finer });
  viewer = new Viewer({
    rows: () => rows,
    stamp,
    time: (t) => results.follow(t),
    preview: (id) => {
      const r = find(id);
      if (r) r.preview = true;
      recent();
    },
  });
  // For tests and tools/pictures.py. Opens a finished case by its label.
  const open = (label) => {
    const r = rows.find((r) => r.state === 'done' && [r.case.label, r.name].includes(label));
    if (r) focusRun(r.id, true);
    return Boolean(r);
  };
  window.kasumi = { viewer, results, inspector, open };
  for (const id of ['preset', 'field', 'rate', 'filter', 'ctPreset']) pretty($(id));
  for (const [id, name] of Object.entries(historyNames)) option($('filter'), name, id);
  home();
  history.replaceState({ view: 'home' }, '');
  $('goHome').onclick = () => view('home');
  $('solve').onclick = submit;
  $('reuse').onclick = () => {
    const row = find(current);
    if (row) inspector.select(row.case.model, 0, row);
  };
  $('share').onclick = () => togglePopover($('share'), shareMenu);
  $('toggleSetup').onclick = () => pressSetup(document.body.classList.contains('noSetup'));
  $('closeSetup').onclick = () => pressSetup(false);
  $('activity').onclick = () => {
    const busy = rows.find(active);
    if (busy) focusRun(busy.id, true);
  };
  $('retry').onclick = () => {
    openSetup(true);
    $('easy').querySelector('input, button')?.focus();
  };
  $('openHistory').onclick = openHistory;
  $('closeHistory').onclick = () => $('history').close();
  dismissable($('history'));
  dismissable($('thermo'));
  // The guide opens in a window of its own and starts with the same look.
  $('papers').hidden = !(await request('papers').catch(() => false));
  $('papers').addEventListener('click', () => {
    $('papers').search = '?tone=' + document.documentElement.dataset.theme;
  });
  $('search').oninput = $('filter').onchange = () => historyList();
  $('theme').onclick = flip;
  $('keys').onclick = help;
  const search = commander(commands);
  $('find').onclick = search;
  $('stop').onclick = async () => {
    try {
      await request(current + '/cancel', '');
      await refresh();
    } catch (e) {
      note(e);
    }
  };
  document.addEventListener('keydown', (e) => {
    const cmd = e.metaKey || e.ctrlKey;
    if (cmd && e.key.toLowerCase() === 'k') {
      e.preventDefault();
      search();
    } else if (cmd && e.key === 'Enter' && document.body.dataset.view === 'work' && !document.querySelector('dialog[open]')) {
      e.preventDefault();
      submit();
    }
  });
  await refresh();
  document.body.classList.add('ready');
}
start().catch((e) => {
  document.body.classList.add('ready');
  toast(e.message);
});
