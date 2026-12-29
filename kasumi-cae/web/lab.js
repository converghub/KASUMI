import {
  $,
  el,
  h,
  setText,
  setPressed,
  pressed,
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
import { segmented, pretty, menu, togglePopover, toast, hints, commander, dismissable } from './ui.js';
import { cards, kindTexts } from './guide.js';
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
const compact = matchMedia('(max-width: 1040px)');
const stamp = (r) =>
  new Date(r.case.created).toLocaleString('ja-JP', {
    month: '2-digit',
    day: '2-digit',
    hour: '2-digit',
    minute: '2-digit',
  });
const state = (r) =>
  ({
    done: r.quality?.passed ? '基準達成' : r.quality?.missed.length + ' 件未達',
    error: '計算エラー',
    running: Math.floor(r.fraction * 100) + '% 計算中',
    queued: '待機中',
    cancelled: '中止',
  })[r.state];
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
    document.querySelectorAll('#models button').forEach((b) => {
      b.classList.remove('on');
      b.setAttribute('aria-pressed', 'false');
    });
    document.title = 'KASUMI CAE';
    if (push) remember({ view: 'home' });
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
  else if (to.kind) openKind(to.kind, false);
  else view('home', false);
});
function openSetup(on) {
  document.body.classList.toggle('noSetup', !on);
  setPressed('toggleSetup', on);
}
// The examples of one kind, with its conditions ready on the right.
function openKind(kind, push = true) {
  current = finished = null;
  viewer.clear();
  view('work');
  inspector.select(kind);
  for (const id of ['readings', 'opening', 'progressArea', 'series', 'edited', 'reuse', 'share']) show(id, false);
  setText('title', specs[kind].title);
  setText('stamp', '');
  setText('blankTitle', '例から始める');
  setText('blankText', 'カードを押すと、その条件で計算します。右の欄で条件を決めてから計算することもできます。');
  $('blankCards').replaceChildren(...cards[kind].map((c) => card(kind, c)));
  show('blank');
  openSetup(!compact.matches);
  $('result').scrollTop = 0;
  document.title = modelNames[kind] + ' · KASUMI CAE';
  if (push) remember({ kind });
}

// ---- example cards --------------------------------------------------------
const matches = (r, model, p) =>
  r.case.model === model &&
  !r.case.geometry &&
  !r.case.study &&
  Object.keys(p).every((k) => r.case.parameters[k] === p[k]);
const saved = (model, p) => rows.find((r) => r.state === 'done' && matches(r, model, p));
function card(kind, [index, title, text, file], withKind = false) {
  const picture = el('img');
  Object.assign(picture, { src: 'pic-' + kind + '-' + index + '.jpg', alt: '', loading: 'lazy', draggable: false });
  picture.onerror = () => picture.replaceWith(icon(kind));
  const face = h('span', picture);
  face.className = 'face';
  const words = h('span', el('b', title), el('small', text));
  words.className = 'words';
  const b = h('button', face, words);
  b.className = 'card';
  b.type = 'button';
  b.dataset.card = kind + '-' + index;
  if (withKind) face.append(el('i', modelNames[kind]));
  b.onclick = () => begin(kind, index, file);
  return b;
}
async function begin(kind, index, file) {
  const twin = !file && saved(kind, presetValues(specs[kind], index));
  if (twin) return focusRun(twin.id, true);
  openKind(kind);
  inspector.select(kind, index);
  if (file) {
    openSetup(true);
    toast('右の欄で形のファイルを選んでください。');
    return;
  }
  // Answer the click at once; the server confirms the job a moment later.
  show('blank', false);
  progress('準備中', '計算を始めています', 0);
  show('stop', false);
  if (!(await submit()) && !current) {
    show('progressArea', false);
    show('blank');
  }
}
function progress(words, step, fraction) {
  setText('waiting', words);
  setText('stage', step);
  setText('percent', Math.floor(fraction * 100) + '%');
  setText('hint', '計算中も条件を編集できます。実行中の計算に変更は反映されません。');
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
function home() {
  const kinds = [['', 'すべて'], ...Object.entries(modelNames).map(([k, v]) => [k, v, k])];
  const draw = (only) => {
    const list = [];
    if (only) for (const c of cards[only]) list.push([only, c]);
    else
      // One example of every kind first, then the second of each, and so on.
      for (let i = 0; i < 6; i++) for (const k of Object.keys(modelNames)) if (cards[k][i]) list.push([k, cards[k][i]]);
    $('cards').replaceChildren(
      ...list.map(([k, c], i) => {
        const b = card(k, c, !only);
        b.style.setProperty('--i', Math.min(i, 14));
        return b;
      }),
    );
  };
  segmented($('kinds'), kinds, '', draw);
  draw('');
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
const brief = (r) => [r.id, r.state, r.preview, Math.floor(r.fraction * 100), r.case.label, r.quality?.passed];
function recent() {
  const list = rows.slice(0, 7);
  if (!fresh('recent', [current, list.map(brief)])) return;
  $('recent').replaceChildren(
    ...list.map((r) => {
      const words = h('span', el('b', r.case.label), el('small', active(r) || r.state !== 'done' ? state(r) : stamp(r)));
      words.className = 'words';
      const b = h('button', face(r), words);
      b.className = 'recent ' + r.state;
      b.classList.toggle('on', r.id === current);
      if (active(r)) b.style.setProperty('--p', r.fraction * 100 + '%');
      b.onclick = () => focusRun(r.id, true);
      return b;
    }),
  );
  if (!list.length) $('recent').append(el('p', 'まだありません', 'fine'));
}
function historyList(force = false) {
  if (!$('history').open) return;
  const model = $('filter').value,
    words = $('search').value.normalize('NFKC').trim().toLowerCase().split(/\s+/);
  const list = rows.filter(
    (r) =>
      (!model || model === r.case.model) &&
      words.every((w) => (r.case.label + ' ' + modelNames[r.case.model]).normalize('NFKC').toLowerCase().includes(w)),
  );
  if (!fresh('history', [current, list.map(brief)]) && !force) return;
  $('past').replaceChildren();
  for (const r of list) {
    const status = el('span', state(r), 'tag ' + tone(r));
    const text = h(
      'span',
      el('b', r.case.label),
      el('small', modelNames[r.case.model] + ' · ' + stamp(r) + (r.case.study ? ' · 格子 ' + (r.case.study.index + 1) + '/3' : '')),
    );
    text.className = 'words';
    const value = el(
      'span',
      r.primary ? r.primary[1] + ' ' + fmt(r.primary[3], 4) + units(r.primary[2]) : '',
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
      drop.setAttribute('aria-label', r.case.label + ' を履歴から消す');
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
    toast('「' + r.case.label + '」を履歴から消しました。', [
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
  const twin = !inspector.file && !inspector.reuse && saved(inspector.id, inspector.p);
  const box = $('promise');
  if (twin && twin.id !== current && !$('study').checked) {
    const open = el('button', '結果を開く', 'link');
    open.onclick = () => focusRun(twin.id, true);
    box.replaceChildren('この条件は計算済みです。', open);
  } else box.replaceChildren('端末内で計算・自動保存');
  const r = find(current);
  if (!r) {
    show('edited', false);
    show('reuse', false);
    return;
  }
  const cfg = r.case;
  const dirty =
    cfg.model !== inspector.id ||
    cfg.label !== $('label').value.trim() ||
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
  view('work');
  current = id;
  finished = null;
  delete shown.series;
  viewer.clear();
  show('readings', false);
  show('blank', false);
  show('opening', false);
  if (restore) inspector.select(row.case.model, 0, row);
  openSetup(!compact.matches && !document.body.classList.contains('noSetup'));
  $('result').scrollTop = 0;
  if (push) remember({ run: id });
  recent();
  display(row);
}
async function display(row) {
  const cfg = row.case;
  const deep = modelDim(cfg.model, cfg.parameters);
  const meta = [modelNames[cfg.model], deep === 3 ? '立体' : deep === 2 ? '平面' : '一次元', stamp(row)];
  if (row.elapsed != null) meta.push('計算 ' + fmt(row.elapsed, 3) + ' 秒');
  setText('stamp', meta.join(' · '));
  setText('title', cfg.label);
  show('share', row.state === 'done');
  modified();
  series(row);
  document.title = (active(row) ? Math.floor(row.fraction * 100) + '% · ' : '') + cfg.label + ' · KASUMI CAE';
  if (finished === row.id) return;
  const done = row.state === 'done';
  show('progressArea', !done);
  if (!done) {
    const on = active(row);
    progress(state(row), row.message, row.fraction);
    if (on) return;
    setText('percent', '');
    setText('hint', '条件を変更して計算し直すと、別の記録が作成されます。');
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
async function refresh(open = null) {
  clearTimeout(poll);
  const ticket = ++version;
  try {
    const updates = await request('list');
    if (ticket !== version) return;
    rows = updates;
    const busy = rows.filter(active);
    setText('total', rows.length);
    show('activity', busy.length > 0);
    setText('activity', busy.length + ' 件を計算中');
    for (const r of rows) {
      if (active(r)) watched.add(r.id);
      else if (watched.delete(r.id) && r.id !== current && !r.case.study)
        toast('「' + r.case.label + '」' + (r.state === 'done' ? 'の計算が終わりました。' : 'は計算できませんでした。'), [
          '開く',
          () => focusRun(r.id, true),
        ]);
    }
    if (open) focusRun(open, false);
    else if (current) {
      const row = find(current);
      if (row) display(row);
    } else modified();
    recent();
    historyList();
    poll = setTimeout(() => refresh(), busy.length ? 450 : 5000);
  } catch (e) {
    show('activity');
    setText('activity', '計算サービスにつながりません');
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
  document.querySelector('meta[name=theme-color]').content = name === 'light' ? '#e9e9e7' : '#09090a';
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
        h('li', el('b', '例を選ぶ'), '近いものを選ぶと、すぐに計算して図と文章で見せます。'),
        h('li', el('b', '条件を変える'), '右の欄で速さや大きさを動かし、「この条件で計算」を押します。元の結果は残ります。'),
        h('li', el('b', '図を調べる'), '色は値、動く粒と線は流れです。下のボタンで重ねる表示を選べます。'),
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
        ['Esc', '大きな表示を閉じる'],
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
    { label: '新しい計算', icon: 'plus', act: () => view('home') },
    { label: '計算の履歴をすべて見る', icon: 'layers', words: 'りれき 過去', act: openHistory },
    { label: '物性表から加熱を絞る', icon: 'table', words: '熱力学 エントロピー CSV 証明 範囲', act: openThermo },
    ...($('papers').hidden
      ? []
      : [{ label: '論文を読む', icon: 'book', words: '論文 解説 証明 研究 PDF', act: () => $('papers').click() }]),
    { label: '明るさを切り替える', icon: 'half', words: 'テーマ ダーク ライト', act: flip },
    { label: '使い方', icon: 'help', words: 'ヘルプ', act: help },
  ];
  if (finished) {
    acts.unshift(
      { label: '図を画像にする', icon: 'camera', words: 'png 保存', act: () => viewer.savePicture() },
      { label: '図を動画にする', icon: 'film', words: 'mp4 保存 録画', act: () => viewer.saveFilm() },
      { label: '図を大きく表示', icon: 'expand', words: '全画面', act: () => $('expand').click() },
    );
  }
  const examples = Object.entries(cards).flatMap(([kind, list]) =>
    list.map(([index, title, text, file]) => ({
      label: title,
      note: modelNames[kind],
      icon: kind,
      words: text + ' ' + modelNames[kind] + ' ' + specs[kind].presets[index].name,
      act: () => begin(kind, index, file),
    })),
  );
  const kinds = Object.entries(modelNames).map(([k, name]) => ({
    label: name + 'の条件を作る',
    icon: k,
    words: kindTexts[k],
    act: () => openKind(k),
  }));
  const past = rows.map((r) => ({
    label: r.case.label,
    note: stamp(r),
    icon: r.case.model,
    words: modelNames[r.case.model],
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
    const r = rows.find((r) => r.state === 'done' && r.case.label === label);
    if (r) focusRun(r.id, true);
    return Boolean(r);
  };
  window.kasumi = { viewer, results, inspector, open };
  for (const id of ['preset', 'field', 'rate', 'filter', 'ctPreset']) pretty($(id));
  for (const b of $('models').children) b.onclick = () => openKind(b.dataset.type);
  home();
  history.replaceState({ view: 'home' }, '');
  $('goHome').onclick = () => view('home');
  $('solve').onclick = submit;
  $('reuse').onclick = () => {
    const row = find(current);
    if (row) inspector.select(row.case.model, 0, row);
  };
  $('share').onclick = () => togglePopover($('share'), shareMenu);
  $('toggleSetup').onclick = () => openSetup(!pressed('toggleSetup'));
  $('retry').onclick = () => {
    openSetup(true);
    $('easy').querySelector('input, button')?.focus();
  };
  $('openHistory').onclick = openHistory;
  $('closeHistory').onclick = () => $('history').close();
  dismissable($('history'));
  dismissable($('thermo'));
  $('openThermo').onclick = openThermo;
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
