import {
  $,
  el,
  h,
  setText,
  show,
  request,
  modelNames,
  modelDim,
  icons,
  fmt,
  units,
  toast,
} from './util.js';
import { Inspector } from './input.js';
import { Viewer } from './view.js';
import { Results } from './results.js';

let specs,
  inspector,
  viewer,
  results,
  rows = [],
  current,
  finished,
  version = 0,
  poll;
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
function note(err) {
  setText('error', err.message);
  show('error');
}
function modified() {
  const r = rows.find((r) => r.id === current);
  if (!r) {
    show('edited', false);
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

function historyList() {
  if (!$('history').open) return;
  const model = $('filter').value,
    q = $('search').value.trim().toLowerCase();
  const list = $('past');
  list.replaceChildren();
  const filtered = rows.filter(
    (r) => (!model || model === r.case.model) && r.case.label.toLowerCase().includes(q),
  );
  for (const r of filtered) {
    const label = el('b', r.case.label);
    const status = el(
      'span',
      state(r),
      'tag ' + (r.quality?.passed ? 'ok' : active(r) ? 'note' : 'warn'),
    );
    const b = h(
      'button',
      h('div', label, status),
      el(
        'small',
        stamp(r) +
          '　' +
          modelNames[r.case.model] +
          (r.case.study ? '　格子 ' + (r.case.study.index + 1) + '/3' : '') +
          (r.primary ? '　' + r.primary[1] + ' ' + fmt(r.primary[3]) + units(r.primary[2]) : ''),
      ),
    );
    b.firstChild.className = 'row';
    b.classList.toggle('on', r.id === current);
    b.onclick = () => {
      $('history').close();
      focusRun(r.id, true);
    };
    list.append(b);
  }
  if (!filtered.length) list.append(el('p', '該当する計算はありません。', 'fine'));
}
function series(row) {
  const batch = row.case.study;
  show('series', Boolean(batch));
  if (!batch) return;
  const group = rows
    .filter((r) => r.case.study?.id === batch.id)
    .sort((a, b) => a.case.study.index - b.case.study.index);
  const out = $('series'),
    bar = el('div', null, 'row');
  const key = specs[row.case.model].refine;
  const label = specs[row.case.model].parameters.find((r) => r[0] === key)[1];
  const head = el(
    'h3',
    (row.case.model === 'arc'
      ? '表示密度の比較 · '
      : row.case.model === 'impact'
        ? '時間刻みの比較 · '
        : '格子の比較 · ') + label,
  );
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
  if (values.length === 3) {
    const [a, b, c] = values;
    const unit = row.primary[2];
    const trend = '前段との差は ' + fmt(b - a) + units(unit) + '、' + fmt(c - b) + units(unit) + '。';
    out.append(el('p', trend + '各格子の主要量を比較しています。差は連続解の誤差上限にはなりません。'));
  }
}
function focusRun(id, restore) {
  const row = rows.find((r) => r.id === id);
  if (!row) return;
  if (location.hash === '#coupled' || location.hash.startsWith('#case=')) {
    history.replaceState(history.state, '', '#case=' + encodeURIComponent(id));
  }
  current = id;
  finished = null;
  viewer.clear();
  show('readings', false);
  if (restore) inspector.select(row.case.model, 0, row);
  $('result').scrollTop = 0;
  display(row);
}

async function display(row) {
  const cfg = row.case;
  const meta = [modelNames[cfg.model], modelDim(cfg.model, cfg.parameters) + 'D', stamp(row)];
  if (row.elapsed != null) meta.push(fmt(row.elapsed, 3) + ' s');
  setText('stamp', meta.join('  /  '));
  setText('title', cfg.label);
  show('save', row.state === 'done');
  $('save').href = row.id + '/bundle';
  $('save').download = 'KASUMI-' + row.id + '.zip';
  modified();
  series(row);
  if (finished === row.id) return;
  const done = row.state === 'done';
  show('progressArea', !done);
  if (!done) {
    setText('waiting', state(row));
    setText('stage', row.message);
    $('progress').value = row.fraction;
    show('progress', active(row));
    show('stop', active(row));
    setText(
      'hint',
      active(row)
        ? '計算中も条件を編集できます。実行中の計算に変更は反映されません。'
        : '条件を変更して計算し直すと、別の記録が作成されます。',
    );
    return;
  }
  finished = row.id;
  try {
    const data = await request(row.id + '/result');
    if (row.id !== current) return;
    show('readings');
    results.show(row, data, specs[cfg.model]);
    await viewer.show(row, data, specs[cfg.model]);
  } catch (e) {
    if (row.id === current) {
      finished = null;
      note(e);
    }
  }
}

async function refresh(open = null, first = false) {
  clearTimeout(poll);
  const ticket = ++version;
  try {
    const updates = await request('list');
    if (ticket !== version) return;
    rows = updates;
    if (inspector.reuse && !rows.some((row) => row.id === inspector.reuse.id)) {
      inspector.reuse = null;
      inspector.fileSection();
    }
    const n = rows.filter(active).length;
    setText('total', n ? n + ' 実行中' : rows.length);
    if (open) focusRun(open, false);
    else if (first && location.hash.startsWith('#case=')) {
      const id = new URLSearchParams(location.hash.slice(1)).get('case');
      if (rows.some((row) => row.id === id)) focusRun(id, true);
      else setText('title', '指定した計算が見つかりません。履歴を確認してください。');
    } else if (first && location.hash === '#coupled') {
      inspector.select('coupled');
      setText('title', '三相連成の条件を選んで計算してください');
    } else if (first && rows.length) focusRun((rows.find(active) || rows[0]).id, true);
    else if (current) {
      const row = rows.find((r) => r.id === current);
      if (row) display(row);
      else {
        // Another window moved this result to Removed. Keep any edited inputs.
        current = finished = null;
        viewer.clear();
        for (const id of ['readings', 'progressArea', 'series', 'edited', 'reuse', 'save']) show(id, false);
        $('save').removeAttribute('href');
        setText('stamp', 'RESULT');
        setText('title', 'この計算は履歴から外されました。');
      }
    }
    if (n || first || $('history').open) historyList();
    poll = setTimeout(() => refresh(), n ? 450 : 5000);
  } catch (e) {
    note(e);
    poll = setTimeout(() => refresh(), 3500);
  }
}
async function submit() {
  if ($('solve').disabled) return;
  $('solve').disabled = true;
  show('error', false);
  try {
    const file = inspector.file;
    const added = await request('run', inspector.payload());
    await refresh(added[0]);
    if (file && inspector.file === file) {
      inspector.reuse = rows.find((row) => row.id === added[0]);
      inspector.file = null;
      inspector.fileSection();
      modified();
    }
    if (added.length > 1) toast('3段階の格子を順番に計算します。');
    if (window.innerWidth < 760) $('result').scrollIntoView();
  } catch (e) {
    note(e);
  } finally {
    $('solve').disabled = false;
  }
}
async function start() {
  icons();
  specs = await request('models');
  inspector = new Inspector(specs, modified);
  viewer = new Viewer();
  results = new Results();
  inspector.select('aero');
  $('solve').onclick = submit;
  $('reuse').onclick = () => {
    const row = rows.find((r) => r.id === current);
    if (row) inspector.select(row.case.model, 0, row);
  };
  $('openHistory').onclick = () => {
    $('history').showModal();
    historyList();
  };
  $('closeHistory').onclick = () => $('history').close();
  $('search').oninput = $('filter').onchange = historyList;
  $('stop').onclick = async () => {
    try {
      await request(current + '/cancel', '');
      await refresh();
    } catch (e) {
      note(e);
    }
  };
  document.addEventListener('keydown', (e) => {
    if (e.key === 'Enter' && (e.metaKey || e.ctrlKey) && !document.querySelector('dialog[open]')) {
      e.preventDefault();
      submit();
    }
  });
  await refresh(null, true);
  if (!location.hash && !rows.length && !current) $('solve').click();
}
start().catch(note);
