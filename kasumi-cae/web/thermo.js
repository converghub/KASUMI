import { $, el, h, request, setText, show, clamp } from './util.js';

const dialog = $('thermo');
const form = $('ctForm');
const pane = $('ctPane');
const scale = 1000000;
let tables,
  version = 0;
const pairs = [
  ['ctTime', 't'],
  ['ctP', 'pressure'],
  ['ctT', 'temperature'],
];

// Drawn at the size it is shown, so the letters keep their size.
function buildMap(report) {
  const map = report.map;
  const W = clamp($('ctChart').clientWidth || 400, 280, 560),
    H = Math.round(W * 0.66),
    [l0, t0, r0, b0] = [34, 26, W - 22, H - 40];
  const svg = document.createElementNS('http://www.w3.org/2000/svg', 'svg');
  svg.setAttribute('viewBox', '0 0 ' + W + ' ' + H);
  svg.setAttribute('role', 'img');
  svg.setAttribute(
    'aria-label',
    '横軸は体積、縦軸はエントロピー。衝撃前の点から答えの点までが熱を出さない圧縮、答えの点から衝撃後の点までが体積を変えない加熱。',
  );
  function add(name, attrs, text) {
    const e = document.createElementNS(svg.namespaceURI, name);
    for (const [key, value] of Object.entries(attrs)) e.setAttribute(key, value);
    if (text != null) e.textContent = text;
    svg.appendChild(e);
    return e;
  }
  const coords = ([x, y]) => [l0 + ((r0 - l0) * x) / scale, b0 - ((b0 - t0) * y) / scale];
  for (let k = 0; k <= 4; k++) {
    const [x, y] = coords([(k * scale) / 4, (k * scale) / 4]);
    add('path', { d: 'M' + l0 + ' ' + y + 'H' + r0 + ' M' + x + ' ' + t0 + 'V' + b0, class: 'ctLine' });
  }
  add('path', { d: 'M' + l0 + ' ' + t0 + 'V' + b0 + 'H' + r0, class: 'ctAxis' });
  add('text', { x: l0 - 24, y: t0 + 5 }, 's');
  add('text', { x: r0 - 58, y: b0 + 30 }, '体積 τ');
  const { left, right } = report.options;
  const [xa, ya] = coords(map.points[left - 1]);
  const [xb, yb] = coords(map.points[right - 1]);
  const path = (d, kind) => add('path', { d, class: 'ctPath ' + kind });
  path('M' + xa + ' ' + ya + 'H' + xb, 'ctCool');
  path('M' + xb + ' ' + ya + 'V' + yb, 'ctWarm');
  function dot(pair, label, kind, r) {
    const [cx, cy] = coords(pair);
    const point = add('circle', { cx, cy, r, class: 'ctDot ' + kind });
    point.appendChild(document.createElementNS(svg.namespaceURI, 'title')).textContent = label;
  }
  map.points.forEach((pair, i) => {
    const id = i + 1;
    if (id === report.measured) return;
    const end = id === left || id === right;
    dot(pair, '点' + id, id === left ? 'ctCool' : id === right ? 'ctWarm' : '', end ? 8 : 6);
  });
  const [x, y] = coords(map.query);
  add('path', {
    d: 'M' + x + ' ' + (y - 10) + 'l10 10-10 10-10-10Z',
    class: 'ctQuery' + (report.measured ? ' known' : ''),
  });
  const occupied = [...map.points, map.query].map((p) => {
    const [a, b] = coords(p);
    return [a - 10, b - 10, a + 10, b + 10];
  });
  occupied.push([0, t0 - 12, 26, t0 + 12], [r0 - 60, b0 + 12, W, H]);
  // The first free place around a point. A name that fits nowhere is left out.
  function label(pair, text) {
    const width = [...text].reduce((w, c) => w + (c > '\u2fff' ? 16 : 9.4), 0),
      [a, b] = coords(pair);
    for (const [dx, dy] of [
      [14, -16],
      [-width - 14, -16],
      [14, 17],
      [-width - 14, 17],
      [-width / 2, -25],
      [-width / 2, 25],
      [14, 0],
      [-width - 14, 0],
      [14, 30],
    ]) {
      const l = a + dx,
        t = b + dy - 10,
        r = l + width,
        u = t + 20;
      if (l < 1 || t < 1 || r > W - 1 || u > H - 1) continue;
      if (occupied.some(([x0, y0, x1, y1]) => x1 > l && x0 < r && y1 > t && y0 < u)) continue;
      occupied.push([l, t, r, u]);
      add('text', { x: l, y: t + 15.5 }, text);
      break;
    }
  }
  label(map.query, '答えの点');
  label(map.points[left - 1], '前（' + left + '）');
  label(map.points[right - 1], '後（' + right + '）');
  if (map.points.length <= 12)
    map.points.forEach((pair, i) => {
      if (![report.measured, left, right].includes(i + 1)) label(pair, String(i + 1));
    });
  $('ctChart').replaceChildren(svg);
  setText(
    'ctPoint',
    '◇ 答えの点 (τ, s) ＝ (' +
      report.query.join(', ') +
      ')　図の範囲は体積 τ が ' +
      map.volume.join('～') +
      '、エントロピー s が ' +
      map.entropy.join('～') +
      '。',
  );
}

function showSupport(items) {
  $('ctSupport').replaceChildren(
    ...items.map(({ type, price, items }) => {
      const group = h('div', el('strong', type));
      for (const [name, w] of items)
        group.append(h('div', el('span', name), el('code', '× ' + (/[+−]/.test(w) ? '(' + w + ')' : w))));
      if (price) group.append(el('p', '両端を決める補助の値　P = ' + price[0] + '　T = ' + price[1], 'fine'));
      return group;
    }),
    el('p', '× の後ろは証明に使う重みです。補助の値は範囲の端を決めるためのもので、測った値とは限りません。', 'fine'),
  );
}

function showBand(r) {
  const [a, b] = r.workBand;
  const box = el('div', null, 'ctBar');
  for (const [width, name] of [
    [a, 'ctWork'],
    [b - a, 'ctOpen'],
    [scale - b, 'ctHeat'],
  ]) {
    const s = el('i', null, name);
    s.style.width = String((100 * width) / scale) + '%';
    box.append(s);
  }
  const key = h(
    'div',
    el('span', '熱を出さない仕事 W'),
    el('span', r.status === 'open' ? 'どちらか決まらない幅' : '分け方が決まった'),
    el('span', '衝撃による加熱 Q'),
  );
  key.children[0].prepend(el('i', null, 'ctWork'));
  if (r.status === 'open') key.children[1].prepend(el('i', null, 'ctOpen'));
  key.children[2].prepend(el('i', null, 'ctHeat'));
  $('ctBand').replaceChildren(box, key);
}

function resultTable(r) {
  const list = $('ctValues');
  list.replaceChildren();
  for (const [x, label] of [
    ['heat', '衝撃による加熱 Q'],
    ['work', '熱を出さない仕事 W'],
    ['energy', '答えの点のエネルギー U'],
    ['rate', '面積・時間あたりの加熱 mQ'],
    ['mass', '面積・時間あたりに通る質量 m'],
  ]) {
    list.append(el('strong', label));
    const row = (title, z) => {
      const bounds = z.down === z.up ? z.down : z.down + ' ～ ' + z.up;
      list.append(h('div', el('span', title), el('code', z.exact), el('span', bounds)));
    };
    if (x === 'mass') row('値', r.mass);
    else if (r.status === 'measured') row('値', r[x].low);
    else {
      row('下限', r[x].low);
      row('上限', r[x].high);
    }
  }
}

function render({ result: r, download }) {
  const known = r.status === 'measured',
    bad = r.status === 'inconsistent';
  show('ctResults');
  setText('ctStatus', r.rows + '点の測定。保存則と証明書を検算しました');
  const link = $('ctSave');
  link.href = download;
  show('ctSave');
  $('ctHero').classList.toggle('bad', bad);
  buildMap(r);
  showSupport(r.support);
  show('ctDetails', !bad);
  show('ctRounding', !bad);
  $('ctOptimal').replaceChildren();
  show('ctMetrics', !bad);
  show('ctBand', !bad);
  $('ctDetails').open = false;
  $('ctValues').replaceChildren();
  $('ctMetrics').replaceChildren();
  $('ctBand').replaceChildren();
  setText('ctQuantity', bad ? '物性表と追加した条件が食い違っています' : '衝撃による加熱 Q（質量あたり）');
  if (bad) {
    setText('ctAnswer', '条件が両立しません');
    setText(
      'ctExplanation',
      r.measured
        ? '答えの点で測った値が、指定した下限を超えていません。'
        : 'すべての条件を満たす材料は存在しないので、加熱は求められません。下限の値を見直してください。',
    );
    return;
  }
  const { heat, work, mass } = r;
  const limits = (z) => z.low.down + ' ～ ' + z.high.up;
  setText('ctAnswer', known ? heat.low.exact : limits(heat));
  setText(
    'ctExplanation',
    known
      ? '答えの点も測ってあるので、加熱が1つに決まります。'
      : '物性表と条件に合う材料なら、加熱は必ずこの間に入ります。両端は指定した桁で外側に丸めてあります。',
  );
  showBand(r);
  const metrics = [
    ['エネルギーの増加 ΔU', r.jump],
    ['熱を出さない仕事 W', known ? work.low.exact : limits(work)],
    ['通る質量 m', mass.exact],
  ];
  if (!known) metrics.unshift(['真ん中の値 ± 誤差の上限', heat.gridMid + ' ± ' + heat.gridRadius]);
  for (const [label, z] of metrics) $('ctMetrics').append(h('div', el('span', label), el('strong', z)));
  for (const [label, z] of [
    ['加熱 Q', heat],
    ['面積・時間あたり mQ', r.rate],
  ]) {
    const { first, last, radius } = z.quantized;
    const value = first === last ? first : '(' + first + ' または ' + last + ')';
    $('ctOptimal').append(h('p', el('strong', label), el('code', value + ' ± ' + radius)));
  }
  resultTable(r);
}

function stale(message = '条件を変更しました。もう一度計算してください。') {
  version++;
  show('ctSave', false);
  $('ctSave').removeAttribute('href');
  show('ctResults', false);
  show('ctError', false);
  setText('ctStatus', message);
}

function fail(error) {
  stale('計算できませんでした');
  setText('ctError', error.message);
  show('ctError');
}
function config() {
  const settings = {
    table: $('ctCSV').value,
    left: $('ctLeft').valueAsNumber,
    right: $('ctRight').valueAsNumber,
    digits: $('ctDigits').valueAsNumber,
  };
  for (const [id, key] of pairs) settings[key] = $(id).value.trim();
  return settings;
}
async function calculate(scroll) {
  stale('分数と根号のまま計算しています');
  const n = version;
  try {
    const report = await request('thermo', JSON.stringify(config()));
    if (n !== version) return;
    render(report);
    pane.scrollTop = 0;
    if (scroll && window.matchMedia('(max-width: 860px)').matches) pane.scrollIntoView({ block: 'start' });
  } catch (e) {
    if (n === version) fail(e);
  }
}
function pick() {
  const id = $('ctPreset').value;
  if (!tables || id === 'custom') return;
  $('ctCSV').value = tables[id === 'conflict' ? 'sensor' : id];
  $('ctLeft').value = 1;
  $('ctRight').value = 2;
  $('ctP').value = '0';
  $('ctT').value = ['sensor', 'double'].includes(id) ? '3' : id === 'conflict' ? '4' : '0';
  $('ctTime').value = id === 'planes' ? '' : '1';
  $('ctDigits').value = 4;
  calculate(false);
}
// Opens with one of the examples, or as it was left.
export async function openThermo(id) {
  if (dialog.open) return;
  dialog.showModal();
  if (id && $('ctPreset').value !== id) {
    $('ctPreset').value = id;
    if (tables) pick();
  }
  if (!tables) {
    try {
      const n = version;
      tables = await request('thermo/examples');
      if (version === n) pick();
    } catch (e) {
      fail(e);
    }
  }
}
$('ctClose').onclick = () => dialog.close();
$('ctPreset').onchange = pick;
form.oninput = (e) => {
  if (e.target !== $('ctPreset')) {
    $('ctPreset').value = 'custom';
    stale();
  }
};
form.onsubmit = (e) => {
  e.preventDefault();
  calculate(true);
};
dialog.addEventListener('keydown', (e) => {
  if (e.key === 'Enter' && (e.metaKey || e.ctrlKey)) {
    e.preventDefault();
    form.requestSubmit();
  }
});
$('ctClear').onclick = () => {
  $('ctP').value = '0';
  $('ctT').value = '0';
  $('ctPreset').value = 'custom';
  stale();
  form.requestSubmit();
};
$('ctFile').onclick = () => {
  const chooser = el('input');
  chooser.type = 'file';
  chooser.accept = '.csv,.txt';
  chooser.onchange = async () => {
    const file = chooser.files[0];
    if (!file) return;
    stale();
    const n = version;
    try {
      if (file.size > 98304) throw Error('CSV は96 KiB以下にしてください。');
      const raw = new TextDecoder('utf-8', { fatal: true }).decode(await file.arrayBuffer());
      if (n !== version) return;
      $('ctCSV').value = raw;
      $('ctPreset').value = 'custom';
    } catch (e) {
      if (n === version) fail(e instanceof TypeError ? Error('UTF-8 の CSV を選んでください。') : e);
    }
  };
  chooser.click();
};
