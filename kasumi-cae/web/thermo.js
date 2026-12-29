import { $, el, h, request, setText, show } from './util.js';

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

function buildMap(report) {
  const map = report.map;
  const svg = document.createElementNS('http://www.w3.org/2000/svg', 'svg');
  svg.setAttribute('viewBox', '0 0 294 182');
  svg.setAttribute('role', 'img');
  svg.setAttribute(
    'aria-label',
    '横軸は比体積、縦軸はエントロピー。緑の破線が等エントロピー圧縮、橙色の破線が等容加熱。',
  );
  function add(name, attrs, text) {
    const e = document.createElementNS(svg.namespaceURI, name);
    for (const [key, value] of Object.entries(attrs)) e.setAttribute(key, value);
    if (text != null) e.textContent = text;
    svg.appendChild(e);
    return e;
  }
  function coords([x, y]) {
    return [28 + (248 * x) / scale, 151 - (134 * y) / scale];
  }
  for (let k = 0; k <= 4; k++) {
    const [x, y] = coords([(k * scale) / 4, (k * scale) / 4]);
    add('path', { d: 'M28 ' + y + 'H276 M' + x + ' 17V151', stroke: '#e0e8e8' });
  }
  add('path', { d: 'M28 17V151H276', fill: 'none', stroke: '#92a7ab' });
  add('text', { x: 6, y: 19 }, 's');
  add('text', { x: 274, y: 176 }, 'τ');
  const { left, right } = report.options;
  const [xa, ya] = coords(map.points[left - 1]);
  const [xb, yb] = coords(map.points[right - 1]);
  const path = (d, stroke) =>
    add('path', { d, stroke, 'stroke-width': 2, 'stroke-dasharray': '5 3', fill: 'none' });
  path('M' + xa + ' ' + ya + 'H' + xb, '#047667');
  path('M' + xb + ' ' + ya + 'V' + yb, '#cf6625');
  function dot(pair, label, fill, r) {
    const [cx, cy] = coords(pair);
    const point = add('circle', { cx, cy, r, fill, stroke: '#fff', 'stroke-width': 1.4 });
    point.appendChild(document.createElementNS(svg.namespaceURI, 'title')).textContent = label;
    return [cx, cy];
  }
  map.points.forEach((pair, i) => {
    const id = i + 1;
    if (id === report.measured) return;
    dot(
      pair,
      '点' + id,
      id === left ? '#006d63' : id === right ? '#da712e' : '#7799aa',
      id === left || id === right ? 6 : 4.6,
    );
  });
  const [x, y] = coords(map.query);
  add('path', {
    d: 'M' + x + ' ' + (y - 7) + 'l7 7-7 7-7-7Z',
    fill: report.measured ? '#263d55' : 'white',
    stroke: '#263d55',
    'stroke-width': 2,
  });
  const occupied = [...map.points, map.query].map((p) => {
    const [a, b] = coords(p);
    return [a - 7, b - 7, a + 7, b + 7];
  });
  occupied.push([0, 0, 16, 22], [266, 162, 294, 182]);
  function label(pair, text, width) {
    const [a, b] = coords(pair);
    for (const [dx, dy] of [
      [9, -4],
      [-width - 9, -4],
      [9, 8],
      [-width - 9, 8],
      [-width / 2, -15],
      [-width / 2, 15],
      [9, -15],
      [9, 15],
      [9, 19],
    ]) {
      const l = a + dx,
        t = b + dy - 7,
        r = l + width,
        u = t + 14;
      if (
        l < 1 ||
        t < 1 ||
        r > 293 ||
        u > 181 ||
        occupied.some(([x0, y0, x1, y1]) => x1 > l && x0 < r && y1 > t && y0 < u)
      )
        continue;
      occupied.push([l, t, r, u]);
      add('text', { x: l, y: t + 11 }, text);
      break;
    }
  }
  label(map.query, report.measured ? '評価点 ' + report.measured : '評価点', report.measured ? 58 : 34);
  label(map.points[left - 1], '前 ' + left, 16 + 7 * String(left).length);
  label(map.points[right - 1], '後 ' + right, 16 + 7 * String(right).length);
  if (map.points.length <= 12)
    map.points.forEach((pair, i) => {
      if (![report.measured, left, right].includes(i + 1))
        label(pair, String(i + 1), 7 * String(i + 1).length);
    });
  $('ctChart').replaceChildren(svg);
  setText(
    'ctPoint',
    '◇ 評価点 (τ, s) ＝ (' +
      report.query.join(', ') +
      ')　図の範囲は τ が ' +
      map.volume.join('～') +
      '、s が ' +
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
      if (price) group.append(el('p', '支持値　P = ' + price[0] + '　T = ' + price[1], 'ct-note'));
      return group;
    }),
    el('p', '× の後ろは証明に使う重みです。支持値は端点を定める補助量で、実測値とは限りません。', 'ct-note'),
  );
}

function showBand(r) {
  const [a, b] = r.workBand;
  const box = el('div', null, 'ct-bar');
  for (const [width, name] of [
    [a, 'ct-work'],
    [b - a, 'ct-uncertain'],
    [scale - b, 'ct-heat'],
  ]) {
    const s = el('i', null, name);
    s.style.width = String((100 * width) / scale) + '%';
    box.append(s);
  }
  const key = h(
    'div',
    el('span', '可逆仕事 W'),
    el('span', r.status === 'open' ? '配分の幅' : '配分が確定'),
    el('span', '衝撃加熱 Q'),
  );
  key.children[0].prepend(el('i', null, 'ct-work'));
  if (r.status === 'open') key.children[1].prepend(el('i', null, 'ct-uncertain'));
  key.children[2].prepend(el('i', null, 'ct-heat'));
  $('ctBand').replaceChildren(box, key);
}

function resultTable(r) {
  const list = $('ctValues');
  list.replaceChildren();
  for (const [x, label] of [
    ['heat', '衝撃加熱 Q'],
    ['work', '可逆仕事 W'],
    ['energy', '評価点の U'],
    ['rate', '単位面積・時間あたりの加熱 mQ'],
    ['mass', '質量流束 m'],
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
  setText('ctStatus', r.rows + '点　保存式・物性表・証明書を検算済み');
  const link = $('ctSave');
  link.href = download;
  show('ctSave');
  $('ctHero').classList.toggle('ct-conflict', bad);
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
  setText('ctQuantity', bad ? '物性表と追加条件の整合性' : '衝撃加熱 Q　単位質量あたり');
  if (bad) {
    setText('ctAnswer', '条件が両立しません');
    setText(
      'ctExplanation',
      r.measured
        ? '評価点の測定値が指定した下限を超えていません。'
        : '全ての条件を満たす物性関数が存在しないため、加熱量は返せません。下限の値を見直してください。',
    );
    return;
  }
  const { heat, work, mass } = r;
  const limits = (z) => z.low.down + ' ～ ' + z.high.up;
  setText('ctAnswer', known ? heat.low.exact : limits(heat));
  setText(
    'ctExplanation',
    known
      ? '測定値から加熱量が一意に決まります。'
      : '表示は両端を含む最小の小数区間です。真の範囲は開区間です。',
  );
  showBand(r);
  const metrics = [
    ['内部エネルギー増加 ΔU', r.jump],
    ['可逆仕事 W', known ? work.low.exact : limits(work)],
    ['質量流束 m', mass.exact],
  ];
  if (!known) metrics.unshift(['表示区間の中点 ± 保証誤差', heat.gridMid + ' ± ' + heat.gridRadius]);
  for (const [label, z] of metrics) $('ctMetrics').append(h('div', el('span', label), el('strong', z)));
  for (const [label, z] of [
    ['衝撃加熱 Q', heat],
    ['加熱率 mQ', r.rate],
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
  stale('有理数と根号を使って検算中…');
  const n = version;
  try {
    const report = await request('thermo', JSON.stringify(config()));
    if (n !== version) return;
    render(report);
    pane.scrollTop = 0;
    if (scroll && window.matchMedia('(max-width:800px)').matches) pane.scrollIntoView({ block: 'start' });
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
  $('ctDigits').value = 12;
  calculate(false);
}
$('openThermo').onclick = async () => {
  dialog.showModal();
  if (!tables) {
    try {
      const n = version;
      tables = await request('thermo/examples');
      if (version === n) pick();
    } catch (e) {
      fail(e);
    }
  }
};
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
