export const $ = (id) => document.getElementById(id);
export function el(tag, text, cls) {
  const node = document.createElement(tag);
  if (text != null) node.textContent = text;
  if (cls) node.className = cls;
  return node;
}
export function h(tag, ...children) {
  const node = document.createElement(tag);
  node.append(...children);
  return node;
}
export function option(list, name, value) {
  list.add(new Option(name, String(value)));
}
export const clamp = (x, a, b) => Math.min(b, Math.max(a, x));
export function fmt(x, prec = 6) {
  if (!Number.isFinite(x)) return '—';
  if (x === 0) return '0';
  if (Number.isInteger(x) && Math.abs(x) >= 1e3 && Math.abs(x) < 1e9)
    return x.toLocaleString('ja-JP');
  return Math.abs(x) < 1e-3 || Math.abs(x) >= 1e6
    ? Number(x.toPrecision(prec)).toExponential().replace('e+', 'e')
    : Number(x.toPrecision(prec)).toString();
}
// Convert the exact binary rational to an outward decimal bound. Parsing
// the result back as Number before display could undo the directed step.
export function boundText(x, up, prec = 8) {
  if (!Number.isFinite(x)) return '—';
  if (x === 0) return '0';
  const bits = new DataView(new ArrayBuffer(8));
  bits.setFloat64(0, Math.abs(x));
  const word = bits.getBigUint64(0);
  const exp = Number(word >> 52n);
  const mantissa = (word & ((1n << 52n) - 1n)) + (exp ? 1n << 52n : 0n);
  const shift = (exp || 1) - 1075;
  const digits = (
    shift < 0 ? mantissa * 5n ** BigInt(-shift) : mantissa << BigInt(shift)
  ).toString();
  let e = digits.length - 1 + Math.min(0, shift);
  let kept = digits.slice(0, prec);
  if (up === x > 0 && /[1-9]/.test(digits.slice(prec))) {
    kept = (BigInt(kept) + 1n).toString();
    if (kept.length > prec) e++;
  }
  kept = kept.replace(/0+$/, '');
  const sign = x < 0 ? '-' : '';
  if (e < -3 || e >= 6)
    return sign + kept[0] + (kept.length > 1 ? '.' + kept.slice(1) : '') + 'e' + e;
  if (e < 0) return sign + '0.' + '0'.repeat(-1 - e) + kept;
  if (e + 1 >= kept.length) return sign + kept.padEnd(e + 1, '0');
  return sign + kept.slice(0, e + 1) + '.' + kept.slice(e + 1);
}

export const units = (x) => (x && x !== '1' ? ' ' + x : '');
export function show(target, yes = true) {
  $(target).hidden = !yes;
}
export function setText(target, text) {
  $(target).textContent = text;
}
export function setPressed(target, yes) {
  $(target).setAttribute('aria-pressed', String(yes));
}
export function pressed(target) {
  return $(target).getAttribute('aria-pressed') === 'true';
}
export function ctx2d(canvas, options) {
  const { width: w, height: h } = canvas.getBoundingClientRect();
  const d = Math.min(window.devicePixelRatio || 1, 3);
  const W = Math.round(w * d),
    H = Math.round(h * d);
  if (W !== canvas.width || H !== canvas.height) {
    canvas.width = W;
    canvas.height = H;
  }
  const c = canvas.getContext('2d', options);
  c.setTransform(d, 0, 0, d, 0, 0);
  c.clearRect(0, 0, w, h);
  return { c, w, h };
}
export function icon(name) {
  const d = {
    aero: 'M2 8 H5 C10 8 9 3 15 3 L22 3 M2 16 H5 C10 16 9 21 15 21 H22 M2 12 H7 M11 12 A4 4 0 1 0 19 12 A4 4 0 1 0 11 12',
    pipe: 'M2 6 H13 A6 6 0 0 1 19 12 V21 M2 12 H11 A2 2 0 0 1 13 14 V21 M11 19 H21 M5 4 V14',
    thermal: 'M9 3 A2.5 2.5 0 0 1 14 3 V12 A5 5 0 1 1 9 12 Z M11.5 7 V17 M17 5 H21 M17 9 H20',
    coupled:
      'M1 13 Q4 10 7 13 T13 13 T22 13 M3 18 Q6 15 9 18 T15 18 T22 18 M6 12 A5 5 0 1 1 16 12 M22 3 L19 10 M17 6 H13',
    arc: 'M2 7 H22 M2 12 H22 M2 15 Q12 25 22 15 M12 2 V22 M9 4 L12 2 L15 4',
    impact: 'M1 12 H8 M5 9 L8 12 L5 15 M10 3 L14 21 M16 4 V20 H22 V4 Z M16 11 L22 5 M16 17 L22 11',
    shock: 'M2 20 L20 13 V20 Z M2 20 L15 3 M2 9 H8 M5 6 L8 9 L5 12',
    water: 'M1 11 Q4 7 8 11 T15 11 T23 11 M1 17 Q4 13 8 17 T15 17 T23 17 M3 4 H17',
    time: 'M3 12 A9 9 0 1 0 6 5 L3 8 M3 2 V8 H9 M12 7 V12 L16 14',
    save: 'M12 2 V15 M7 10 L12 15 L17 10 M4 14 V20 H20 V14',
    reset: 'M3 10 Q6 4 12 4 A8 8 0 1 1 5 16 M3 4 V10 H9',
    play: 'M6 4 L20 12 L6 20 Z',
    fit: 'M3 9 V3 H9 M15 3 H21 V9 M3 15 V21 H9 M15 21 H21 V15 M7 9 H17 V15 H7 Z',
    expand: 'M14 4 H20 V10 M20 4 L14 10 M10 20 H4 V14 M4 20 L10 14',
  };
  const ns = 'http://www.w3.org/2000/svg';
  const svg = document.createElementNS(ns, 'svg'),
    path = document.createElementNS(ns, 'path');
  for (const [k, v] of Object.entries({
    width: 18,
    height: 18,
    viewBox: '0 0 24 24',
    stroke: 'currentColor',
    fill: 'none',
    'stroke-width': '1.7',
    'stroke-linecap': 'round',
    'stroke-linejoin': 'round',
    'aria-hidden': 'true',
  }))
    svg.setAttribute(k, v);
  path.setAttribute('d', d[name]);
  svg.append(path);
  return svg;
}
export function icons() {
  for (const n of document.querySelectorAll('[data-icon]')) n.prepend(icon(n.dataset.icon));
}

export async function request(path, body, raw = false) {
  const response = await fetch(
    path,
    body === undefined ? {} : { method: 'POST', headers: { 'X-Kasumi': '1' }, body },
  );
  if (!response.ok) throw Error((await response.json()).error || '読み込みに失敗しました。');
  return raw ? response.arrayBuffer() : response.json();
}

// Hand the checked bytes to the browser so there is no second fetch
// between checking the response and starting the download.
export async function checkedFile(r, archive) {
  const type = archive ? 'application/zip' : 'text/csv';
  const label = archive ? 'ZIP' : 'CSV';
  if (r.status !== 200) throw Error(label + ' の取得に失敗しました（HTTP ' + r.status + '）。');
  if (r.headers.get('Content-Type')?.split(';')[0].trim().toLowerCase() !== type)
    throw Error('応答が ' + label + ' 形式ではありません。');
  const data = await r.blob();
  if (!data.size) throw Error(label + ' が空です。');
  return data;
}
export function saveFile(data, filename) {
  const a = el('a');
  a.href = URL.createObjectURL(data);
  a.download = filename;
  a.click();
  setTimeout(() => URL.revokeObjectURL(a.href), 60000);
}

export function decode(bytes) {
  const i = new Uint8Array(bytes).indexOf(10);
  if (i < 0) throw Error('表示データの見出しを確認できません。');
  const meta = JSON.parse(new TextDecoder().decode(new Uint8Array(bytes, 0, i)));
  const Scalars = meta.dtype === 'float64' ? Float64Array : Float32Array;
  return [meta, new Scalars(bytes.slice(i + 1))];
}
let timer;
export function toast(message) {
  clearTimeout(timer);
  setText('toast', message);
  show('toast');
  timer = setTimeout(() => show('toast', false), 3400);
}
export const modelNames = {
  aero: '流体力',
  coupled: '三相連成',
  pipe: '配管',
  thermal: '伝熱',
  water: '自由水面',
  shock: '衝撃波',
  impact: '気液固',
  arc: '曲面連成',
};
export const modelDim = (key, p) =>
  ['water', 'impact', 'arc', 'coupled'].includes(key)
    ? 3
    : key === 'shock'
      ? p.case === 'tube'
        ? 1
        : 2
      : ['round', 'duct', 'annular', 'solid', 'sphere', 'cuboid'].includes(p.shape)
        ? 3
        : 2;
export const isBody = (p) =>
  ['circle', 'sphere', 'plate', 'cuboid', 'profile', 'solid'].includes(p.shape);
