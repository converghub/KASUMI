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
// 5.07e-10 as people write it: 5.07×10⁻¹⁰. A bare power drops the 1×.
export const powers = (text) =>
  text.replace(/(\d)e(-?)(\d+)/g, (_, d, sign, n) => d + '×10' + (sign && '⁻') + [...n].map((c) => '⁰¹²³⁴⁵⁶⁷⁸⁹'[c]).join(''));
export const clamp = (x, a, b) => Math.min(b, Math.max(a, x));
export function fmt(x, prec = 6) {
  if (!Number.isFinite(x)) return '—';
  if (x === 0) return '0';
  if (Number.isInteger(x) && Math.abs(x) >= 1e3 && Math.abs(x) < 1e9) return x.toLocaleString('ja-JP');
  return Math.abs(x) < 1e-3 || Math.abs(x) >= 1e6
    ? powers(Number(x.toPrecision(prec)).toExponential().replace('e+', 'e'))
    : Number(x.toPrecision(prec))
        .toString()
        .replace(/^-?\d{4,}/, (n) => n.replace(/\B(?=(\d{3})+$)/g, ','));
}
// Round steps for an axis from A to B with about n intervals.
export function steps(A, B, n) {
  const raw = (B - A) / Math.max(1, n);
  if (!(raw > 0)) return [A];
  const p = 10 ** Math.floor(Math.log10(raw));
  const step = [1, 2, 2.5, 5, 10].find((k) => k * p >= raw * 0.999) * p;
  const out = [];
  for (let k = Math.ceil(A / step - 1e-9); k * step <= B + 1e-9 * step; k++) out.push(+(k * step).toPrecision(12));
  return out;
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
  const digits = (shift < 0 ? mantissa * 5n ** BigInt(-shift) : mantissa << BigInt(shift)).toString();
  let e = digits.length - 1 + Math.min(0, shift);
  let kept = digits.slice(0, prec);
  if (up === x > 0 && /[1-9]/.test(digits.slice(prec))) {
    kept = (BigInt(kept) + 1n).toString();
    if (kept.length > prec) e++;
  }
  kept = kept.replace(/0+$/, '');
  const sign = x < 0 ? '-' : '';
  if (e < -3 || e >= 6) return sign + kept[0] + (kept.length > 1 ? '.' + kept.slice(1) : '') + 'e' + e;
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
export function ctx2d(canvas) {
  const { width: w, height: h } = canvas.getBoundingClientRect();
  const d = Math.min(window.devicePixelRatio || 1, 3);
  const W = Math.round(w * d),
    H = Math.round(h * d);
  if (W !== canvas.width || H !== canvas.height) {
    canvas.width = W;
    canvas.height = H;
  }
  const c = canvas.getContext('2d');
  c.setTransform(d, 0, 0, d, 0, 0);
  c.clearRect(0, 0, w, h);
  return { c, w, h };
}
export function icon(name) {
  const d = {
    aero: 'M2 8 H5 C10 8 9 3 15 3 L22 3 M2 16 H5 C10 16 9 21 15 21 H22 M2 12 H7 M11 12 A4 4 0 1 0 19 12 A4 4 0 1 0 11 12',
    pipe: 'M2 6 H13 A6 6 0 0 1 19 12 V21 M2 12 H11 A2 2 0 0 1 13 14 V21 M11 19 H21 M5 4 V14',
    thermal: 'M9 3 A2.5 2.5 0 0 1 14 3 V12 A5 5 0 1 1 9 12 Z M11.5 7 V17 M17 5 H21 M17 9 H20',
    arc: 'M2 7 H22 M2 12 H22 M2 15 Q12 25 22 15 M12 2 V22 M9 4 L12 2 L15 4',
    impact: 'M1 12 H8 M5 9 L8 12 L5 15 M10 3 L14 21 M16 4 V20 H22 V4 Z M16 11 L22 5 M16 17 L22 11',
    shock: 'M2 20 L20 13 V20 Z M2 20 L15 3 M2 9 H8 M5 6 L8 9 L5 12',
    water: 'M1 11 Q4 7 8 11 T15 11 T23 11 M1 17 Q4 13 8 17 T15 17 T23 17 M3 4 H17',
    thermo: 'M4 4 V20 H20 M8 8 H13 M8 15 H13 M10.5 8 V15 M15.5 5 H20.5 M15.5 11 H20.5 M18 5 V11',
    home: 'M4 11 L12 4 L20 11 V20 H14.5 V14.5 H9.5 V20 H4 Z',
    sliders: 'M4 7 H13 M19 7 H20 M16 4.5 A2.5 2.5 0 1 0 16 9.5 A2.5 2.5 0 1 0 16 4.5 M4 17 H5 M11 17 H20 M8 14.5 A2.5 2.5 0 1 0 8 19.5 A2.5 2.5 0 1 0 8 14.5',
    time: 'M3 12 A9 9 0 1 0 6 5 L3 8 M3 2 V8 H9 M12 7 V12 L16 14',
    save: 'M12 2 V15 M7 10 L12 15 L17 10 M4 14 V20 H20 V14',
    reset: 'M3 10 Q6 4 12 4 A8 8 0 1 1 5 16 M3 4 V10 H9',
    play: 'M6 4 L20 12 L6 20 Z',
    fit: 'M3 9 V3 H9 M15 3 H21 V9 M3 15 V21 H9 M15 21 H21 V15 M7 9 H17 V15 H7 Z',
    expand: 'M14 4 H20 V10 M20 4 L14 10 M10 20 H4 V14 M4 20 L10 14',
    pause: 'M8 5 V19 M16 5 V19',
    plus: 'M12 5 V19 M5 12 H19',
    search: 'M11 4 A7 7 0 1 0 11 18 A7 7 0 1 0 11 4 M16 16 L21 21',
    half: 'M12 3 A9 9 0 1 0 12 21 A9 9 0 1 0 12 3 M12 3 V21 M12 8 H20 M12 12 H21 M12 16 H20',
    help: 'M12 3 A9 9 0 1 0 12 21 A9 9 0 1 0 12 3 M9.3 9.5 A2.7 2.7 0 1 1 12 12.4 V14 M12 17 V17.01',
    info: 'M12 3 A9 9 0 1 0 12 21 A9 9 0 1 0 12 3 M12 11 V16.5 M12 7.7 V7.71',
    panel: 'M5 4 H19 A2 2 0 0 1 21 6 V18 A2 2 0 0 1 19 20 H5 A2 2 0 0 1 3 18 V6 A2 2 0 0 1 5 4 M15 4 V20',
    cube: 'M12 3 L20 7.5 V16.5 L12 21 L4 16.5 V7.5 Z M4 7.5 L12 12 L20 7.5 M12 12 V21',
    ruler: 'M3 16 L16 3 L21 8 L8 21 Z M7 12 L9 14 M10 9 L13 12 M13 6 L15 8',
    compare: 'M4 5 H10 V19 H4 Z M14 5 H20 V19 H14 Z',
    camera: 'M4 7 H8 L9.5 5 H14.5 L16 7 H20 V19 H4 Z M12 9.5 A3.5 3.5 0 1 0 12 16.5 A3.5 3.5 0 1 0 12 9.5',
    film: 'M4 5 H20 V19 H4 Z M8 5 V19 M16 5 V19 M4 9.6 H8 M4 14.3 H8 M16 9.6 H20 M16 14.3 H20',
    close: 'M6 6 L18 18 M18 6 L6 18',
    check: 'M5 12.5 L10 17.5 L19 7',
    chart: 'M4 4 V20 H20 M8 15 L12 10 L15 13 L20 6',
    chevron: 'M8 10 L12 14 L16 10',
    trash: 'M4 7 H20 M9 7 V4 H15 V7 M6 7 L7 20 H17 L18 7 M10 11 V16 M14 11 V16',
    file: 'M6 3 H14 L19 8 V21 H6 Z M14 3 V8 H19',
    turn: 'M4 12 A8 4 0 1 0 12 8 M12 5 L15.5 8 L12 11',
    table: 'M4 5 H20 V19 H4 Z M4 10 H20 M10 5 V19 M4 14.5 H20',
    book: 'M12 6.5 C10 5 7.5 4.6 4.5 5 V18 C7.5 17.7 10 18 12 19.5 C14 18 16.5 17.7 19.5 18 V5 C16.5 4.6 14 5 12 6.5 Z M12 6.5 V19.5',
    coupled: 'M2 6 L12 2 L22 6 L12 10 Z M2 6 V18 L12 22 L22 18 V6 M12 10 V22 M2 12 L12 16 L22 12',
    layers: 'M12 4 L21 9 L12 14 L3 9 Z M3 13.5 L12 18.5 L21 13.5',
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
  path.setAttribute('d', d[name] || '');
  svg.append(path);
  return svg;
}
export function icons() {
  for (const n of document.querySelectorAll('[data-icon]')) n.replaceChildren(icon(n.dataset.icon));
}
export function setIcon(node, name) {
  if (node.dataset.icon === name) return;
  node.dataset.icon = name;
  node.replaceChildren(icon(name));
}

export async function request(path, body, raw = false) {
  const response = await fetch(
    path,
    body === undefined ? {} : { method: 'POST', headers: { 'X-Kasumi': '1' }, body },
  );
  if (!response.ok) throw Error((await response.json()).error || '読み込みに失敗しました。');
  return raw ? response.arrayBuffer() : response.json();
}

// Choices about the screen, kept beside the results.
export const settings = {};
export async function loadSettings() {
  Object.assign(settings, await request('settings').catch(() => ({})));
}
export function keep(name, value) {
  settings[name] = value;
  request('settings', JSON.stringify({ [name]: value })).catch(() => {});
}

export function decode(bytes) {
  const i = new Uint8Array(bytes).indexOf(10);
  if (i < 0) throw Error('表示データの見出しを確認できません。');
  const meta = JSON.parse(new TextDecoder().decode(new Uint8Array(bytes, 0, i)));
  const Scalars = meta.dtype === 'float64' ? Float64Array : Float32Array;
  return [meta, new Scalars(bytes.slice(i + 1))];
}
export const modelNames = {
  aero: '流体力',
  pipe: '配管',
  thermal: '伝熱',
  water: '水の波',
  shock: '衝撃波',
  impact: '気体から固体',
  arc: '曲面の衝撃',
};
export const modelDim = (key, p) =>
  ['water', 'impact', 'arc'].includes(key)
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
