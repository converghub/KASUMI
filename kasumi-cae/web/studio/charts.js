// Line charts on a canvas, drawn with the colours of the current theme.
import { ctx2d, fmt, powers, clamp } from './util.js';
import { nice } from './stage.js';

const token = (k) => getComputedStyle(document.documentElement).getPropertyValue(k).trim();
const useLog = (item) => /残差/.test(item.y) && item.data.every((p) => p[1] > 0);

function extent(data) {
  let a = Infinity,
    b = -Infinity,
    lo = Infinity,
    hi = -Infinity;
  for (const [x, y] of data) {
    a = Math.min(a, x);
    b = Math.max(b, x);
    if (!Number.isFinite(y)) continue;
    lo = Math.min(lo, y);
    hi = Math.max(hi, y);
  }
  return [a, b, lo, hi];
}
function ticks(lo, hi, count) {
  const step = nice((hi - lo) / count),
    out = [];
  for (let k = Math.ceil(lo / step - 1e-9); k * step <= hi + step * 1e-9; k++) out.push(k * step);
  return out;
}

export function spark(canvas, data, color = token('--faint')) {
  const { c, w, h } = ctx2d(canvas);
  if (!w || data.length < 2) return;
  const [a, b, lo, hi] = extent(data);
  const X = (x) => ((x - a) / (b - a || 1)) * w,
    Y = (y) => h - 2 - ((y - lo) / (hi - lo || 1)) * (h - 5);
  c.beginPath();
  data.forEach(([x, y], i) => (i ? c.lineTo(X(x), Y(y)) : c.moveTo(X(x), Y(y))));
  c.strokeStyle = color;
  c.lineWidth = 1.4;
  c.lineJoin = 'round';
  c.stroke();
  c.lineTo(w, h);
  c.lineTo(0, h);
  c.globalAlpha = 0.12;
  c.fillStyle = color;
  c.fill();
}

// cursor: pointer position in CSS pixels, time: value on the x axis.
export function chart(canvas, item, { cursor = null, time = null } = {}) {
  const { c, w, h } = ctx2d(canvas);
  if (w < 140 || !item?.data.length) return;
  const log = useLog(item);
  const data = log ? item.data.map(([x, y]) => [x, Math.log10(y)]) : item.data;
  let [min, max, lo, hi] = extent(data);
  if (lo === hi) {
    const pad = Math.abs(lo) * 0.1 || 1;
    lo -= pad;
    hi += pad;
  } else if (!log) {
    if (lo > 0 && lo < 0.35 * hi) lo = 0;
    if (hi < 0 && hi > 0.35 * lo) hi = 0;
    const pad = (hi - lo) * 0.06;
    if (lo !== 0) lo -= pad;
    if (hi !== 0) hi += pad;
  }
  if (min === max) {
    min--;
    max++;
  }
  const text = token('--text'),
    mute = token('--mute'),
    grid = token('--line'),
    ink = token('--series');
  const sans = '-apple-system, "Hiragino Sans", system-ui, sans-serif';
  c.font = '14px ' + sans;
  const ys = log
    ? Array.from({ length: Math.floor(hi) - Math.ceil(lo) + 1 }, (_, i) => Math.ceil(lo) + i).filter(
        (_, i, a) => i % Math.max(1, Math.ceil(a.length / 6)) === 0,
      )
    : ticks(lo, hi, 4.5);
  const label = (v) => (log ? powers('1e' + v).replace('1×', '') : fmt(Number(v.toPrecision(6)), 5));
  const left = Math.max(56, ...ys.map((v) => c.measureText(label(v)).width + 18)),
    right = w - 20,
    top = 46,
    bottom = h - 56;
  const X = (x) => left + ((x - min) / (max - min)) * (right - left),
    Y = (y) => bottom - ((y - lo) / (hi - lo)) * (bottom - top);
  c.lineWidth = 1;
  c.textBaseline = 'middle';
  for (const v of ys) {
    c.strokeStyle = grid;
    c.beginPath();
    c.moveTo(left, Math.round(Y(v)) + 0.5);
    c.lineTo(right, Math.round(Y(v)) + 0.5);
    c.stroke();
    c.fillStyle = mute;
    c.textAlign = 'right';
    c.fillText(label(v), left - 11, Y(v));
  }
  c.textAlign = 'center';
  for (const v of ticks(min, max, clamp((right - left) / 116, 2, 9)))
    c.fillText(fmt(Number(v.toPrecision(6)), 5), X(v), bottom + 17);
  c.fillStyle = token('--soft');
  c.textAlign = 'left';
  c.fillText(item.y + (log ? '（対数目盛）' : ''), 2, 12);
  c.textAlign = 'right';
  c.fillText(item.x, right, h - 11);

  c.beginPath();
  data.forEach(([x, y], i) => (i ? c.lineTo(X(x), Y(y)) : c.moveTo(X(x), Y(y))));
  c.strokeStyle = ink;
  c.lineWidth = 2.5;
  c.lineJoin = 'round';
  c.stroke();
  const base = clamp(Y(log ? lo : 0), top, bottom);
  c.lineTo(X(data.at(-1)[0]), base);
  c.lineTo(X(data[0][0]), base);
  c.globalAlpha = 0.1;
  c.fillStyle = ink;
  c.fill();
  c.globalAlpha = 1;
  if (data.length < 24)
    for (const [x, y] of data) {
      c.beginPath();
      c.arc(X(x), Y(y), 4, 0, 7);
      c.fillStyle = ink;
      c.fill();
    }
  const target = cursor != null ? min + ((cursor - left) / (right - left)) * (max - min) : time;
  if (target == null) return;
  let at = 0;
  data.forEach(([x], i) => {
    if (Math.abs(x - target) < Math.abs(data[at][0] - target)) at = i;
  });
  const [x, y] = item.data[at],
    px = X(x),
    py = Y(data[at][1]);
  c.strokeStyle = mute;
  c.lineWidth = 1;
  c.beginPath();
  c.moveTo(px, top - 4);
  c.lineTo(px, bottom);
  c.stroke();
  c.beginPath();
  c.arc(px, py, 7, 0, 7);
  c.fillStyle = token('--card');
  c.fill();
  c.beginPath();
  c.arc(px, py, 5, 0, 7);
  c.fillStyle = text;
  c.fill();
  const note = fmt(x, 5) + '   ' + fmt(y, 6);
  c.font = '600 16px ' + sans;
  const half = c.measureText(note).width / 2;
  c.textAlign = 'center';
  c.fillStyle = text;
  c.fillText(note, clamp(px, left + half, right - half), top - 18);
}
