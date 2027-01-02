// Sections of the gas-liquid-solid impact, drawn on the 2D canvas. Labels use
// the saved nondimensional units. Colours cannot be used to recompute a force.
import { clamp, fmt, el, decode, steps } from './util.js';
import { lut as table } from './colors.js';

// tones(field, values) gives {lo, hi, scale}.
export function plane(bytes, tones) {
  const [m, raw] = decode(bytes);
  let [w, h] = m.size;
  let x = raw.subarray(0, w),
    y = raw.subarray(w, w + h),
    layers = m.channels.map((_, i) => raw.subarray(w + h + i * w * h, w + h + (i + 1) * w * h));
  if (m.arc && m.axes === 'xy') {
    // Gas, liquid and solid side by side in every section.
    const turn = (a) => {
      const out = new a.constructor(w * h);
      for (let j = 0; j < h; j++) for (let i = 0; i < w; i++) out[i * h + j] = a[j * w + i];
      return out;
    };
    layers = layers.map(turn);
    if (layers.length === 3) layers = [layers[0], layers[2], layers[1]];
    m.axes = 'yx';
    [w, h, x, y] = [h, w, y, x];
  }
  const values = layers[0];
  const img = el('canvas');
  img.width = w;
  img.height = h;
  const c = img.getContext('2d');
  const image = c.createImageData(w, h);
  const colors = tones(m.channels[0], values),
    { lo, hi } = colors;
  const lut = table(colors.scale);
  const map = (v) => (hi === lo ? 128 : clamp(Math.round(((v - lo) / (hi - lo)) * 255), 0, 255));
  for (let j = 0; j < h; j++)
    for (let i = 0; i < w; i++) {
      const z = values[j * w + i];
      if (!Number.isFinite(z)) continue;
      const b = 4 * map(z),
        k = 4 * ((h - 1 - j) * w + i);
      for (let a = 0; a < 4; a++) image.data[k + a] = lut[b + a];
    }
  const pixels = m.arc || (m.rectilinear && m.axes[0] === 'x') ? image.data : null;
  if (!pixels) c.putImageData(image, 0, 0);
  const velocity = layers.length === 3 ? [layers[1], layers[2]] : null;
  return { m, colors, img, pixels, velocity, w, h, x, y, values };
}

function sample(a, x, y, w) {
  const i = Math.floor(x),
    j = Math.floor(y),
    s = j * w + i;
  const u = x - i,
    v = y - j;
  return (1 - v) * ((1 - u) * a[s] + u * a[s + 1]) + v * ((1 - u) * a[s + w] + u * a[s + w + 1]);
}

// Physical positions, not equally spaced array indices. The two samples
// on opposite sides of a front can be one representable step apart.
function fractional(axis, t, nonuniform) {
  if (!nonuniform || t <= 0 || t >= 1) return t * (axis.length - 1);
  const p = (1 - t) * axis[0] + t * axis.at(-1);
  let lo = 0,
    hi = axis.length - 1;
  while (hi - lo > 1) {
    const mid = (lo + hi) >> 1;
    if (axis[mid] <= p) lo = mid;
    else hi = mid;
  }
  return lo + (p - axis[lo]) / (axis[hi] - axis[lo]);
}

const column = (a, t) => fractional(a.x, t, a.m.arc || (a.m.rectilinear && a.m.axes[0] === 'x'));
const rowIndex = (a, t) => fractional(a.y, t, a.m.arc);

// Both in-plane axes of the arc experiment can be nonuniform. Pick the
// closest node at each device-pixel centre, with no interpolation across
// physical jumps. Bound the allocation by the visible part of the plane.
// Within the gas and within the liquid the saved field does not change along
// the curved boundary, so on the front view the boundary is drawn as the
// exact circle: gas pixels read the middle row and liquid pixels an end row.
function drawSection(c, a, x, y, W, H, w, h, radius) {
  const d = c.getTransform().a;
  const x0 = Math.floor(Math.max(0, x) * d);
  const y0 = Math.floor(Math.max(0, y) * d);
  const width = Math.ceil(Math.min(w, x + W) * d) - x0;
  const height = Math.ceil(Math.min(h, y + H) * d) - y0;
  if (width <= 0 || height <= 0) return;
  if (a.img.width !== width) a.img.width = width;
  if (a.img.height !== height) a.img.height = height;
  const ctx = a.img.getContext('2d');
  const image = ctx.createImageData(width, height);
  const src = new Uint32Array(a.pixels.buffer);
  const dst = new Uint32Array(image.data.buffer);
  const index = Int32Array.from({ length: width }, (_, i) =>
    Math.round(column(a, clamp(((x0 + i + 0.5) / d - x) / W, 0, 1))),
  );
  for (let j = 0; j < height; j++) {
    const t = clamp(1 - ((y0 + j + 0.5) / d - y) / H, 0, 1);
    const start = (a.h - 1 - Math.round(rowIndex(a, t))) * a.w;
    for (let i = 0; i < width; i++) dst[j * width + i] = src[start + index[i]];
    if (!(radius && a.m.axes === 'yz')) continue;
    const z = a.y[0] + t * (a.y.at(-1) - a.y[0]);
    const edge = -1 - Math.sqrt(Math.max(0, radius * radius - z * z));
    const middle = ((a.h - 1) >> 1) * a.w;
    for (let i = 0; i < width; i++) {
      const at = a.x[0] + (((x0 + i + 0.5) / d - x) / W) * (a.x.at(-1) - a.x[0]);
      if (at > -1) break;
      dst[j * width + i] = src[(at <= edge ? 0 : middle) + index[i]];
    }
  }
  ctx.putImageData(image, 0, 0);
  c.drawImage(a.img, x0 / d, y0 / d, width / d, height / d);
}

// Each sample occupies the region between physical midpoints. Integrate
// colours over device pixels so even a subpixel layer contributes without
// changing its width. Probes and streamlines use the original values.
function drawColumns(c, a, mapX, start, end, top, height) {
  const d = c.getTransform().a;
  const offset = Math.floor(start * d),
    width = Math.ceil(end * d) - offset;
  if (width <= 0) return;
  if (a.img.width !== width) a.img.width = width;
  const ctx = a.img.getContext('2d');
  const image = ctx.createImageData(width, a.h);
  const sum = new Float64Array(4 * a.h);
  let edge = 0;
  for (let i = 0; i < a.w; i++) {
    const next = i === a.w - 1 ? width : Math.min(width, mapX((a.x[i] + a.x[i + 1]) / 2) * d - offset);
    while (edge < next) {
      const j = Math.floor(edge),
        stop = Math.min(j + 1, next),
        weight = stop - edge;
      for (let k = 0; k < a.h; k++) {
        const src = 4 * (k * a.w + i),
          dst = 4 * (k * width + j);
        for (let s = 0; s < 4; s++) {
          const ch = 4 * k + s;
          sum[ch] += weight * a.pixels[src + s];
          if (stop === j + 1) {
            image.data[dst + s] = sum[ch];
            sum[ch] = 0;
          }
        }
      }
      edge = stop;
    }
  }
  ctx.putImageData(image, 0, 0);
  c.drawImage(a.img, offset / d, top, width / d, height);
}

// Bidirectional midpoint integration of the *displayed* plane velocity.
// These curves are not 3D pathlines, and never enter an error certificate.
function streamlines(c, arr, box, w, h) {
  const [U, V] = arr.velocity;
  const { x, y, W, H } = box;
  const speed = Math.max(
    1e-12,
    ...[U, V].map((a) => a.reduce((v, m) => (Number.isFinite(m) ? Math.max(v, Math.abs(m)) : v), 0)),
  );
  const cell = 11,
    nx = Math.ceil(w / cell),
    ny = Math.ceil(h / cell);
  const taken = new Uint32Array(nx * ny);
  let seed = 0;
  const dir = (X, Y) => {
    const i = column(arr, (X - x) / W),
      j = rowIndex(arr, (y + H - Y) / H);
    if (i < 0 || j < 0 || i >= arr.w - 1 || j >= arr.h - 1) return null;
    const u = sample(U, i, j, arr.w),
      v = sample(V, i, j, arr.w),
      l = Math.hypot(u, v);
    return l > speed * 1e-5 ? [u / l, -v / l] : null;
  };
  const at = (a, b) => Math.floor(a / cell) + nx * Math.floor(b / cell);
  c.lineWidth = 0.88;
  c.strokeStyle = 'rgba(245,255,252,.66)';
  c.beginPath();
  for (let i = Math.max(2, x + 1); i < Math.min(w, x + W); i += cell * 1.81) {
    for (let j = Math.max(3, y + cell * 0.64); j < Math.min(h - 2, y + H); j += cell * 1.44) {
      if (taken[at(i, j)]) continue;
      seed++;
      for (const t of [1, -1]) {
        let X = i,
          Y = j;
        c.moveTo(X, Y);
        for (let k = 0; k < 840; k++) {
          const v = dir(X, Y);
          if (!v) break;
          const s = dir(X + t * v[0] * 1.6, Y + t * v[1] * 1.6);
          if (!s) break;
          X += t * s[0] * 3.2;
          Y += t * s[1] * 3.2;
          if (X < 0 || Y < 0 || X >= w || Y >= h || !dir(X, Y)) break;
          const l = at(X, Y);
          if (taken[l] && taken[l] !== seed) break;
          taken[l] = seed;
          c.lineTo(X, Y);
          if (k % 42 === 18) {
            const [u, v] = s;
            c.moveTo(X - 5 * u - 2.5 * v, Y - 5 * v + 2.5 * u);
            c.lineTo(X, Y);
            c.lineTo(X - 5 * u + 2.5 * v, Y - 5 * v - 2.5 * u);
            c.moveTo(X, Y);
          }
          if (k > 8 && Math.hypot(X - i, Y - j) < 3) break;
        }
      }
    }
  }
  c.stroke();
}

export function drawPlane({ c, w, h }, a, v) {
  const { l: left, r: right, t: up, b: down } = v.pads;
  const dx = a.x.at(-1) - a.x[0],
    dy = a.y.at(-1) - a.y[0];
  const scale =
    (v.cover ? Math.max(w / dx, h / dy) : Math.min((w - left - right) / dx, (h - up - down) / dy)) * v.zoom;
  const W = dx * scale,
    H = dy * scale;
  const x = (w - W + left - right) / 2 + v.dx,
    y = (h - H + up - down) / 2 + v.dy;
  const mapX = (t) => x + (t - a.x[0]) * scale,
    mapY = (t) => y + H - (t - a.y[0]) * scale;
  c.save();
  c.beginPath();
  c.rect(left - 2, up - 2, w - left - right + 4, h - up - down + 4);
  c.clip();
  c.fillStyle = '#141417';
  c.fillRect(x, y, W, H);
  c.imageSmoothingEnabled = !v.dimensionless;
  c.imageSmoothingQuality = 'high';
  c.save();
  c.beginPath();
  c.rect(x, y, W, H);
  c.clip();
  const sy = H / (a.h - 1);
  if (a.m.arc) {
    drawSection(c, a, x, y, W, H, w, h, v.radius);
  } else if (a.pixels) {
    drawColumns(c, a, mapX, Math.max(left - 2, x), Math.min(w - right + 2, x + W), y - sy / 2, H + sy);
  } else {
    const sx = W / (a.w - 1);
    c.drawImage(a.img, x - sx / 2, y - sy / 2, W + sx, H + sy);
  }
  if (a.velocity && v.lines) streamlines(c, a, { x, y, W, H }, w, h);
  c.restore();
  c.restore();
  if (a.pixels && a.m.liquidBounds) {
    const [l, r] = a.m.liquidBounds;
    const p = mapX((l + r) / 2),
      top = Math.max(up, y);
    if ((r - l) * scale < 6 && p >= left && p <= w - right && top < h - down && y + H > up) {
      // Label outside the field so the marker never replaces data.
      c.save();
      c.fillStyle = '#ededf0';
      c.font = '600 14px -apple-system, "Hiragino Sans", system-ui, sans-serif';
      c.textAlign = 'center';
      const label = '液層幅 ' + fmt(r - l, 4);
      const pad = c.measureText(label).width / 2 + 4;
      c.fillText(label, clamp(p, pad, w - pad), top - 9);
      c.beginPath();
      c.moveTo(p - 4, top - 5);
      c.lineTo(p + 4, top - 5);
      c.lineTo(p, top);
      c.fill();
      c.restore();
    }
  }
  if (v.cover) return null;
  c.fillStyle = 'rgba(238,238,243,.82)';
  c.strokeStyle = 'rgba(235,235,240,.4)';
  c.font = '14px -apple-system, "Hiragino Sans", system-ui, sans-serif';
  function ticks(axis, size, A, B, screenLen) {
    c.textAlign = axis ? 'right' : 'center';
    const low = axis ? up : left,
      high = axis ? h - down : w - right;
    const baseline = axis ? clamp(x, left, w - right) : clamp(y + H, up, h - down);
    const max = Math.floor(Math.max(2, Math.min(high - low, size) / (axis ? 56 : 112)));
    const start = axis ? clamp((y + H - high) / size, 0, 1) : clamp((low - x) / size, 0, 1);
    const end = axis ? clamp((y + H - low) / size, 0, 1) : clamp((high - x) / size, 0, 1);
    // Labels name the exact coordinate of their mark.
    for (const value of steps(A + (B - A) * start, A + (B - A) * end, clamp(max, 1, 10))) {
      const t = (value - A) / (B - A);
      const px = axis ? baseline : x + t * size,
        py = axis ? y + (1 - t) * size : baseline;
      c.beginPath();
      c.moveTo(px, py);
      c.lineTo(px - (axis ? 4 : 0), py + (axis ? 0 : 4));
      c.stroke();
      c.fillText(fmt(value, 8), px - (axis ? 9 : 0), py + (axis ? 5 : 22));
    }
  }
  ticks(false, W, a.x[0], a.x.at(-1));
  ticks(true, H, a.y[0], a.y.at(-1));
  c.fillStyle = 'rgba(238,238,243,.72)';
  c.textAlign = 'right';
  c.fillText('横 ' + a.m.axes[0] + ' ・ 縦 ' + a.m.axes[1] + '（無次元）', w - right, up - 9);
  return (px, py) => {
    if (a.m.rectilinear && (px < x || px > x + W || py < y || py > y + H)) return null;
    const i = Math.round(column(a, (px - x) / W)),
      j = Math.round(rowIndex(a, 1 - (py - y) / H));
    if (
      i < 0 ||
      i >= a.w ||
      j < 0 ||
      j >= a.h ||
      px < left ||
      px > w - right ||
      py < up ||
      py > h - down
    )
      return null;
    const at =
      a.m.axes[0] +
      ' ' +
      fmt(a.x[i], 5) +
      (a.m.dim === 1 ? '' : '   ' + a.m.axes[1] + ' ' + fmt(a.y[j], 5));
    const idx = j * a.w + i;
    return {
      position: v.dimensionless ? at : at + ' m',
      value: a.values[idx],
      component: a.velocity?.map((arr) => arr[idx]),
    };
  };
}
