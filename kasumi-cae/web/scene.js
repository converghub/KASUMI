import { clamp, fmt, el, decode } from './util.js';

// Geometry and labels use the saved units, including nondimensional impact.
// The view mesh and colours cannot be used to recompute a force.
const speed = [
  '#132e5a',
  '#155b93',
  '#0086ac',
  '#00b7bc',
  '#48d2a3',
  '#c6e77c',
  '#ffcb61',
  '#fc8846',
  '#df463b',
];
const signed = ['#2454a6', '#258bc0', '#89cfde', '#e4ede7', '#f9c183', '#e2734d', '#ad3351'];
const heat = ['#182c60', '#504894', '#9b448e', '#db5273', '#f78950', '#ffd16e', '#fff2be'];
const water = ['#152f42', '#194f6b', '#267da0', '#32a3bf', '#56d0d5', '#b4f1dc'];

export function colors(field, values, limits) {
  let lo = Infinity,
    hi = -Infinity;
  for (const s of values)
    if (Number.isFinite(s)) {
      if (s < lo) lo = s;
      if (s > hi) hi = s;
    }
  const diverge =
    (/^error_/.test(field) && (lo < 0 || hi > 0)) ||
    (lo < 0 &&
      hi > 0 &&
      [
        'dilatation',
        'vorticity',
        'curl_x',
        'pressure',
        'normal',
        'nonhydrostatic',
        'ux',
        'uy',
        'uz',
      ].includes(field));
  if (diverge) {
    hi = Math.max(-lo, hi);
    lo = -hi;
  }
  if (field === 'liquid') {
    lo = Math.min(0, lo);
    hi = Math.max(1, hi);
  }
  // A transverse cut can contain just one material. Keep its colour
  // identical to the corresponding region of the longitudinal cut.
  if (field === 'material') {
    lo = 1;
    hi = 3;
  }
  if (limits) {
    [lo, hi] = limits;
  }
  const empty = !Number.isFinite(lo);
  const palette = diverge
    ? signed
    : field === 'liquid'
      ? water
      : /temperat|dissipat|heat|entropy/.test(field)
        ? heat
        : speed;
  const rgb = palette.map((c) => [1, 3, 5].map((i) => parseInt(c.slice(i, i + 2), 16)));
  const lut = new Uint8ClampedArray(256 * 4);
  for (let i = 0; i <= 255; i++) {
    const a = (i * (rgb.length - 1)) / 255,
      j = Math.min(Math.floor(a), rgb.length - 2);
    for (let b = 0; b < 3; b++) lut[i * 4 + b] = rgb[j][b] + (a - j) * (rgb[j + 1][b] - rgb[j][b]);
    lut[i * 4 + 3] = 255;
  }
  const map = (value) =>
    hi === lo ? 128 : clamp(Math.round(((value - lo) / (hi - lo)) * 255), 0, 255);
  return { lo, hi, empty, lut, map, gradient: 'linear-gradient(90deg,' + palette.join(',') + ')' };
}

export function plane(bytes, limits) {
  const [m, raw] = decode(bytes);
  const [w, h] = m.size;
  const x = raw.subarray(0, w),
    y = raw.subarray(w, w + h);
  const values = raw.subarray(w + h, w + h + w * h);
  const img = el('canvas');
  img.width = w;
  img.height = h;
  const c = img.getContext('2d');
  const image = c.createImageData(w, h);
  const palette = colors(m.channels[0], values, limits);
  const { lut, map } = palette;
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
  const velocity =
    m.channels.length === 3
      ? [raw.subarray(w + h + w * h, w + h + 2 * w * h), raw.subarray(w + h + 2 * w * h)]
      : null;
  return { m, palette, img, pixels, velocity, w, h, x, y, values };
}

export function skin(bytes) {
  const [meta, raw] = decode(bytes);
  let start = 0;
  const out = {};
  for (const [k, n] of Object.entries(meta)) {
    out[k] = raw.subarray(start, start + n);
    start += n;
  }
  if (!out.xyz) return out;
  out.palette = colors('pressure', out.pressure);
  const lo = [Infinity, Infinity, Infinity],
    hi = lo.map((v) => -v);
  out.xyz.forEach((s, i) => {
    lo[i % 3] = Math.min(lo[i % 3], s);
    hi[i % 3] = Math.max(hi[i % 3], s);
  });
  const center = lo.map((v, i) => (v + hi[i]) / 2);
  out.extent = Math.hypot(...lo.map((v, i) => hi[i] - v));
  out.local = out.xyz.map((s, i) => (s - center[i % 3]) / out.extent);
  return out;
}

export function backdrop(c, w, h) {
  c.fillStyle = '#0c2030';
  c.fillRect(0, 0, w, h);
  c.beginPath();
  for (let x = (w / 2) % 28; x < w; x += 28) {
    c.moveTo(x, 0);
    c.lineTo(x, h);
  }
  for (let y = (h / 2) % 28; y < h; y += 28) {
    c.moveTo(0, y);
    c.lineTo(w, y);
  }
  c.lineWidth = 0.65;
  c.strokeStyle = '#89b7cb15';
  c.stroke();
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
function drawSection(c, a, x, y, W, H, w, h) {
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
    const next =
      i === a.w - 1 ? width : Math.min(width, mapX((a.x[i] + a.x[i + 1]) / 2) * d - offset);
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
    ...[U, V].map((a) =>
      a.reduce((v, m) => (Number.isFinite(m) ? Math.max(v, Math.abs(m)) : v), 0),
    ),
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

export function drawPlane({ c, w, h }, a, v, surface, isWedge) {
  const left = 50,
    right = 25,
    up = 17,
    down = 30;
  const dx = a.x.at(-1) - a.x[0],
    dy = a.y.at(-1) - a.y[0];
  const scale =
    (a.m.dim === 1
      ? (w - left - right) / dx
      : Math.min((w - left - right) / dx, (h - up - down) / dy)) * v.zoom;
  const W = dx * scale,
    H = a.m.dim === 1 ? Math.min(100, h / 2) : dy * scale;
  const x = (w - W + left - right) / 2 + v.dx,
    y = (h - H + up - down) / 2 + v.dy;
  const mapX = (t) => x + (t - a.x[0]) * scale,
    mapY = (t) => y + H - (t - a.y[0]) * scale;
  c.save();
  c.beginPath();
  c.rect(left - 2, up - 2, w - left - right + 4, h - up - down + 4);
  c.clip();
  c.fillStyle = '#071621';
  c.fillRect(x, y, W, H);
  c.imageSmoothingEnabled = !v.dimensionless;
  c.imageSmoothingQuality = 'high';
  c.save();
  c.beginPath();
  c.rect(x, y, W, H);
  c.clip();
  const sy = H / (a.h - 1);
  if (a.m.arc) {
    drawSection(c, a, x, y, W, H, w, h);
  } else if (a.pixels) {
    drawColumns(
      c,
      a,
      mapX,
      Math.max(left - 2, x),
      Math.min(w - right + 2, x + W),
      y - sy / 2,
      H + sy,
    );
  } else {
    const sx = W / (a.w - 1);
    c.drawImage(a.img, x - sx / 2, y - sy / 2, W + sx, H + sy);
  }
  if (a.velocity && v.lines) streamlines(c, a, { x, y, W, H }, w, h);
  if (surface?.edges) {
    for (const [key, color, lw] of [
      ['edges', '#02161c60', 0.65],
      ['border', '#ffffffd9', 1.3],
    ]) {
      if (key === 'edges' && !v.mesh) continue;
      const points = surface[key];
      c.beginPath();
      for (let k = 0; k < points.length; k += 4) {
        c.moveTo(mapX(points[k]), mapY(points[k + 1]));
        c.lineTo(mapX(points[k + 2]), mapY(points[k + 3]));
      }
      c.lineWidth = lw;
      c.strokeStyle = color;
      c.stroke();
    }
  }
  c.restore();
  c.strokeStyle = '#9bc2ce89';
  c.lineWidth = 0.9;
  c.strokeRect(x, y, W, H);
  c.restore();
  if (a.pixels && a.m.liquidBounds) {
    const [l, r] = a.m.liquidBounds;
    const p = mapX((l + r) / 2),
      top = Math.max(up, y);
    if ((r - l) * scale < 6 && p >= left && p <= w - right && top < h - down && y + H > up) {
      // Label outside the field so the marker never replaces data.
      c.save();
      c.fillStyle = '#9df1d6';
      c.font = 'bold 10.5px system-ui, sans-serif';
      c.textAlign = 'center';
      const label = '液層幅 ' + fmt(r - l, 4);
      const pad = c.measureText(label).width / 2 + 4;
      c.fillText(label, clamp(p, pad, w - pad), top - 6);
      c.beginPath();
      c.moveTo(p - 3, top - 4);
      c.lineTo(p + 3, top - 4);
      c.lineTo(p, top);
      c.fill();
      c.restore();
    }
  }
  c.fillStyle = '#b7cbd3';
  c.strokeStyle = '#8baeba99';
  c.font = '10.5px Menlo, monospace';
  function ticks(axis, size, A, B, screenLen) {
    c.textAlign = axis ? 'right' : 'center';
    const low = axis ? up : left,
      high = axis ? h - down : w - right;
    const baseline = axis ? clamp(x, left, w - right) : clamp(y + H, up, h - down);
    const max = Math.floor(Math.max(2, Math.min(high - low, size) / (axis ? 52 : 93)));
    const n = clamp(max, 1, 10);
    const start = axis ? clamp((y + H - high) / size, 0, 1) : clamp((low - x) / size, 0, 1);
    const end = axis ? clamp((y + H - low) / size, 0, 1) : clamp((high - x) / size, 0, 1);
    for (let i = 0; i <= n; i++) {
      const t = start + ((end - start) * i) / n;
      const px = axis ? baseline : x + t * size,
        py = axis ? y + (1 - t) * size : baseline;
      if (i === n && size < (axis ? 28 : 60)) continue;
      c.beginPath();
      c.moveTo(px, py);
      c.lineTo(px - (axis ? 4 : 0), py + (axis ? 0 : 4));
      c.stroke();
      c.fillText(fmt(A + (B - A) * t, 4), px - (axis ? 8 : 0), py + (axis ? 3 : 17));
    }
  }
  ticks(false, W, a.x[0], a.x.at(-1));
  if (a.m.dim > 1) ticks(true, H, a.y[0], a.y.at(-1));
  c.fillStyle = '#acc3ce';
  c.textAlign = 'right';
  c.fillText(
    (isWedge ? '壁面座標  ' : '') +
      (a.m.dim === 1 ? 'x' : a.m.axes.split('').join(' · ')) +
      (v.dimensionless ? '  無次元' : '  [m]'),
    w - 14,
    h - 7,
  );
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

// Orthographic z-buffer with barycentric pressure interpolation on the
// four planar facets of each curved face. Retain depth for picking.
export function drawOrbit({ c, w, h }, s, v) {
  const { tri, local, pressure, palette } = s;
  const { lut, map } = palette;
  const d = Math.min(window.devicePixelRatio || 1, 2);
  const width = Math.round(w * d),
    height = Math.round(h * d);
  const img = c.createImageData(width, height);
  const depth = new Float32Array(width * height).fill(-Infinity);
  const values = new Float32Array(depth.length);
  const size = Math.min(w, h) * 1.07 * d * v.zoom;
  const cp = Math.cos(v.yaw),
    sp = Math.sin(v.yaw),
    ct = Math.cos(v.pitch),
    st = Math.sin(v.pitch);
  const project = (x, y, z) => [
    cp * x + sp * z,
    -ct * y + st * (cp * z - sp * x),
    st * y + ct * (cp * z - sp * x),
  ];
  const u = new Float32Array(pressure.length),
    t = u.slice(),
    z = u.slice();
  for (let i = 0; i < u.length; i++) {
    const [X, Y, Z] = project(local[3 * i], local[3 * i + 1], local[3 * i + 2]);
    u[i] = width / 2 + X * size;
    t[i] = height / 2 + Y * size;
    z[i] = Z;
  }
  for (let k = 0; k < tri.length; k += 3) {
    const a = tri[k],
      b = tri[k + 1],
      f = tri[k + 2];
    const x0 = u[a],
      y0 = t[a],
      x1 = u[b],
      y1 = t[b],
      x2 = u[f],
      y2 = t[f];
    const D = (y1 - y2) * (x0 - x2) + (x2 - x1) * (y0 - y2);
    if (Math.abs(D) < 1e-7) continue;
    const low = Math.max(0, Math.ceil(Math.min(x0, x1, x2))),
      high = Math.min(width - 1, Math.floor(Math.max(x0, x1, x2)));
    const first = Math.max(0, Math.ceil(Math.min(y0, y1, y2))),
      last = Math.min(height - 1, Math.floor(Math.max(y0, y1, y2)));
    for (let j = first; j <= last; j++)
      for (let i = low; i <= high; i++) {
        const l = ((y1 - y2) * (i - x2) + (x2 - x1) * (j - y2)) / D;
        const m = ((y2 - y0) * (i - x2) + (x0 - x2) * (j - y2)) / D,
          n = 1 - l - m;
        if (Math.min(l, m, n) < -1e-7) continue;
        const idx = j * width + i,
          dist = l * z[a] + m * z[b] + n * z[f];
        if (dist <= depth[idx]) continue;
        depth[idx] = dist;
        const p = l * pressure[a] + m * pressure[b] + n * pressure[f];
        values[idx] = p;
        const rgb = 4 * map(p);
        const line = v.mesh && Math.min(l, m, n) < 0.035;
        for (let ch = 0; ch < 3; ch++) img.data[idx * 4 + ch] = lut[rgb + ch] * (line ? 0.48 : 1);
        img.data[idx * 4 + 3] = 255;
      }
  }
  const tmp = el('canvas');
  tmp.width = width;
  tmp.height = height;
  tmp.getContext('2d').putImageData(img, 0, 0);
  c.drawImage(tmp, 0, 0, w, h);
  c.font = 'bold 12px Menlo, monospace';
  for (let i = 0; i < 3; i++) {
    const [x, y] = project(+(i === 0), +(i === 1), +(i === 2));
    c.strokeStyle = c.fillStyle = ['#ff9362', '#64dec2', '#7fb9ff'][i];
    c.lineWidth = 1.8;
    c.beginPath();
    c.moveTo(54, h - 52);
    c.lineTo(54 + 30 * x, h - 52 + 30 * y);
    c.stroke();
    c.fillText('xyz'[i], 50 + 41 * x, h - 48 + 41 * y);
  }
  return (px, py) => {
    const idx = Math.floor(py * d) * width + Math.floor(px * d);
    return Number.isFinite(depth[idx])
      ? { position: '表面 · 三角形内補間', value: values[idx] }
      : null;
  };
}
