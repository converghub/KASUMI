// A plane whose values change with time, and lines that its gas carries.
import { clamp } from './util.js';

export class Reel {
  // Points in x and y, and the times that are kept.
  constructor(time, x, y) {
    Object.assign(this, { time, x, y, w: x.length, h: y.length, fields: new Map() });
    this.dx = (x.at(-1) - x[0]) / (x.length - 1);
    this.dy = (y.at(-1) - y[0]) / (y.length - 1);
  }
  has(name) {
    return this.fields.has(name);
  }
  // The values of all times, one after another.
  keep(name, values) {
    this.fields.set(name, values);
  }
  around(t) {
    const { time } = this;
    let a = 0,
      b = time.length - 1;
    while (b - a > 1) {
      const m = (a + b) >> 1;
      if (time[m] <= t) a = m;
      else b = m;
    }
    return [a, b, clamp((t - time[a]) / (time[b] - time[a] || 1), 0, 1)];
  }
  mix(name, t, out) {
    const n = this.w * this.h,
      [a, b, k] = this.around(t),
      v = this.fields.get(name),
      p = a * n,
      q = b * n;
    for (let i = 0; i < n; i++) out[i] = v[p + i] + k * (v[q + i] - v[p + i]);
    return out;
  }
  // Every value of a field, thinned out, to find its range.
  sample(name) {
    const v = this.fields.get(name),
      step = Math.max(1, Math.floor(v.length / 2e5));
    return step === 1 ? v : Float32Array.from({ length: Math.floor(v.length / step) }, (_, i) => v[i * step]);
  }
  // Velocity at a point between two kept times. Left of the first point the
  // stream comes in unchanged.
  wind(x, y, a, k, out) {
    const { w, h, dx, dy } = this,
      [ux, uy] = [this.fields.get('ux'), this.fields.get('uy')],
      n = w * h,
      s = (x - this.x[0]) / dx,
      r = clamp((y - this.y[0]) / dy, 0, h - 1.001);
    if (s < 0) {
      out[0] = this.inlet;
      out[1] = 0;
      return;
    }
    const u = Math.min(s, w - 1.001),
      i = Math.floor(u),
      j = Math.floor(r),
      f = u - i,
      g = r - j,
      at = a * n + j * w + i,
      w00 = (1 - f) * (1 - g),
      w10 = f * (1 - g),
      w01 = (1 - f) * g,
      w11 = f * g;
    const read = (v, o) => w00 * v[o] + w10 * v[o + 1] + w01 * v[o + w] + w11 * v[o + w + 1];
    const b = a + 1 < this.time.length ? at + n : at;
    out[0] = (1 - k) * read(ux, at) + k * read(ux, b);
    out[1] = (1 - k) * read(uy, at) + k * read(uy, b);
  }
  // A net of lines that starts even and then moves with the gas. Each row
  // holds the points of one line at one kept time. `core` is the path of the
  // middle of the eddy.
  net(across = 34, points = 260) {
    if (this.lines) return this.lines;
    const { x, y, time, w, h } = this,
      T = time.length,
      size = x.at(-1) - x[0],
      tall = y.at(-1) - y[0],
      gap = size / across;
    this.inlet = this.fields.get('ux')[(h >> 1) * w];
    const before = Math.ceil((this.inlet * (time.at(-1) - time[0])) / gap),
      list = [];
    for (let i = -before; i <= across; i++) list.push((s) => [x[0] + i * gap, y[0] + s * tall]);
    const rows = Math.round(tall / gap),
      from = x[0] - before * gap;
    for (let j = 1; j < rows; j++) list.push((s) => [from + s * (x.at(-1) - from), y[0] + (j / rows) * tall]);
    const N = list.length,
      place = new Float32Array(2 * points * N * T),
      // The eddy starts where the gas turns fastest.
      core = new Float32Array(2 * T),
      now = new Float64Array(2 * points * N + 2),
      v = [0, 0],
      m = [0, 0];
    list.forEach((line, i) => {
      for (let k = 0; k < points; k++) now.set(line(k / (points - 1)), 2 * (i * points + k));
    });
    now.set(this.eddy(), now.length - 2);
    for (let t = 0; t < T; t++) {
      place.set(now.subarray(0, now.length - 2), 2 * points * N * t);
      core.set(now.subarray(now.length - 2), 2 * t);
      if (t === T - 1) break;
      const dt = time[t + 1] - time[t];
      for (let i = 0; i < now.length; i += 2) {
        this.wind(now[i], now[i + 1], t, 0, v);
        this.wind(now[i] + (v[0] * dt) / 2, now[i + 1] + (v[1] * dt) / 2, t, 0.5, m);
        now[i] += m[0] * dt;
        now[i + 1] += m[1] * dt;
      }
    }
    return (this.lines = { count: N, points, times: T, place, core });
  }
  eddy() {
    const { w, h, dx, dy, x, y } = this,
      [ux, uy] = [this.fields.get('ux'), this.fields.get('uy')];
    let best = 0,
      at = [x[w >> 2], y[h >> 1]];
    for (let j = 1; j < h - 1; j++)
      for (let i = 1; i < w - 1; i++) {
        const s = j * w + i,
          turn = Math.abs((uy[s + 1] - uy[s - 1]) / dx - (ux[s + w] - ux[s - w]) / dy);
        if (turn > best) {
          best = turn;
          at = [x[i], y[j]];
        }
      }
    return at;
  }
  core(t) {
    if (!this.lines) return null;
    const [a, b, k] = this.around(t),
      { core } = this.lines;
    return [0, 1].map((i) => core[2 * a + i] + k * (core[2 * b + i] - core[2 * a + i]));
  }
}
