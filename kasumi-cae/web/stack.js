// A shock that crosses layers of liquid, gas and solid. On each side of the
// front nothing changes along the wave, and across the layers the solution
// depends on one place alone. The curved surface is the only thing that depends
// on the height. So one profile per layer and side holds everything.
import { clamp } from './util.js';

export class Stack {
  // time, front: places of the front. layers: ends of the four layers.
  // bowl: centre and radius of the curved surface. thick: lower and upper face.
  constructor(m) {
    Object.assign(this, m, { blocks: new Map() });
    const reach = Math.min(m.reach, 0.5 * (this.hi - this.lo));
    // The saved window moves with the front. This one stands still and holds
    // the saved window of every time.
    this.near = Math.max(...m.front) + reach;
    this.far = Math.min(...m.front) - reach;
  }
  get lo() {
    return this.layers[0][0];
  }
  get hi() {
    return this.layers.at(-1)[1];
  }
  get size() {
    return [this.inside * this.layers.length, 2];
  }
  has(field) {
    return this.blocks.has(field);
  }
  keep(field, block) {
    this.blocks.set(field, block);
  }
  around(t) {
    const { time } = this,
      s = clamp(((t - time[0]) / (time.at(-1) - time[0])) * (time.length - 1), 0, time.length - 1),
      a = Math.min(time.length - 2, Math.floor(s));
    return [a, s - a];
  }
  frontAt(t) {
    const [a, k] = this.around(t);
    return this.front[a] + k * (this.front[a + 1] - this.front[a]);
  }
  get pace() {
    return (this.front.at(-1) - this.front[0]) / (this.time.at(-1) - this.time[0]);
  }
  // Four channels per sample: the fields in the order given, each on its scale.
  fill(out, t, fields) {
    const [a, k] = this.around(t),
      { inside: n } = this,
      count = this.layers.length,
      one = 2 * count * n;
    fields.forEach(({ field, base, unit }, channel) => {
      const from = this.blocks.get(field);
      for (let r = 0; r < count; r++)
        for (let side = 0; side < 2; side++)
          for (let i = 0; i < n; i++) {
            const o = (r * 2 + side) * n + i,
              v = from[a * one + o] + k * (from[(a + 1) * one + o] - from[a * one + o]);
            out[4 * (side * count * n + r * n + i) + channel] = (v - base) / unit;
          }
    });
    return out;
  }
  layerAt(y, z) {
    if (y > this.layers[2][1]) return 3;
    if (y > 0) return 2;
    const [at, radius] = this.bowl;
    return y < at && Math.hypot(y - at, z) > radius ? 0 : 1;
  }
  // side: 0 ahead of the front, 1 behind it.
  value(field, t, y, z, side) {
    const [a, k] = this.around(t),
      { inside: n } = this,
      one = 2 * this.layers.length * n,
      r = this.layerAt(y, z),
      [lo, hi] = this.layers[r],
      s = clamp((y - lo) / (hi - lo), 0, 1) * (n - 1),
      i = Math.min(n - 2, Math.floor(s)),
      block = this.blocks.get(field),
      of = (row) => {
        const o = row * one + (r * 2 + side) * n + i;
        return block[o] + (s - i) * (block[o + 1] - block[o]);
      };
    return of(a) + k * (of(a + 1) - of(a));
  }
  // How much denser each kind of material becomes in the front.
  jumps() {
    return (this.jump ||= [1, 2].map((r) => {
      const y = (this.layers[r][0] + this.layers[r][1]) / 2;
      return Math.log(this.value('density', 0, y, 0, 1) / this.value('density', 0, y, 0, 0));
    }));
  }
  // The density of the gas at rest, which sets how thick its mist looks.
  thin() {
    const y = (this.layers[1][0] + this.layers[1][1]) / 2;
    return (this.rest ||= this.value('density', 0, y, 0, 0));
  }
}
