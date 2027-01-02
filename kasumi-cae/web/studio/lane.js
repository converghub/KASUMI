// Waves that run along one direction. The values are kept in blocks, one per
// region between two fronts, so that a front stays sharp while it moves.
import { clamp } from './util.js';

const LINES = 44; // lines that the material carries with it
const STEPS = 480; // times at which their places are kept

const words = {
  入射波: '衝撃波',
  気体反射波: ['気体へ戻る衝撃波', '気体へ戻る膨張波'],
  液体透過波: '液体を進む衝撃波',
  液体反射波: ['液体へ戻る衝撃波', '液体へ戻る膨張波'],
  固体波: '固体を進む波',
};

export class Lane {
  // rows: [{ time, stage, cuts, names }], inside: samples in one region,
  // lines: samples across. A block is [region][line][sample].
  constructor({ rows, inside, lines, solid = false }) {
    Object.assign(this, { rows, inside, lines, solid, blocks: new Map() });
    this.time = rows.map((r) => r.time);
    this.regions = Math.max(...rows.map((r) => r.cuts.length - 1));
    this.size = [inside * this.regions, lines];
    for (const r of rows) {
      const [gas, liquid] = ['気液面', '液固面'].map((k) => r.names?.indexOf(k) ?? -1);
      r.kinds = r.cuts.slice(1).map((_, i) => (!solid ? 1 : i < gas ? 1 : i < liquid ? 2 : 3));
    }
  }
  // A shock tube: one gas, one region, one value per cell.
  static tube(time, cells, length) {
    return new Lane({
      rows: time.map((t) => ({ time: t, stage: 0, cuts: [0, length], names: ['左端', '右端'] })),
      inside: cells,
      lines: 1,
    });
  }
  has(field) {
    return this.blocks.has(field);
  }
  keep(field, blocks) {
    this.blocks.set(field, blocks);
  }
  get lo() {
    return this.rows[0].cuts[0];
  }
  get hi() {
    return this.rows[0].cuts.at(-1);
  }
  // The two rows around a time. Two rows on both sides of an event have
  // different regions and are never mixed.
  around(t) {
    const { rows, time } = this;
    let a = 0,
      b = rows.length - 1;
    while (b - a > 1) {
      const m = (a + b) >> 1;
      if (time[m] <= t) a = m;
      else b = m;
    }
    const share = clamp((t - time[a]) / (time[b] - time[a] || 1), 0, 1);
    if (rows[a].stage === rows[b].stage) return [a, b, share];
    return share < 0.5 ? [a, a, 0] : [b, b, 0];
  }
  at(t) {
    const [a, b, k] = this.around(t),
      [p, q] = [this.rows[a], this.rows[b]];
    return { names: p.names, kinds: p.kinds, cuts: p.cuts.map((v, i) => v + k * (q.cuts[i] - v)) };
  }
  // The picture of two fields at one time, each on its own scale.
  fill(out, t, fields) {
    const [a, b, k] = this.around(t),
      { inside: n, lines } = this,
      wide = this.size[0],
      count = this.rows[a].cuts.length - 1;
    fields.forEach(({ field, base, unit }, channel) => {
      const [p, q] = [a, b].map((i) => this.blocks.get(field)[i]);
      for (let r = 0; r < count; r++)
        for (let j = 0; j < lines; j++) {
          let s = n * (j + lines * r),
            o = 2 * (j * wide + r * n) + channel;
          for (let i = 0; i < n; i++, s++, o += 2) out[o] = (p[s] + k * (q[s] - p[s]) - base) / unit;
        }
    });
    return out;
  }
  value(field, t, x, across = 0.5) {
    const [a, b, k] = this.around(t),
      [p, q] = [this.rows[a], this.rows[b]],
      { inside: n, lines } = this,
      j = Math.round(clamp(across, 0, 1) * (lines - 1));
    let r = 0,
      lo = p.cuts[0],
      hi = 0;
    for (let i = 1; i < p.cuts.length; i++) {
      hi = p.cuts[i] + k * (q.cuts[i] - p.cuts[i]);
      r = i - 1;
      if (x <= hi || i === p.cuts.length - 1) break;
      lo = hi;
    }
    const s = clamp((n * (x - lo)) / (hi - lo || 1) - 0.5, 0, n - 1),
      i = Math.min(n - 2, Math.floor(s)),
      f = s - i,
      o = n * (j + lines * r) + i,
      of = (block) => block[o] + f * (block[o + 1] - block[o]);
    const blocks = this.blocks.get(field);
    return of(blocks[a]) + k * (of(blocks[b]) - of(blocks[a]));
  }
  // Lines that the material carries with it. Ahead of the first wave they
  // stand at equal distances, so their spacing shows how much each part is
  // squeezed. Needs the speed `ux` and the density.
  carry() {
    if (this.carried) return this.carried;
    const { lo, hi, rows, time } = this,
      span = hi - lo,
      gap = span / LINES,
      start = time[0],
      end = time.at(-1),
      points = [];
    let from = lo;
    if (rows[0].names[1] === '入射波') {
      // The gas behind the first shock is squeezed already, and more of it
      // comes in from the left.
      from = rows[0].cuts[1];
      const ratio = this.value('density', start, from + 1e-4 * span) / this.value('density', start, from - 1e-4 * span),
        reach = lo - this.value('ux', start, lo) * (end - start);
      for (let x = from - 0.5 * gap * ratio; x > reach; x -= gap * ratio) points.push(x);
      points.reverse();
    }
    for (let x = from + 0.5 * gap; x < hi; x += gap) points.push(x);
    const middle = this.solid ? -1 : points.push((lo + hi) / 2) - 1;
    const n = points.length,
      all = new Float32Array((STEPS + 1) * n),
      dt = (end - start) / STEPS;
    all.set(points);
    for (let k = 1; k <= STEPS; k++) {
      const t = start + (k - 1) * dt;
      for (let i = 0; i < n; i++) {
        const x = points[i],
          mid = x + (dt / 2) * this.value('ux', t, Math.max(lo, x));
        points[i] = x + dt * this.value('ux', t + dt / 2, Math.max(lo, mid));
      }
      all.set(points, k * n);
    }
    return (this.carried = { all, n, start, dt, middle });
  }
  ties(t) {
    const { all, n, start, dt, middle } = this.carry(),
      s = clamp((t - start) / dt, 0, STEPS),
      k = Math.min(STEPS - 1, Math.floor(s)),
      out = [];
    let contact = null;
    for (let i = 0; i < n; i++) {
      const a = all[k * n + i],
        x = a + (s - k) * (all[(k + 1) * n + i] - a);
      if (i === middle) contact = x;
      else if (x > this.lo && x < this.hi) out.push(x);
    }
    return { lines: out, contact };
  }
  // The fronts that have a name at this time, from left to right.
  fronts(t) {
    if (!this.solid) return this.tubeFronts(t);
    const { names, cuts } = this.at(t),
      span = this.hi - this.lo,
      out = [];
    names.forEach((name, i) => {
      if (!words[name]) return;
      const fan = names[i + 1]?.endsWith('膨張扇の後端');
      const text = Array.isArray(words[name]) ? words[name][fan ? 1 : 0] : words[name];
      const x = fan ? (cuts[i] + cuts[i + 1]) / 2 : cuts[i];
      // A front that has just started has nothing behind it yet.
      const born = Math.min(...names.map((k, j) => (['気液面', '液固面'].includes(k) ? Math.abs(cuts[j] - x) : span)));
      out.push({ x, text, fan, born: born / span });
    });
    return out;
  }
  tubeFronts(t) {
    const n = this.inside,
      { lo, hi } = this,
      u = Float32Array.from({ length: n }, (_, i) => this.value('ux', t, lo + ((i + 0.5) / n) * (hi - lo))),
      top = u.reduce((a, b) => Math.max(a, b), 0);
    if (!(top > 1e-3 * this.quick())) return [];
    const x = (i) => lo + ((i + 0.5) / n) * (hi - lo);
    let left = 0,
      right = n - 1;
    while (left < n - 1 && u[left] < 0.5 * top) left++;
    while (right > 0 && u[right] < 0.5 * top) right--;
    const { contact } = this.ties(t);
    return [
      { x: x(left), text: '膨張波', fan: true, born: 1 },
      { x: contact, text: '2つの気体の境目', still: true, born: 1 },
      { x: x(right), text: this.speed ? '衝撃波 秒速 ' + Math.round(this.speed) + ' m' : '衝撃波', born: 1 },
    ];
  }
  // True if the values differ across the slab, not only along the wave.
  varies(field) {
    const n = this.inside;
    let lo = Infinity,
      hi = -Infinity,
      gap = 0;
    for (const block of this.blocks.get(field))
      for (let s = 0; s < block.length; s += n * this.lines)
        for (let i = 0; i < n; i += 7) {
          let a = Infinity,
            b = -Infinity;
          for (let j = 0; j < this.lines; j++) {
            const v = block[s + j * n + i];
            if (v < a) a = v;
            if (v > b) b = v;
          }
          lo = Math.min(lo, a);
          hi = Math.max(hi, b);
          gap = Math.max(gap, b - a);
        }
    return gap > 0.02 * (hi - lo);
  }
  // The densest gas, so that the mist has its full thickness there.
  dense() {
    let top = 0;
    this.blocks.get('density').forEach((block, k) => {
      const one = this.lines * this.inside;
      this.rows[k].kinds.forEach((kind, r) => {
        if (kind === 1) for (let i = r * one; i < (r + 1) * one; i++) top = Math.max(top, block[i]);
      });
    });
    return top;
  }
  quick() {
    return (this.fastest ||= Math.max(...this.blocks.get('ux').map((b) => b.reduce((a, v) => Math.max(a, Math.abs(v)), 0))));
  }
}
