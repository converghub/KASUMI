// The recomputed water, fetched one stored time at a time. A window of
// times stays in memory, so fine grids play on small machines as well.
import { request } from './util.js';

const KEPT = 40;

export class Movie {
  constructor(id, head) {
    Object.assign(this, { id, size: head.size, time: head.time, speed: head.speed });
    this.frames = new Map();
    this.asked = new Map();
    this.onload = null;
  }
  get count() {
    return this.time.length;
  }
  has(k) {
    return this.frames.has(k);
  }
  frame(k) {
    const f = this.frames.get(k);
    // The most recently used one goes to the end.
    this.frames.delete(k);
    this.frames.set(k, f);
    return f;
  }
  load(k) {
    if (this.frames.has(k)) return Promise.resolve();
    if (!this.asked.has(k))
      this.asked.set(
        k,
        request(this.id + '/motion?frame=' + k, undefined, true)
          .then((bytes) => {
            const [, nz, ny, nx] = this.size,
              n = nx * ny * nz,
              liquid = new Uint8Array(bytes, 0, n);
            this.frames.set(k, { liquid, drift: new Int8Array(bytes, n), top: this.highest(liquid) });
            if (this.frames.size > KEPT) this.frames.delete(this.frames.keys().next().value);
            this.onload?.(k);
          })
          .finally(() => this.asked.delete(k)),
      );
    return this.asked.get(k);
  }
  // Height of the highest layer that holds water, as a share of the tank.
  highest(liquid) {
    const [, nz, ny, nx] = this.size;
    for (let y = ny - 1; y >= 0; y--)
      for (let z = 0; z < nz; z++) {
        const row = nx * (y + ny * z);
        for (let x = 0; x < nx; x++) if (liquid[row + x] > 1) return (y + 1) / ny;
      }
    return 0;
  }
  // Mean depth of the wet part of the floor, as a share of the tank length.
  depth(k) {
    const { liquid } = this.frames.get(k),
      [, nz, ny, nx] = this.size;
    let sum = 0,
      wet = 0;
    for (let z = 0; z < nz; z++)
      for (let x = 0; x < nx; x++) {
        let h = 0;
        for (let y = 0; y < ny; y++) h += liquid[x + nx * (y + ny * z)];
        sum += h;
        if (h > 5) wet++;
      }
    return wet ? sum / 255 / wet / nx : 1;
  }
  // The stored times on both sides of t.
  around(t) {
    const { time } = this;
    let k = 0;
    while (k < time.length - 2 && time[k + 1] <= t) k++;
    return [k, Math.min(k + 1, time.length - 1)];
  }
  ready(t) {
    return this.around(t).every((k) => this.has(k));
  }
  // Ask for what is shown at t and for what follows.
  want(t, ahead = 0) {
    const [a, b] = this.around(t),
      all = [];
    for (let k = a; k <= b + ahead; k++) all.push(this.load(k % this.count));
    return Promise.all(all.slice(0, b - a + 1));
  }
}
