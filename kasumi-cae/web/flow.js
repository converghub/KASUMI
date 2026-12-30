// Sampling, streamlines and tracer particles for display.
// Curves follow the saved velocity samples. They never enter a certificate.

// A regular grid of samples. NaN marks points outside the fluid.
export class Grid {
  constructor(axes, channels) {
    this.axes = axes;
    this.n = axes.map((a) => a.length);
    this.lo = axes.map((a) => a[0]);
    this.hi = axes.map((a) => a[a.length - 1]);
    this.step = axes.map((a, i) => (this.hi[i] - this.lo[i]) / Math.max(1, a.length - 1));
    this.channels = channels;
    this.out = new Float64Array(channels.length);
  }
  // Multilinear value at a point, or null outside the fluid.
  at(x, y, z = 0) {
    // A finer grid around a body answers first.
    const { n, lo, step, channels, out, inner } = this;
    if (inner && inner.holds(x, y, z)) return inner.at(x, y, z);
    const deep = n.length > 2;
    const a = (x - lo[0]) / step[0],
      b = (y - lo[1]) / step[1],
      c = deep ? (z - lo[2]) / step[2] : 0;
    if (!(a >= 0 && b >= 0 && c >= 0 && a <= n[0] - 1 && b <= n[1] - 1) || (deep && c > n[2] - 1))
      return null;
    const i = Math.min(n[0] - 2, Math.floor(a)),
      j = Math.min(n[1] - 2, Math.floor(b)),
      k = deep ? Math.min(n[2] - 2, Math.floor(c)) : 0;
    const u = a - i,
      v = b - j,
      w = c - k;
    const row = n[0],
      layer = n[0] * n[1];
    const s = i + row * j + layer * k;
    for (let q = 0; q < channels.length; q++) {
      const f = channels[q];
      let r =
        (1 - v) * ((1 - u) * f[s] + u * f[s + 1]) + v * ((1 - u) * f[s + row] + u * f[s + row + 1]);
      if (deep) {
        const t = s + layer;
        r =
          (1 - w) * r +
          w *
            ((1 - v) * ((1 - u) * f[t] + u * f[t + 1]) + v * ((1 - u) * f[t + row] + u * f[t + row + 1]));
      }
      if (r !== r) return null;
      out[q] = r;
    }
    return out;
  }
  holds(x, y, z) {
    const { lo, hi } = this;
    return x >= lo[0] && x <= hi[0] && y >= lo[1] && y <= hi[1] && z >= lo[2] && z <= hi[2];
  }
  // Largest vector length over the samples.
  get top() {
    if (this.peak != null) return this.peak;
    let m = 0;
    const [a, b, c] = this.channels;
    for (let i = 0; i < a.length; i++) {
      const s = a[i] * a[i] + b[i] * b[i] + (c ? c[i] * c[i] : 0);
      if (s > m) m = s;
    }
    return (this.peak = Math.sqrt(m));
  }
  // A typical speed. One fast cell should not make everything else crawl.
  get typical() {
    if (this.usual != null) return this.usual;
    const [a, b, c] = this.channels,
      all = [];
    const skip = Math.max(1, Math.floor(a.length / 4000));
    for (let i = 0; i < a.length; i += skip) {
      const s = Math.sqrt(a[i] * a[i] + b[i] * b[i] + (c ? c[i] * c[i] : 0));
      if (s > 0) all.push(s);
    }
    all.sort((p, q) => p - q);
    return (this.usual = all.length ? all[Math.floor(all.length * 0.8)] : 0);
  }
}

// Midpoint steps of fixed length along the unit direction.
function trace(grid, start, sign, h, count, stop) {
  const pts = [],
    floor = grid.top * 1e-4,
    deep = grid.n.length > 2;
  let [x, y, z = 0] = start,
    t = 0;
  for (let k = 0; k < count; k++) {
    let v = grid.at(x, y, z);
    if (!v) break;
    let s = Math.hypot(v[0], v[1], deep ? v[2] : 0);
    if (s < floor) break;
    const f = (sign * h) / 2 / s;
    v = grid.at(x + f * v[0], y + f * v[1], deep ? z + f * v[2] : 0);
    if (!v) break;
    s = Math.hypot(v[0], v[1], deep ? v[2] : 0);
    if (s < floor) break;
    const g = (sign * h) / s;
    x += g * v[0];
    y += g * v[1];
    if (deep) z += g * v[2];
    t += (sign * h) / s;
    if (!grid.at(x, y, z)) break;
    if (stop && stop(x, y, k, z)) break;
    pts.push([x, y, z, t, s]);
  }
  return pts;
}

// Evenly spaced streamlines in a plane (Jobard and Lefer, 1997).
export function evenLines(grid, box, gap, limit = 420) {
  const [x0, y0, x1, y1] = box;
  const cell = gap,
    nx = Math.max(1, Math.ceil((x1 - x0) / cell)),
    ny = Math.max(1, Math.ceil((y1 - y0) / cell));
  if (nx * ny > 250000) return [];
  const bins = Array.from({ length: nx * ny }, () => []);
  const bin = (x, y) => [Math.floor((x - x0) / cell), Math.floor((y - y0) / cell)];
  const near = (x, y, d) => {
    const [i, j] = bin(x, y);
    for (let b = Math.max(0, j - 1); b <= Math.min(ny - 1, j + 1); b++)
      for (let a = Math.max(0, i - 1); a <= Math.min(nx - 1, i + 1); a++)
        for (const p of bins[b * nx + a]) {
          const dx = p[0] - x,
            dy = p[1] - y;
          if (dx * dx + dy * dy < d * d) return true;
        }
    return false;
  };
  const inside = (x, y) => x >= x0 && x <= x1 && y >= y0 && y <= y1;
  const h = gap * 0.22,
    lines = [],
    queue = [];
  const run = (seed) => {
    if (!inside(seed[0], seed[1]) || near(seed[0], seed[1], gap * 0.98)) return;
    const v = grid.at(seed[0], seed[1]);
    if (!v) return;
    const speed = Math.hypot(v[0], v[1]);
    const own = [];
    const stop = (x, y, k) => {
      if (!inside(x, y) || near(x, y, gap * 0.5)) return true;
      // Closed orbit: stop on returning to the start.
      return k > 14 && Math.hypot(x - seed[0], y - seed[1]) < h * 0.9;
    };
    const back = trace(grid, seed, -1, h, 1600, stop).reverse();
    const ahead = trace(grid, seed, 1, h, 1600, stop);
    const line = [...back, [seed[0], seed[1], 0, 0, speed], ...ahead];
    if (line.length * h < gap * 1.6) return;
    for (const p of line) {
      if (own.length && Math.hypot(p[0] - own.at(-1)[0], p[1] - own.at(-1)[1]) < gap * 0.3) continue;
      own.push(p);
    }
    for (const p of own) {
      const [i, j] = bin(p[0], p[1]);
      if (i >= 0 && j >= 0 && i < nx && j < ny) bins[j * nx + i].push(p);
    }
    lines.push(line);
    queue.push(own);
  };
  const grow = () => {
    while (queue.length && lines.length < limit) {
      const line = queue.shift();
      for (let k = 1; k < line.length - 1; k += 1) {
        const [ax, ay] = line[k - 1],
          [bx, by] = line[k + 1];
        const l = Math.hypot(bx - ax, by - ay) || 1;
        for (const s of [1, -1])
          run([line[k][0] - (s * gap * (by - ay)) / l, line[k][1] + (s * gap * (bx - ax)) / l]);
      }
    }
  };
  run([(x0 + x1) / 2, (y0 + y1) / 2]);
  grow();
  // Recirculation zones are not reached from the main stream.
  for (let j = 0.5; j < ny; j += 1)
    for (let i = 0.5; i < nx && lines.length < limit; i += 1) {
      run([x0 + i * cell, y0 + j * cell]);
      if (queue.length) grow();
    }
  return lines;
}

// Streamlines through a 3D volume, started where they show the most.
export function spaceLines(grid, seeds, reach) {
  const h = Math.min(...grid.step) * 0.5,
    lines = [];
  for (const s of seeds) {
    const v = grid.at(...s);
    if (!v) continue;
    const speed = Math.hypot(v[0], v[1], v[2]);
    const back = trace(grid, s, -1, h, Math.ceil(reach / h)).reverse();
    const ahead = trace(grid, s, 1, h, Math.ceil(reach / h));
    const line = [...back, [...s, 0, speed], ...ahead].filter((_, i) => i % 2 === 0);
    if (line.length > 6) lines.push(line);
  }
  return lines;
}

// Where the air from `p` is when it has come as far as `x`.
export function follow(grid, p, x) {
  const h = Math.min(...grid.step.filter((s, k) => k < 2)) * 0.6,
    line = trace(grid, p, 1, h, 8000, (at) => at >= x);
  return line.length ? line.at(-1) : p;
}

// The point of the inlet whose air ends at `p`, the front of a body.
export function upstream(grid, p) {
  const h = Math.min(...grid.step) * 0.5,
    line = trace(grid, p, -1, h, 20000);
  return line.length ? line.at(-1).slice(0, 3) : p;
}

// Closed paths of air that circles behind a body, in the upright plane through
// its middle and in the flat one: from the heart of each eddy to its edge.
// Only rounds that stay in the air count: the values one point inside a body
// run backwards, so a path across its wall would close as well.
export function eddyLines(grid, { lo, hi, middle, size, fluid, planes = [2, 1] }) {
  const h = Math.min(...grid.step) * 0.5,
    far = Math.ceil((5 * size) / h),
    air = new Grid(grid.axes, [fluid]);
  // One round from here back to here, or null where air does not circle.
  const round = (p) => {
    const v = grid.at(...p);
    if (!v) return null;
    const first = [...p, 0, Math.hypot(v[0], v[1], v[2])];
    let wide = 0,
      back = false;
    const line = trace(grid, p, 1, h, far, (x, y, k, z) => {
      const d = Math.hypot(x - p[0], y - p[1], z - p[2]);
      wide = Math.max(wide, d);
      return (back = wide > 0.05 * size && d < 0.03 * size + 0.1 * (wide - 0.05 * size) && d < 0.5 * wide);
    });
    if (!back) return null;
    line.unshift(first);
    if (line.some(([x, y, z]) => !(air.at(x, y, z)?.[0] > 0.5))) return null;
    // Spread the small gap at the end over the whole round.
    const end = line.at(-1),
      gap = [0, 1, 2].map((k) => p[k] - end[k]);
    line.forEach((q, i) => {
      for (let k = 0; k < 3; k++) q[k] += (gap[k] * i) / (line.length - 1);
    });
    line.closed = true;
    return line;
  };
  const sets = planes.map((plane) => {
    const across = plane === 2 ? 1 : 2,
      out = [];
    for (const side of [-1, 1]) {
      const found = [];
      for (let i = 0; i < 22; i++)
        for (let j = 0; j < 14; j++) {
          const p = [...middle];
          p[0] = lo[0] + ((i + 0.5) / 22) * (hi[0] - lo[0]);
          p[across] += (side * ((j + 0.5) / 14) * (hi[across] - lo[across])) / 2;
          const line = round(p);
          if (line) found.push(line);
        }
      found.sort((a, b) => a.length - b.length);
      const longest = found.at(-1)?.length;
      let last = 0;
      for (const share of [0.28, 0.64, 1]) {
        const line = found.reduce((best, l) => (Math.abs(l.length - share * longest) < Math.abs(best.length - share * longest) ? l : best), found[0]);
        if (line && line.length > last + 0.14 * longest) out.push(line);
        last = line?.length;
      }
    }
    return out;
  });
  return { upright: sets[0], flat: sets[1] || [] };
}

// The air that leaves round nozzles, as nested tubes: for every nozzle and
// radius a ring of paths, followed downstream with fourth-order steps. Each
// path is a row of `rings` points: x, y, z and the time since the inlet, or -1
// after its end. Yields after every nozzle.
export function* tubes(grid, { at, radii, around, rings, every, end, pace }) {
  const data = new Float32Array(4 * at.length * radii.length * around * rings),
    slow = grid.typical * 1e-4,
    d = new Float64Array(3);
  const way = (x, y, z) => {
    const v = grid.at(x, y, z);
    if (!v) return 0;
    const s = Math.sqrt(v[0] * v[0] + v[1] * v[1] + v[2] * v[2]);
    if (!(s > slow)) return 0;
    d[0] = v[0] / s;
    d[1] = v[1] / s;
    d[2] = v[2] / s;
    return s;
  };
  let row = 0;
  for (const centre of at) {
    for (const r of radii)
      for (let k = 0; k < around; k++, row++) {
        const to = 4 * row * rings;
        if (!r && k) {
          data.copyWithin(to, to - 4 * rings, to);
          continue;
        }
        const turn = (2 * Math.PI * k) / around;
        let x = grid.lo[0],
          y = centre[0] + r * Math.cos(turn),
          z = centre[1] + r * Math.sin(turn),
          t = 0,
          live = true;
        for (let i = 0; i < rings; i++) {
          const o = to + 4 * i;
          data[o] = x;
          data[o + 1] = y;
          data[o + 2] = z;
          data[o + 3] = live ? t : -1;
          for (let q = 0; live && q < every; q++) {
            const h = pace(x),
              a = way(x, y, z),
              [ax, ay, az] = d,
              b = a && way(x + (h / 2) * ax, y + (h / 2) * ay, z + (h / 2) * az),
              [bx, by, bz] = d,
              c = b && way(x + (h / 2) * bx, y + (h / 2) * by, z + (h / 2) * bz),
              [cx, cy, cz] = d,
              e = c && way(x + h * cx, y + h * cy, z + h * cz);
            if (!e) {
              live = false;
              break;
            }
            x += (h / 6) * (ax + 2 * bx + 2 * cx + d[0]);
            y += (h / 6) * (ay + 2 * by + 2 * cy + d[1]);
            z += (h / 6) * (az + 2 * bz + 2 * cz + d[2]);
            t += (h / 6) * (1 / a + 2 / b + 2 / c + 1 / e);
            if (x >= end) live = false;
          }
        }
      }
    yield row;
  }
  return data;
}

// Halton points give an even spread without a visible lattice.
export function halton(i, base) {
  let f = 1,
    r = 0;
  while (i > 0) {
    f /= base;
    r += f * (i % base);
    i = Math.floor(i / base);
  }
  return r;
}

// Tracer particles with a short history of positions for the tail.
export class Tracers {
  constructor(grid, count, tail = 20) {
    Object.assign(this, { grid, count, tail });
    this.pos = new Float32Array(3 * count);
    this.age = new Float32Array(count);
    this.life = new Float32Array(count);
    // Texture layout: one row per particle, one column per past step.
    this.trail = new Float32Array(4 * count * tail);
    this.head = 0;
    this.serial = 1;
    for (let i = 0; i < count; i++) {
      this.spawn(i);
      this.age[i] = Math.random() * this.life[i];
    }
  }
  spawn(i) {
    const { grid, pos, tail, trail } = this;
    const deep = grid.n.length > 2;
    for (let tries = 0; tries < 30; tries++) {
      const s = this.serial++;
      const b = this.box; // the visible part of a plane
      const p = [halton(s, 2), halton(s, 3), deep ? halton(s, 5) : 0].map((t, k) =>
        k >= grid.lo.length ? 0 : b ? b[k] + t * (b[k + 2] - b[k]) : grid.lo[k] + t * (grid.hi[k] - grid.lo[k]),
      );
      const v = grid.at(p[0], p[1], p[2]);
      if (!v) continue;
      pos.set(p, 3 * i);
      const speed = Math.hypot(v[0], v[1], deep ? v[2] : 0);
      for (let k = 0; k < tail; k++) trail.set([p[0], p[1], p[2], speed], 4 * (i * tail + k));
      break;
    }
    this.age[i] = 0;
    this.life[i] = 1.6 + Math.random() * 2.6;
  }
  // Advance by dt display seconds. pace converts them to flow seconds.
  step(dt, pace, lift = null) {
    const { grid, pos, age, life, trail, tail, count } = this;
    const deep = grid.n.length > 2;
    this.head = (this.head + 1) % tail;
    const t = dt * pace,
      floor = grid.top * 2e-4;
    for (let i = 0; i < count; i++) {
      age[i] += dt;
      const q = 3 * i;
      let v = age[i] < life[i] ? grid.at(pos[q], pos[q + 1], pos[q + 2]) : null;
      if (v) {
        v = grid.at(
          pos[q] + (v[0] * t) / 2,
          pos[q + 1] + (v[1] * t) / 2,
          deep ? pos[q + 2] + (v[2] * t) / 2 : 0,
        );
      }
      const speed = v ? Math.hypot(v[0], v[1], deep ? v[2] : 0) : 0;
      if (!v || speed < floor) {
        this.spawn(i);
        if (lift) this.raise(i, lift);
        continue;
      }
      pos[q] += v[0] * t;
      pos[q + 1] += v[1] * t;
      if (deep) pos[q + 2] += v[2] * t;
      const z = deep ? pos[q + 2] : lift ? lift(pos[q], pos[q + 1]) : 0;
      const k = 4 * (i * tail + this.head);
      trail[k] = pos[q];
      trail[k + 1] = pos[q + 1];
      trail[k + 2] = z;
      trail[k + 3] = speed;
    }
  }
  raise(i, lift) {
    const z = lift(this.pos[3 * i], this.pos[3 * i + 1]);
    for (let k = 0; k < this.tail; k++) this.trail[4 * (i * this.tail + k) + 2] = z;
  }
  // Fade in at birth and out at the end of life.
  fades(out) {
    for (let i = 0; i < this.count; i++) {
      const a = this.age[i],
        b = this.life[i] - a;
      out[i] = Math.max(0, Math.min(1, a / 0.45, b / 0.6));
    }
    return out;
  }
}

// Grow samples outwards by a few cells so that interpolation next to a wall
// uses the nearest fluid values. The wall itself is drawn on top.
export function dilate(values, w, h, rings) {
  const out = Float32Array.from(values);
  let front = [];
  for (let s = 0; s < out.length; s++) if (out[s] !== out[s]) front.push(s);
  for (let r = 0; r < rings && front.length; r++) {
    const set = [],
      rest = [];
    for (const s of front) {
      const i = s % w,
        j = (s / w) | 0;
      let sum = 0,
        n = 0;
      for (let b = -1; b <= 1; b++)
        for (let a = -1; a <= 1; a++) {
          if (i + a < 0 || j + b < 0 || i + a >= w || j + b >= h) continue;
          const v = out[s + a + b * w];
          if (v === v) {
            sum += v;
            n++;
          }
        }
      if (n) set.push(s, sum / n);
      else rest.push(s);
    }
    for (let k = 0; k < set.length; k += 2) out[set[k]] = set[k + 1];
    front = rest;
  }
  return out;
}

// Join loose segments [x0 y0 x1 y1 …] into closed loops.
export function loops(segments, tolerance = 0) {
  let lo = Infinity,
    hi = -Infinity;
  for (const v of segments) {
    if (v < lo) lo = v;
    if (v > hi) hi = v;
  }
  const e = tolerance || (hi - lo) * 1e-6 || 1e-12;
  const key = (x, y) => Math.round(x / e) + ',' + Math.round(y / e);
  const ends = new Map();
  const count = segments.length / 4,
    used = new Uint8Array(count);
  for (let k = 0; k < count; k++)
    for (const s of [0, 2]) {
      const id = key(segments[4 * k + s], segments[4 * k + s + 1]);
      if (!ends.has(id)) ends.set(id, []);
      ends.get(id).push([k, s]);
    }
  const out = [];
  for (let k = 0; k < count; k++) {
    if (used[k]) continue;
    used[k] = 1;
    const line = [
      [segments[4 * k], segments[4 * k + 1]],
      [segments[4 * k + 2], segments[4 * k + 3]],
    ];
    const first = key(...line[0]);
    for (;;) {
      const id = key(...line.at(-1));
      if (id === first) break;
      const next = (ends.get(id) || []).find(([q]) => !used[q]);
      if (!next) break;
      const [q, s] = next;
      used[q] = 1;
      line.push([segments[4 * q + 2 - s], segments[4 * q + 3 - s]]);
    }
    if (line.length > 2) out.push(line);
  }
  return out;
}

// Outline where the plane axis = height cuts a triangle surface.
export function cut(body, axis, height) {
  const { xyz, tri } = body,
    [a, b] = [0, 1, 2].filter((k) => k !== axis),
    out = [];
  for (let k = 0; k < tri.length; k += 3) {
    const pts = [];
    for (let s = 0; s < 3; s++) {
      const p = 3 * tri[k + s],
        q = 3 * tri[k + ((s + 1) % 3)];
      const u = xyz[p + axis] - height,
        v = xyz[q + axis] - height;
      if (u >= 0 === v >= 0) continue;
      const t = u / (u - v);
      pts.push(xyz[p + a] + t * (xyz[q + a] - xyz[p + a]), xyz[p + b] + t * (xyz[q + b] - xyz[p + b]));
    }
    if (pts.length === 4) out.push(...pts);
  }
  return out;
}
export const area = (line) => {
  let s = 0;
  for (let i = 0; i < line.length; i++) {
    const [a, b] = line[i],
      [c, d] = line[(i + 1) % line.length];
    s += a * d - c * b;
  }
  return s / 2;
};
