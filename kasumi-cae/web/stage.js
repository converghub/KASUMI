// The drawing surface: a WebGL canvas for fields and a 2D canvas above it
// for axes, bodies and marks. All positions are in the saved units.
import { program, texture, mesh, mat, sub, cross, norm, dot } from './gl.js';
import * as glsl from './shaders.js';
import { Grid, Tracers, evenLines, spaceLines, dilate, loops, cut, area, halton } from './flow.js';
import { lut } from './colors.js';
import { clamp, fmt } from './util.js';

const FOV = 0.5;
const still = matchMedia('(prefers-reduced-motion: reduce)');
const light = norm([0.42, 0.82, 0.5]);
export const angles = {
  tilt: [-0.62, 0.42],
  front: [0, 0.02],
  side: [-Math.PI / 2, 0.02],
  top: [0, 1.5],
};

// Where the corner is cut out of a solid block, as a fraction of each side.
const corner = { x: 0.42, y: 0.5, z: 0.5 };

export class Stage {
  constructor(canvas, over, hooks = {}) {
    Object.assign(this, { canvas, over, hooks });
    this.loop = this.loop.bind(this);
    const gl = (this.gl = canvas.getContext('webgl2', {
      antialias: true,
      alpha: true,
      premultipliedAlpha: true,
      powerPreference: 'high-performance',
    }));
    this.programs = {};
    if (gl) {
      for (const [k, v] of Object.entries(glsl)) this.programs[k] = program(gl, v[0], v[1], k);
      this.blank = gl.createVertexArray();
    }
    this.layers = {
      tracers: true,
      lines: false,
      contour: false,
      mesh: false,
      slice: true,
      block: false,
      haze: false,
      iso: false,
      surface: true,
      force: true,
    };
    this.look = { density: 1, speed: 1, level: 0.6, haze: 0.5, slice: { axis: 'z', at: 0.5 }, cut: { ...corner } };
    this.color = { lo: 0, hi: 1, scale: 'mist' };
    this.mode = 'none';
    this.clock = 0;
    this.quality = 1;
    this.marks = [];
    this.home();
    this.watch = new ResizeObserver(() => this.touch());
    this.watch.observe(canvas);
    canvas.addEventListener('webglcontextlost', (e) => {
      e.preventDefault();
      this.hooks.lost?.();
    });
    this.input();
  }

  // ---- scene -------------------------------------------------------------
  clear() {
    for (const t of this.owned || []) t.free();
    this.owned = [];
    for (const k of ['frame', 'marks']) this.space?.[k]?.free();
    this.mode = 'none';
    this.flat = this.space = this.tank = this.tracers = this.lineMesh = this.pick = null;
    this.lineList = null;
    this.marks = [];
    this.stopTour();
    this.touch();
  }
  own(x) {
    (this.owned ||= []).push(x);
    return x;
  }
  // A plane of samples, with an optional in-plane velocity.
  setPlane(arr, extra = {}) {
    const keep = this.flat?.key === extra.key && this.flat;
    if (!keep) this.clear();
    const { gl } = this,
      { w, h, x, y, values, velocity } = arr;
    const filled = dilate(values, w, h, 4),
      pack = new Float32Array(2 * w * h);
    for (let s = 0; s < w * h; s++) {
      const good = filled[s] === filled[s];
      pack[2 * s] = good ? filled[s] : 0;
      pack[2 * s + 1] = good ? 1 : 0;
    }
    const f = keep || (this.flat = { key: extra.key });
    if (f.field && f.w === w && f.h === h) f.field.write(pack);
    else f.field = this.own(texture(gl, { size: [w, h], format: 'rg32f', data: pack }));
    const dx = (x[w - 1] - x[0]) / (w - 1),
      dy = (y[h - 1] - y[0]) / (h - 1);
    Object.assign(f, { arr, w, h, dx, dy, angle: 0, disc: null, crop: null, solids: [], ...extra });
    f.lo = [x[0], y[0]];
    f.hi = [x[w - 1], y[h - 1]];
    f.values = new Grid([x, y], [filled]);
    if (velocity) {
      f.grid = new Grid([x, y], velocity);
      this.tracers = this.lineList = null;
    } else f.grid = this.tracers = this.lineList = null;
    if (!keep && f.solids.length && this.gl) f.prism = this.own(this.extrude(f.solids));
    if (this.mode !== 'flat' && this.mode !== 'relief') {
      this.mode = extra.mode || 'flat';
      this.home();
    }
    this.touch();
  }
  extrude(solids) {
    const at = [],
      normal = [];
    const push = (p, n) => (at.push(...p), normal.push(...n));
    for (const loop of solids) {
      const line = area(loop) < 0 ? [...loop].reverse() : loop;
      for (const [a, b, c] of triangulate(line))
        for (const p of [a, b, c]) push([p[0], p[1], 1.02], [0, 0, 1]);
      const sharp = line.map((p, i) => {
        const q = line[(i + 1) % line.length];
        return norm([q[1] - p[1], p[0] - q[0], 0]);
      });
      line.forEach((p, i) => {
        const j = (i + 1) % line.length,
          q = line[j];
        const smooth = (a, b) => (dot(a, b) > 0.8 ? norm(a.map((v, k) => v + b[k])) : a);
        const n = sharp[i],
          na = smooth(n, sharp[(i + line.length - 1) % line.length]),
          nb = smooth(n, sharp[j]);
        for (const [r, z, m] of [
          [p, 0, na],
          [q, 0, nb],
          [q, 1.02, nb],
          [p, 0, na],
          [q, 1.02, nb],
          [p, 1.02, na],
        ])
          push([r[0], r[1], z], m);
      });
    }
    return mesh(this.gl, [
      [new Float32Array(at), 3],
      [new Float32Array(normal), 3],
      [new Float32Array(at.length / 3), 1],
    ]);
  }

  // Whole fields of a three-dimensional case.
  // turned lays y along the screen and x towards the viewer. marks are
  // boundary lines and tags are names at points, both in saved units.
  setSpace({ axes, velocity, body, duct, seeds, inside, turned, marks, tags }) {
    this.clear();
    const s = (this.space = { body, duct, inside, turned });
    this.fillSpace({ axes, velocity, marks, tags });
    s.seeds = seeds;
    if (body) s.mesh = this.own(this.facets(body));
    if (duct) s.shell = this.own(this.shell(s.lo[0], s.hi[0], duct, duct.outer));
    if (duct?.inner) s.core = this.own(this.shell(s.lo[0], s.hi[0], duct, duct.inner));
    this.look.cut = { ...corner };
    this.mode = 'space';
    this.home();
    this.touch();
  }
  // The same scene at another time. The camera and the layers stay.
  fillSpace({ axes, velocity, marks, tags }) {
    const s = this.space;
    s.axes = axes;
    s.lo = axes.map((a) => a[0]);
    s.hi = axes.map((a) => a[a.length - 1]);
    s.n = axes.map((a) => a.length);
    s.grid = new Grid(axes, velocity);
    s.tags = tags;
    for (const k of ['frame', 'marks']) s[k]?.free();
    s.frame = this.polylines(this.edges(s));
    s.marks = marks ? this.polylines(marks) : null;
    this.tracers = this.lineList = null;
    this.touch();
  }
  // Half floats keep eleven bits, so store the position within [lo, hi].
  setVolume(values, { lo, hi }) {
    const base = lo,
      unit = hi - lo || 1;
    const s = this.space,
      count = values.length,
      pack = new Float32Array(2 * count);
    for (let i = 0; i < count; i++) {
      const v = values[i];
      if (v === v) {
        pack[2 * i] = (v - base) / unit;
        pack[2 * i + 1] = 1;
      }
    }
    Object.assign(s, { base, unit });
    s.values = new Grid(s.axes, [values]);
    if (s.cloud) s.cloud.write(pack);
    else s.cloud = this.own(texture(this.gl, { size: s.n, format: 'rg16f', data: pack, linear: true }));
    this.touch();
  }
  // Split vertices where faces meet at an edge; share normals elsewhere.
  facets(body) {
    const { xyz, tri, pressure } = body,
      count = tri.length;
    const face = [],
      around = new Map();
    const key = (v) => [0, 1, 2].map((k) => xyz[3 * v + k].toPrecision(6)).join();
    const p = (v) => [xyz[3 * v], xyz[3 * v + 1], xyz[3 * v + 2]];
    for (let k = 0; k < count; k += 3) {
      const [a, b, c] = [p(tri[k]), p(tri[k + 1]), p(tri[k + 2])];
      const n = cross(sub(b, a), sub(c, a));
      face.push(n);
      for (let s = 0; s < 3; s++) {
        const id = key(tri[k + s]);
        if (!around.has(id)) around.set(id, []);
        around.get(id).push(k / 3);
      }
    }
    const unit = face.map(norm);
    const at = new Float32Array(3 * count),
      normal = new Float32Array(3 * count),
      value = new Float32Array(count);
    for (let k = 0; k < count; k++) {
      const f = (k / 3) | 0,
        sum = [0, 0, 0];
      for (const g of around.get(key(tri[k])))
        if (dot(unit[f], unit[g]) > 0.76) for (let s = 0; s < 3; s++) sum[s] += face[g][s];
      at.set(p(tri[k]), 3 * k);
      normal.set(norm(sum), 3 * k);
      value[k] = pressure ? pressure[tri[k]] : 0;
    }
    return mesh(this.gl, [
      [at, 3],
      [normal, 3],
      [value, 1],
    ]);
  }
  shell(x0, x1, { y, z }, r) {
    const at = [],
      normal = [],
      N = 96;
    for (let i = 0; i < N; i++)
      for (const [k, x] of [
        [0, x0],
        [1, x0],
        [1, x1],
        [0, x0],
        [1, x1],
        [0, x1],
      ]) {
        const a = (2 * Math.PI * (i + k)) / N;
        at.push(x, y + r * Math.cos(a), z + r * Math.sin(a));
        normal.push(0, Math.cos(a), Math.sin(a));
      }
    return mesh(this.gl, [
      [new Float32Array(at), 3],
      [new Float32Array(normal), 3],
      [new Float32Array(at.length / 3), 1],
    ]);
  }
  edges({ lo, hi, duct }) {
    const out = [];
    if (duct) {
      for (const r of [duct.outer, duct.inner])
        if (r)
          for (const x of [lo[0], hi[0]])
            out.push(
              Array.from({ length: 97 }, (_, i) => {
                const a = (2 * Math.PI * i) / 96;
                return [x, duct.y + r * Math.cos(a), duct.z + r * Math.sin(a), 0, 0];
              }),
            );
      return out;
    }
    for (let axis = 0; axis < 3; axis++)
      for (const a of [0, 1])
        for (const b of [0, 1]) {
          const p = [0, 0, 0],
            [i, j] = [0, 1, 2].filter((k) => k !== axis);
          p[i] = a ? hi[i] : lo[i];
          p[j] = b ? hi[j] : lo[j];
          const q = [...p];
          p[axis] = lo[axis];
          q[axis] = hi[axis];
          out.push([
            [...p, 0, 0],
            [...q, 0, 0],
          ]);
        }
    return out;
  }
  // Any other drawing on the 2D canvas. paint returns a pick function.
  setCustom(paint) {
    if (this.mode !== 'custom') {
      this.clear();
      this.mode = 'custom';
      this.home();
    }
    this.custom = paint;
    this.touch();
  }
  // Water: film is {size:[T,nz,ny,nx], time, data}, tracks the floats.
  setTank(tank) {
    if (!this.tank) {
      this.clear();
      this.mode = 'tank';
      this.tank = { ...tank, soft: new Map(), shown: [-1, -1], now: tank.time?.at(-1) ?? 0 };
      const { gl } = this,
        [, nz, ny, nx] = tank.size;
      this.tank.film = this.own(texture(gl, { size: [nx, ny, nz], format: 'rg8', linear: true }));
      this.tank.level = this.own(texture(gl, { size: [nx, nz], format: 'rg16f', linear: true }));
      const [L, H, W] = tank.box;
      this.tank.frame = this.own(this.polylines(this.edges({ lo: [0, 0, 0], hi: [L, H, W] })));
      this.home();
    } else Object.assign(this.tank, tank);
    this.touch();
  }
  // Light smoothing of the liquid fraction for the drawn surface only.
  softened(k) {
    const { size, data, soft } = this.tank;
    if (soft.has(k)) return soft.get(k);
    const [, nz, ny, nx] = size,
      n = nx * ny * nz;
    const raw = data.subarray(k * n, (k + 1) * n);
    const a = new Uint8Array(n),
      b = new Uint8Array(n);
    const pass = (src, dst, stride, len) => {
      for (let s = 0; s < n; s++) {
        const i = Math.floor(s / stride) % len;
        const p = i ? src[s - stride] : src[s],
          q = i < len - 1 ? src[s + stride] : src[s];
        dst[s] = (p + 2 * src[s] + q + 2) >> 2;
      }
    };
    pass(raw, a, 1, nx);
    pass(a, b, nx, ny);
    pass(b, a, nx * ny, nz);
    const level = new Float32Array(nx * nz);
    let top = 0;
    const dy = this.tank.box[1] / ny;
    for (let z = 0; z < nz; z++)
      for (let y = 0; y < ny; y++)
        for (let x = 0; x < nx; x++) {
          const s = x + nx * (y + ny * z);
          level[x + nx * z] += (raw[s] / 255) * dy;
          if (y > top && a[s] > 100) top = y;
        }
    const out = { body: a, level, top: Math.min(this.tank.box[1], (top + 2) * dy) };
    soft.set(k, out);
    if (soft.size > 24) soft.delete(soft.keys().next().value);
    return out;
  }
  tankFrame() {
    const t = this.tank,
      { time, shown } = t;
    let k = 0;
    while (k < time.length - 2 && time[k + 1] <= t.now) k++;
    const last = Math.min(k + 1, time.length - 1);
    const blend = last > k ? clamp((t.now - time[k]) / (time[last] - time[k]), 0, 1) : 0;
    if (shown[0] !== k || shown[1] !== last) {
      const a = this.softened(k),
        b = this.softened(last),
        n = a.body.length;
      const mix = new Uint8Array(2 * n),
        flat = new Float32Array(2 * a.level.length);
      for (let i = 0; i < n; i++) {
        mix[2 * i] = a.body[i];
        mix[2 * i + 1] = b.body[i];
      }
      for (let i = 0; i < a.level.length; i++) {
        flat[2 * i] = a.level[i];
        flat[2 * i + 1] = b.level[i];
      }
      t.film.write(mix);
      t.level.write(flat);
      t.top = Math.max(a.top, b.top);
      t.shown = [k, last];
    }
    const place = new Float32Array(24),
      pole = new Float32Array(24);
    if (t.tracks) {
      const { count, times, values } = t.tracks;
      let s = 0,
        e = times.length - 1;
      while (e - s > 1) {
        const m = (s + e) >> 1;
        if (times[m] <= t.now) s = m;
        else e = m;
      }
      const w = clamp((t.now - times[s]) / (times[e] - times[s] || 1), 0, 1);
      for (let i = 0; i < count; i++) {
        const at = (k, c) => values[6 * (k * count + i) + c];
        const axis = norm([3, 4, 5].map((c) => (1 - w) * at(s, c) + w * at(e, c)));
        for (let c = 0; c < 3; c++) {
          place[3 * i + c] = (1 - w) * at(s, c) + w * at(e, c);
          pole[3 * i + c] = axis[c];
        }
      }
    }
    return { blend, place, pole };
  }

  // ---- camera ------------------------------------------------------------
  home(name = 'tilt') {
    let [yaw, pitch] = this.mode === 'relief' && name === 'tilt' ? [-0.42, 0.62] : angles[name];
    if (this.mode === 'tank' && name === 'tilt') yaw = this.tank?.yaw ?? yaw;
    if (this.mode === 'space' && this.space.turned && name === 'tilt') [yaw, pitch] = [0.42, 0.5];
    this.goal = { zoom: 1, dx: 0, dy: 0, yaw, pitch, px: 0, py: 0, lift: this.mode === 'relief' ? 1 : 0 };
    if (!this.cam || still.matches) this.cam = { ...this.goal };
    this.fitted = null;
    this.linesStale = true;
    this.touch();
  }
  turn(name) {
    let [yaw, pitch] = angles[name];
    if (this.mode === 'tank' && name === 'tilt') yaw = this.tank.yaw ?? yaw;
    // Take the short way round.
    const turns = Math.round((this.cam.yaw - yaw) / (2 * Math.PI));
    Object.assign(this.goal, { yaw: yaw + 2 * Math.PI * turns, pitch, px: 0, py: 0, zoom: 1 });
    this.touch();
  }
  setMode(mode) {
    if (mode === this.mode || !this.flat) return;
    const from = this.mode;
    this.mode = mode;
    this.home();
    if (mode === 'relief' && from === 'flat' && !still.matches)
      this.cam = { ...this.goal, yaw: 0, pitch: 1.52, lift: 0 };
    if (mode === 'flat') this.cam = { ...this.goal };
    this.lineList = null;
    this.tracers = null;
    this.touch();
  }
  // Corners of what is shown, in the units of the data.
  bounds() {
    if (this.mode === 'tank') return [[0, 0, 0], this.tank.box];
    if (this.mode === 'space') return [this.space.lo, this.space.hi];
    const { lo, hi } = this.flat;
    return [[...lo, 0], [...hi, 1]];
  }
  model() {
    const [lo, hi] = this.bounds();
    const c = lo.map((v, i) => (v + hi[i]) / 2);
    if (this.mode === 'relief') {
      const [w, h] = [hi[0] - lo[0], hi[1] - lo[1]],
        k = 2 / Math.hypot(w, h);
      const up = Math.max(1e-5, this.cam.lift * (0.3 * Math.min(w, h) + 0.05 * Math.max(w, h)) * k);
      this.liftScale = up;
      return new Float32Array([
        k, 0, 0, 0, 0, 0, -k, 0, 0, up, 0, 0, -c[0] * k, -up / 2, c[1] * k, 1,
      ]);
    }
    const k = 2 / Math.hypot(...hi.map((v, i) => v - lo[i]));
    if (this.space?.turned)
      return new Float32Array([0, 0, k, 0, k, 0, 0, 0, 0, k, 0, 0, -c[1] * k, -c[2] * k, -c[0] * k, 1]);
    return new Float32Array([k, 0, 0, 0, 0, k, 0, 0, 0, 0, k, 0, -c[0] * k, -c[1] * k, -c[2] * k, 1]);
  }
  camera() {
    const w = this.width,
      h = this.height,
      { yaw, pitch, zoom, px, py } = this.cam;
    const M = this.model();
    const dir = [Math.sin(yaw) * Math.cos(pitch), Math.sin(pitch), Math.cos(yaw) * Math.cos(pitch)];
    const at = (dist) => {
      const eye = dir.map((v) => v * dist);
      const V = mat.look(eye, [0, 0, 0], [0, 1, 0]);
      V[12] += px * dist;
      V[13] += (py + (this.raise || 0)) * dist;
      const P = mat.perspective(FOV, w / h, Math.max(0.01, dist - 1.6), dist + 1.6);
      return { V, P, eye };
    };
    if (!this.fitted || this.fitted.w !== w || this.fitted.h !== h) {
      // The closest distance at which every corner stays in view for the
      // standard angle, so turning the view does not change its scale.
      const [lo, hi] = this.bounds();
      const goal = this.goal,
        saved = this.cam;
      this.cam = { ...goal, px: 0, py: 0 };
      // Part of the height that the controls leave free, and its middle.
      const [top, low] = this.bare || this.slim ? [0, 0] : [66, this.mode === 'tank' ? 14 : 92],
        free = top ? (0.97 * (h - top - low)) / h : 0.84;
      this.raise = ((low - top) / h) * Math.tan(FOV / 2);
      const full = this.model();
      this.cam = saved;
      const d = [
        Math.sin(goal.yaw) * Math.cos(goal.pitch),
        Math.sin(goal.pitch),
        Math.cos(goal.yaw) * Math.cos(goal.pitch),
      ];
      let a = 1.05,
        b = 40;
      for (let k = 0; k < 30; k++) {
        const m = (a + b) / 2;
        const V = mat.look(d.map((v) => v * m), [0, 0, 0], [0, 1, 0]);
        const P = mat.perspective(FOV, w / h, 0.01, 80);
        const T = mat.mul(P, mat.mul(V, full));
        let ok = true;
        for (let q = 0; q < 8; q++) {
          const c = mat.apply(T, [q & 1 ? hi[0] : lo[0], q & 2 ? hi[1] : lo[1], q & 4 ? hi[2] : lo[2]]);
          if (c[3] <= 0 || Math.abs(c[0]) > 0.94 || Math.abs(c[1]) > free) ok = false;
        }
        if (ok) b = m;
        else a = m;
      }
      this.fitted = { w, h, dist: b };
    }
    const { V, P, eye } = at(this.fitted.dist / zoom);
    const VM = mat.mul(V, M),
      view = mat.mul(P, VM);
    const back = mat.invert(view);
    // Eye in data units, including the sideways shift of the view.
    const inv = mat.invert(VM);
    return { view, back, eye: [inv[12], inv[13], inv[14]], M, far: eye };
  }
  // Affine map of the flat view: data to CSS pixels.
  sheet() {
    const f = this.flat,
      w = this.width,
      h = this.height;
    const pad = this.pads;
    const cos = Math.cos(f.angle),
      sin = Math.sin(f.angle);
    const c = [(f.lo[0] + f.hi[0]) / 2, (f.lo[1] + f.hi[1]) / 2];
    const pts = [];
    for (const x of [f.lo[0], f.hi[0]]) for (const y of [f.lo[1], f.hi[1]]) pts.push([x, y]);
    for (const loop of f.solids) if (f.angle) pts.push(...loop);
    let ax = Infinity,
      bx = -Infinity,
      ay = Infinity,
      by = -Infinity;
    for (const [x, y] of pts) {
      const u = cos * (x - c[0]) - sin * (y - c[1]),
        v = sin * (x - c[0]) + cos * (y - c[1]);
      ax = Math.min(ax, u);
      bx = Math.max(bx, u);
      ay = Math.min(ay, v);
      by = Math.max(by, v);
    }
    const W = w - pad.l - pad.r,
      H = h - pad.t - pad.b;
    const fits = [W / (bx - ax), H / (by - ay)];
    const base = this.cover ? Math.max(...fits) : Math.min(...fits);
    const k = base * (this.cover ? this.cover.zoom || 1 : this.cam.zoom);
    let ox = pad.l + W / 2 + this.cam.dx - (k * (ax + bx)) / 2,
      oy = pad.t + H / 2 + this.cam.dy + (k * (ay + by)) / 2;
    if (this.cover) {
      // Keep the named point at a third of the picture, without gaps.
      const q = this.cover.at || c;
      ox = clamp(W * (this.cover.at ? 0.36 : 0.5) - k * (q[0] - c[0]), W - k * bx, -k * ax);
      oy = clamp(H / 2 + k * (q[1] - c[1]), H + k * ay, k * by);
    }
    const to = (x, y) => [
      ox + k * (cos * (x - c[0]) - sin * (y - c[1])),
      oy - k * (sin * (x - c[0]) + cos * (y - c[1])),
    ];
    const from = (px, py) => {
      const u = (px - ox) / k,
        v = (oy - py) / k;
      return [c[0] + cos * u + sin * v, c[1] - sin * u + cos * v];
    };
    const [x0, y0] = to(0, 0),
      sx = (2 * k) / w,
      sy = (2 * k) / h;
    const view = new Float32Array([
      cos * sx, sin * sy, 0, 0, -sin * sx, cos * sy, 0, 0, 0, 0, 0, 0,
      (2 * x0) / w - 1, 1 - (2 * y0) / h, 0, 1,
    ]);
    return { to, from, view, k, center: [ox, oy] };
  }
  get pads() {
    // Room for the axes and for the two rows of controls. The second of two
    // figures has only a title.
    if (this.bare) return { l: 0, r: 0, t: 0, b: 0 };
    // Room for the controls above, and the axis and colour scale below.
    return this.slim ? { l: 66, r: 34, t: 64, b: 40 } : { l: 66, r: 34, t: this.mode === 'custom' ? 94 : 72, b: 116 };
  }
  // Move the flat view so the point under the cursor stays there.
  zoomBy(ratio, x = null, y = null) {
    const g = this.goal,
      flat = this.mode === 'flat' || this.mode === 'custom';
    const zoom = clamp(g.zoom * ratio, flat ? 0.6 : 0.45, flat ? 40 : 9);
    const r = zoom / g.zoom;
    if (flat && x != null) {
      const pad = this.pads;
      const cx = pad.l + (this.width - pad.l - pad.r) / 2,
        cy = pad.t + (this.height - pad.t - pad.b) / 2;
      g.dx = (x - cx) * (1 - r) + r * g.dx;
      g.dy = (y - cy) * (1 - r) + r * g.dy;
    } else if (flat) {
      g.dx *= r;
      g.dy *= r;
    }
    g.zoom = zoom;
    this.linesStale = true;
    this.touch();
  }
  input() {
    const c = this.over,
      down = new Map();
    let moved = 0;
    c.addEventListener('pointerdown', (e) => {
      c.setPointerCapture(e.pointerId);
      down.set(e.pointerId, [e.offsetX, e.offsetY]);
      moved = 0;
      this.stopTour();
      this.hooks.leave?.();
    });
    c.addEventListener('pointermove', (e) => {
      const was = down.get(e.pointerId);
      if (!was) {
        if (this.mode !== 'none' && e.pointerType !== 'touch') this.hooks.hover?.(e.offsetX, e.offsetY);
        return;
      }
      const dx = e.offsetX - was[0],
        dy = e.offsetY - was[1];
      if (down.size === 2) {
        const [a, b] = [...down.values()],
          before = Math.hypot(a[0] - b[0], a[1] - b[1]);
        down.set(e.pointerId, [e.offsetX, e.offsetY]);
        const [p, q] = [...down.values()];
        this.zoomBy(Math.hypot(p[0] - q[0], p[1] - q[1]) / (before || 1), (p[0] + q[0]) / 2, (p[1] + q[1]) / 2);
        moved = 99;
        return;
      }
      moved += Math.abs(dx) + Math.abs(dy);
      if (moved < 4) return;
      down.set(e.pointerId, [e.offsetX, e.offsetY]);
      const g = this.goal;
      if (this.ruler) return this.hooks.drag?.(e.offsetX, e.offsetY);
      if (this.mode === 'flat' || this.mode === 'custom') {
        g.dx += dx;
        g.dy += dy;
        this.cam.dx += dx;
        this.cam.dy += dy;
      } else if (e.shiftKey || e.buttons === 2) {
        g.px += (dx / this.height) * 0.5;
        g.py -= (dy / this.height) * 0.5;
      } else {
        g.yaw -= dx * 0.0085;
        g.pitch = clamp(g.pitch + dy * 0.0075, this.mode === 'relief' ? 0.08 : -1.5, 1.55);
      }
      this.linesStale = true;
      this.touch();
    });
    const up = (e) => {
      if (!down.delete(e.pointerId)) return;
      if (moved < 4) this.hooks.click?.(e.offsetX, e.offsetY);
    };
    c.addEventListener('pointerup', up);
    c.addEventListener('pointercancel', up);
    c.addEventListener('pointerleave', () => this.hooks.leave?.());
    c.addEventListener('contextmenu', (e) => e.preventDefault());
    c.addEventListener('dblclick', () => this.home());
    c.addEventListener(
      'wheel',
      (e) => {
        if (this.mode === 'none') return;
        // Leave plain scrolling to the page until the view is in use.
        if (!(e.ctrlKey || e.metaKey || this.hooks.wheel?.())) return this.hooks.hint?.();
        e.preventDefault();
        this.zoomBy(Math.exp(-e.deltaY * (e.ctrlKey ? 0.012 : 0.0035)), e.offsetX, e.offsetY);
      },
      { passive: false },
    );
    c.addEventListener('keydown', (e) => {
      const step = { ArrowLeft: [-1, 0], ArrowRight: [1, 0], ArrowUp: [0, -1], ArrowDown: [0, 1] }[e.key];
      if (step) {
        if (this.mode === 'flat' || this.mode === 'custom') {
          this.goal.dx -= step[0] * 40;
          this.goal.dy -= step[1] * 40;
        } else {
          this.goal.yaw += step[0] * 0.16;
          this.goal.pitch = clamp(this.goal.pitch - step[1] * 0.12, -1.5, 1.55);
        }
      } else if (e.key === '+' || e.key === ';' || e.key === '=') this.zoomBy(1.25);
      else if (e.key === '-') this.zoomBy(0.8);
      else if (e.key === '0') this.home();
      else return;
      e.preventDefault();
      this.touch();
    });
  }
  // A slow turn around the scene.
  tour() {
    this.touring = !this.touring;
    this.touch();
    return this.touring;
  }
  stopTour() {
    if (!this.touring) return;
    this.touring = false;
    this.hooks.tour?.(false);
  }

  // ---- frame loop --------------------------------------------------------
  touch() {
    this.dirty = true;
    if (!this.ticket) this.ticket = requestAnimationFrame(this.loop);
  }
  get moving() {
    if (this.mode === 'none' || this.mode === 'custom' || this.paused) return false;
    const { tracers, lines } = this.layers;
    if (this.mode === 'tank') return this.tank.playing;
    const flow = this.mode === 'space' ? this.space.grid : this.flat?.grid;
    return Boolean(flow) && flow.top > 0 && (tracers || lines) && !still.matches;
  }
  loop(now) {
    this.ticket = 0;
    const dt = Math.min(0.05, (now - (this.last || now)) / 1000);
    this.last = now;
    let eased = false;
    for (const k of Object.keys(this.goal)) {
      const gap = this.goal[k] - this.cam[k];
      if (Math.abs(gap) > 1e-4) {
        this.cam[k] += still.matches ? gap : gap * (1 - Math.exp(-dt * (k === 'lift' ? 4 : 11)));
        eased = true;
      } else this.cam[k] = this.goal[k];
    }
    if (this.touring) this.goal.yaw = this.cam.yaw = this.cam.yaw + dt * 0.35;
    const moving = this.moving || this.touring || eased;
    if (moving || this.dirty) {
      this.dirty = false;
      this.advance(dt);
      this.draw();
      this.pace(dt, moving);
    }
    if (moving || this.dirty) this.ticket ||= requestAnimationFrame(this.loop);
    else this.last = 0;
  }
  // Lower the resolution of ray-traced views if the machine falls behind.
  pace(dt, moving) {
    if (!moving || dt <= 0 || document.hidden) return;
    this.mean = 0.94 * (this.mean || dt) + 0.06 * dt;
    this.count = (this.count || 0) + 1;
    if (this.count < 45) return;
    if (this.mean > 0.03 && this.quality > 0.5) {
      this.quality = Math.max(0.5, this.quality - 0.15);
      this.count = 0;
    }
  }
  advance(dt) {
    if (this.paused) dt = 0;
    this.clock += dt * this.look.speed;
    if (this.mode === 'tank' && this.tank.playing) {
      const t = this.tank,
        end = t.time.at(-1);
      t.now += dt * t.rate;
      if (t.now >= end) {
        if (t.loop && (t.rest = (t.rest || 0) + dt) > 0.9) {
          t.now = t.time[0];
          t.rest = 0;
        } else t.now = end;
      }
      this.hooks.time?.(t.now);
    }
    const flow = this.mode === 'space' ? this.space?.grid : this.flat?.grid;
    if (!flow || !flow.top || !this.layers.tracers) return;
    if (!this.tracers) {
      const area = this.mode === 'flat' ? this.coverage() : 0;
      const count = Math.round((this.mode === 'space' ? 1500 : area ? clamp(area / 340, 140, 1700) : 1100) * this.look.density);
      this.tracers = new Tracers(flow, count, this.mode === 'space' ? 22 : 27);
      this.fades = new Float32Array(count);
      this.warm(this.mode === 'relief' ? this.lifter() : null);
    }
    if (this.mode === 'flat') this.tracers.box = this.visible();
    const pace = this.timescale / (this.mode === 'flat' ? Math.sqrt(Math.max(1, this.cam.zoom)) : 1);
    if (dt > 0 && !still.matches)
      this.tracers.step(dt, pace * this.look.speed, this.mode === 'relief' ? this.lifter() : null);
  }
  // Part of the plane inside the frame, as [x0, y0, x1, y1].
  visible() {
    const f = this.flat,
      s = this.sheet();
    const pts = [
      [0, 0],
      [this.width, 0],
      [0, this.height],
      [this.width, this.height],
    ].map((p) => s.from(...p));
    const xs = pts.map((p) => p[0]),
      ys = pts.map((p) => p[1]);
    const box = [
      Math.max(f.lo[0], Math.min(...xs)),
      Math.max(f.lo[1], Math.min(...ys)),
      Math.min(f.hi[0], Math.max(...xs)),
      Math.min(f.hi[1], Math.max(...ys)),
    ];
    return box[2] > box[0] && box[3] > box[1] ? box : null;
  }
  // Drawn area of the plane in CSS pixels.
  coverage() {
    const { width: w, height: h } = this;
    if (!w || !h) return 90000;
    const b = this.visible(),
      { k } = this.sheet();
    return b ? (b[2] - b[0]) * (b[3] - b[1]) * k * k : 0;
  }
  warm(lift) {
    for (let k = 0; k < 24; k++) this.tracers.step(1 / 40, this.timescale * this.look.speed, lift);
  }
  // Flow seconds shown per second. A typical particle crosses in ~5 s.
  get timescale() {
    const g = this.mode === 'space' ? this.space.grid : this.flat?.grid;
    if (!g || !g.typical) return 1;
    return (g.hi[0] - g.lo[0]) / g.typical / 6;
  }
  lifter() {
    const { lo, hi } = this.color,
      v = this.flat.values;
    return (x, y) => {
      const r = v.at(x, y);
      return (r && hi > lo ? clamp((r[0] - lo) / (hi - lo), 0, 1) : 0.5) + 0.012;
    };
  }

  // ---- drawing -----------------------------------------------------------
  draw(target = null) {
    const { gl, canvas, over } = this;
    const box = target || { w: canvas.clientWidth, h: canvas.clientHeight, d: Math.min(devicePixelRatio || 1, 3) };
    if (!box.w || !box.h) return;
    this.width = box.w;
    this.height = box.h;
    const heavy = this.mode === 'tank' || (this.mode === 'space' && (this.layers.haze || this.layers.iso));
    const d = heavy && !target ? Math.min(box.d, 2) * this.quality : box.d;
    this.dpr = d;
    const W = Math.round(box.w * d),
      H = Math.round(box.h * d);
    if (canvas.width !== W || canvas.height !== H) {
      canvas.width = W;
      canvas.height = H;
    }
    const OW = Math.round(box.w * box.d),
      OH = Math.round(box.h * box.d);
    if (over.width !== OW || over.height !== OH) {
      over.width = OW;
      over.height = OH;
    }
    const c = (this.c = over.getContext('2d'));
    c.setTransform(box.d, 0, 0, box.d, 0, 0);
    c.clearRect(0, 0, box.w, box.h);
    if (!gl) {
      if (this.mode === 'custom') this.pick = this.custom({ c, w: box.w, h: box.h }, this.cam);
      this.hooks.drawn?.();
      return;
    }
    gl.viewport(0, 0, W, H);
    gl.clearColor(0, 0, 0, 0);
    gl.clearDepth(1);
    gl.depthMask(true);
    gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT);
    gl.enable(gl.BLEND);
    gl.blendFunc(gl.ONE, gl.ONE_MINUS_SRC_ALPHA);
    gl.disable(gl.CULL_FACE);
    this.palette();
    if (this.mode === 'flat') this.drawFlat();
    else if (this.mode === 'relief') this.drawRelief();
    else if (this.mode === 'space') this.drawSpace();
    else if (this.mode === 'tank') this.drawTank();
    else if (this.mode === 'custom') this.pick = this.custom({ c, w: box.w, h: box.h }, this.cam);
    this.hooks.drawn?.();
  }
  palette() {
    if (this.shade !== this.color.scale) {
      this.shadeTexture?.free();
      this.shadeTexture = texture(this.gl, { size: [256, 1], data: lut(this.color.scale), linear: true });
      this.shade = this.color.scale;
    }
    return this.shadeTexture;
  }
  sheetUniforms() {
    const f = this.flat,
      { lo, hi } = this.color;
    return {
      field: f.field,
      lut: this.palette(),
      frame: [f.lo[0], f.lo[1], 1 / f.dx, 1 / f.dy],
      box: f.crop
        ? [f.lo[0], f.crop[0], f.hi[0] - f.lo[0], f.crop[1] - f.crop[0]]
        : [f.lo[0], f.lo[1], f.hi[0] - f.lo[0], f.hi[1] - f.lo[1]],
      cells: [f.w, f.h],
      range: [lo, hi],
      bands: this.layers.contour ? 14 : 0,
      disc: f.disc ? [f.disc.x, f.disc.y, f.disc.outer, f.disc.inner || -1] : [0, 0, 0, 0],
    };
  }
  drawFlat() {
    const { gl } = this,
      s = this.sheet();
    gl.disable(gl.DEPTH_TEST);
    this.programs.flat.use({
      ...this.sheetUniforms(),
      view: s.view,
      dim: this.layers.tracers || this.layers.lines ? 0.86 : 1,
    });
    gl.disable(gl.BLEND); // the first layer replaces the cleared frame
    gl.bindVertexArray(this.blank);
    gl.drawArrays(gl.TRIANGLE_STRIP, 0, 4);
    gl.enable(gl.BLEND);
    if (this.layers.lines) this.drawLines(s.view, null, 1.7);
    if (this.layers.tracers) this.drawTracers(s.view, 1.7);
    this.pick = (x, y) => this.pickFlat(...s.from(x, y));
    this.project = ([x, y]) => s.to(x, y);
    this.annotate(s);
  }
  pickFlat(x, y) {
    const f = this.flat,
      { arr } = f;
    const i = Math.round((x - f.lo[0]) / f.dx),
      j = Math.round((y - f.lo[1]) / f.dy);
    if (i < 0 || j < 0 || i >= f.w || j >= f.h) return null;
    const s = j * f.w + i;
    if (arr.values[s] !== arr.values[s]) return null;
    return {
      at: [arr.x[i], arr.y[j]],
      value: arr.values[s],
      vector: arr.velocity?.map((a) => a[s]),
    };
  }
  drawRelief() {
    const { gl } = this,
      cam = this.camera(),
      f = this.flat;
    gl.enable(gl.DEPTH_TEST);
    const k = cam.M[0],
      up = cam.M[9];
    this.programs.relief.use({
      ...this.sheetUniforms(),
      view: cam.view,
      grid: [Math.min(f.w - 1, 900), Math.min(f.h - 1, 500)],
      lift: 1,
      scale: [k, up],
      eye: [cam.eye[0] * k, cam.eye[1] * k, cam.eye[2] * up],
      // The relief is lit from above its own plane.
      light: norm([0.35, 0.45, 0.8]),
    });
    gl.bindVertexArray(this.blank);
    gl.drawArrays(gl.TRIANGLES, 0, 6 * Math.min(f.w - 1, 900) * Math.min(f.h - 1, 500));
    if (f.prism) {
      this.programs.solid.use({
        view: cam.view,
        eye: cam.eye,
        stretch: [k, k, Math.max(up, 1e-4)],
        light: norm([0.35, 0.45, 0.8]),
        paint: [0.8, 0.81, 0.84],
        tinted: 0,
        glass: 0,
        lut: this.palette(),
        range: [0, 1],
      });
      f.prism.draw();
    }
    gl.depthMask(false);
    if (this.layers.lines) this.drawLines(cam.view, cam.eye, 1.7);
    if (this.layers.tracers) this.drawTracers(cam.view, 1.8);
    gl.depthMask(true);
    this.project = (p) => this.toScreen(cam.view, p);
    this.pick = (x, y) => {
      const [a, b] = this.ray(cam.back, x, y),
        lift = this.lifter();
      for (let k = 0, was = null; k <= 160; k++) {
        const t = k / 160,
          p = a.map((v, i) => v + t * (b[i] - v));
        const gap = p[2] - lift(p[0], p[1]);
        const inside = p[0] >= f.lo[0] && p[0] <= f.hi[0] && p[1] >= f.lo[1] && p[1] <= f.hi[1];
        if (inside && was != null && was > 0 && gap <= 0) return this.pickFlat(p[0], p[1]);
        was = inside ? gap : null;
      }
      return null;
    };
    this.sizes(cam);
  }
  ray(back, x, y) {
    const u = (2 * x) / this.width - 1,
      v = 1 - (2 * y) / this.height;
    return [mat.apply(back, [u, v, -1]).slice(0, 3), mat.apply(back, [u, v, 1]).slice(0, 3)];
  }
  toScreen(view, p) {
    const [x, y, , w] = mat.apply(view, [p[0], p[1], p[2] ?? 0]);
    return w > 0 ? [((x + 1) / 2) * this.width, ((1 - y) / 2) * this.height] : null;
  }

  // Ribbons from polylines [[x, y, z, time, speed], …].
  polylines(lines, top = 1) {
    let count = 0;
    for (const l of lines) count += l.length;
    const at = new Float32Array(6 * count),
      dir = new Float32Array(6 * count),
      data = new Float32Array(8 * count);
    const index = [];
    let v = 0;
    for (const line of lines) {
      const n = line.length;
      const len = [0];
      for (let i = 1; i < n; i++)
        len.push(len[i - 1] + Math.hypot(line[i][0] - line[i - 1][0], line[i][1] - line[i - 1][1], line[i][2] - line[i - 1][2]));
      for (let i = 0; i < n; i++) {
        const a = line[Math.max(0, i - 1)],
          b = line[Math.min(n - 1, i + 1)];
        const d = norm([b[0] - a[0], b[1] - a[1], b[2] - a[2]]);
        const t = len[i] / (len[n - 1] || 1);
        const ends = line.closed ? 1 : Math.min(t, 1 - t) * 4;
        for (const side of [-1, 1]) {
          at.set(line[i].slice(0, 3), 3 * v);
          dir.set(d, 3 * v);
          data.set([side, line[i][3], line[i][4] / top, line[i].length > 4 && top !== 1 ? ends : 1], 4 * v);
          v++;
        }
        if (i < n - 1) index.push(v - 2, v - 1, v, v - 1, v + 1, v);
      }
    }
    return mesh(this.gl, [
      [at, 3],
      [dir, 3],
      [data, 4],
    ], new Uint32Array(index));
  }
  buildLines() {
    if (this.mode === 'space') {
      const s = this.space,
        reach = 1.6 * (s.hi[0] - s.lo[0]);
      return spaceLines(s.grid, s.seeds, reach);
    }
    const f = this.flat,
      size = Math.min(f.hi[0] - f.lo[0], f.hi[1] - f.lo[1]);
    if (this.mode === 'relief') {
      const lift = this.lifter();
      const lines = evenLines(f.grid, [...f.lo, ...f.hi], size / 14);
      for (const l of lines) for (const p of l) p[2] = lift(p[0], p[1]);
      return lines;
    }
    // Follow the zoom: fill the visible part at a constant spacing.
    const box = this.visible();
    if (!box) return [];
    return evenLines(f.grid, box, 17 / this.sheet().k);
  }
  drawLines(view, eye, width, tube = false) {
    const grid = this.mode === 'space' ? this.space.grid : this.flat.grid;
    if (!grid) return;
    const settled = Math.abs(this.goal.zoom - this.cam.zoom) < 0.01;
    if (!this.lineList || (this.linesStale && this.mode === 'flat' && settled)) {
      this.lineMesh?.free();
      this.lineList = this.buildLines();
      this.lineMesh = this.polylines(this.lineList, grid.top);
      this.linesStale = false;
    }
    this.programs.ribbon.use({
      view,
      eye: eye || [0, 0, 1],
      screen: [this.width * this.dpr, this.height * this.dpr],
      width: tube ? width : width * this.dpr,
      clock: this.clock * 0.42,
      period: still.matches ? 0 : this.timescale * 2.3,
      rest: 0.42,
      alpha: 0.9,
      tube,
      tinted: tube,
      paint: [1, 1, 1],
      light,
      lut: this.speedShade(),
    });
    this.lineMesh.draw();
  }
  speedShade() {
    return (this.speedTexture ||= texture(this.gl, { size: [256, 1], data: lut('mist'), linear: true }));
  }
  drawTracers(view, width) {
    const t = this.tracers,
      { gl } = this;
    if (!t) return;
    if (this.trailFor !== t) {
      this.trail?.free();
      this.trail = texture(gl, { size: [t.tail, t.count], format: 'rgba32f', data: t.trail });
      this.trailFor = t;
      this.sparkVao ||= gl.createVertexArray();
      this.sparkBuffer ||= gl.createBuffer();
    } else this.trail.write(t.trail);
    gl.bindVertexArray(this.sparkVao);
    gl.bindBuffer(gl.ARRAY_BUFFER, this.sparkBuffer);
    gl.bufferData(gl.ARRAY_BUFFER, t.fades(this.fades), gl.DYNAMIC_DRAW);
    gl.enableVertexAttribArray(0);
    gl.vertexAttribPointer(0, 1, gl.FLOAT, false, 0, 0);
    gl.vertexAttribDivisor(0, 1);
    this.programs.comet.use({
      trail: this.trail,
      lut: this.speedShade(),
      view,
      screen: [this.width * this.dpr, this.height * this.dpr],
      tail: t.tail,
      head: t.head,
      width: width * this.dpr,
      top: t.grid.top,
      alpha: 0.85,
      tinted: this.mode === 'space',
    });
    gl.drawArraysInstanced(gl.TRIANGLE_STRIP, 0, 2 * t.tail, t.count);
    gl.bindVertexArray(null);
  }

  drawSpace() {
    const { gl, layers, look } = this,
      s = this.space,
      cam = this.camera(),
      pal = this.palette();
    const { lo, hi } = this.color;
    const window = [(lo - s.base) / s.unit, (hi - s.base) / s.unit];
    const duct = s.duct ? [s.duct.y, s.duct.z, s.duct.outer, s.duct.inner || -1] : [0, 0, 0, 0];
    const size = Math.min(s.hi[1] - s.lo[1], s.hi[2] - s.lo[2]);
    const matte = {
      view: cam.view,
      eye: cam.eye,
      stretch: [1, 1, 1],
      light,
      lut: pal,
      range: s.surfaceRange || [0, 1],
      paint: [0.78, 0.79, 0.82],
      glass: 0,
    };
    const outline = {
      view: cam.view,
      eye: cam.eye,
      screen: [this.width * this.dpr, this.height * this.dpr],
      width: 1.1 * this.dpr,
      clock: 0,
      period: 0,
      rest: 1,
      alpha: 0.34,
      tube: 0,
      tinted: 0,
      paint: [0.8, 0.86, 0.95],
      light,
      lut: pal,
    };
    gl.enable(gl.DEPTH_TEST);
    const solids = () => {
      s.mesh?.draw();
      s.core?.draw();
    };
    this.programs.solid.use({ ...matte, tinted: s.mesh && layers.surface && s.surfaceRange ? 1 : 0, lut: this.surfaceShade() });
    s.mesh?.draw();
    this.programs.solid.use({ ...matte, tinted: 0 });
    s.core?.draw();
    if (layers.lines) this.drawLines(cam.view, cam.eye, size * (s.body ? 0.0052 : 0.0075), true);
    const sheets = this.sheets(cam);
    if (sheets.length && s.cloud) {
      // Pushed back a little so boundary lines on a face stay visible.
      gl.enable(gl.POLYGON_OFFSET_FILL);
      gl.polygonOffset(4, 64);
      for (const [corner, right, up, shade] of sheets) {
        this.programs.slice.use({
          cloud: s.cloud,
          lut: pal,
          view: cam.view,
          corner,
          right,
          up,
          low: s.lo,
          high: s.hi,
          window,
          duct,
          bands: layers.contour ? 14 : 0,
          alpha: 1,
          shade,
        });
        gl.bindVertexArray(this.blank);
        gl.drawArrays(gl.TRIANGLE_STRIP, 0, 4);
      }
      gl.disable(gl.POLYGON_OFFSET_FILL);
    }
    this.programs.ribbon.use(outline);
    s.frame.draw();
    if (s.marks) {
      this.programs.ribbon.use({ ...outline, width: 1.6 * this.dpr, alpha: 0.85, paint: [1, 1, 1] });
      s.marks.draw();
    }
    if ((layers.haze || layers.iso) && s.cloud) {
      const depth = this.depthPass(cam, solids);
      gl.disable(gl.DEPTH_TEST);
      this.programs.haze.use({
        cloud: s.cloud,
        lut: pal,
        depth,
        back: cam.back,
        eye: cam.eye,
        light,
        stretch: [0, 4, 8].map((k) => Math.hypot(cam.M[k], cam.M[k + 1], cam.M[k + 2])),
        low: s.lo,
        high: s.hi,
        window,
        duct,
        amount: Math.pow(look.haze * 1.7, 2.2),
        level: (lo - s.base + look.level * (hi - lo)) / s.unit,
        twoSided: this.color.scale === 'split' ? 1 : 0,
        iso: layers.iso ? 1 : 0,
        fog: layers.haze ? 1 : 0,
      });
      gl.bindVertexArray(this.blank);
      gl.drawArrays(gl.TRIANGLES, 0, 3);
      gl.enable(gl.DEPTH_TEST);
    }
    gl.depthMask(false);
    if (layers.tracers) this.drawTracers(cam.view, 1.7);
    if (s.shell) {
      this.programs.solid.use({ ...matte, glass: 1, tinted: 0 });
      s.shell.draw();
    }
    gl.depthMask(true);
    this.project = (p) => this.toScreen(cam.view, p);
    this.pick = (x, y) => this.pickSpace(cam, x, y);
    if (layers.force) this.forceArrow((p) => this.toScreen(cam.view, p), size);
    for (const { text, at } of s.tags || []) {
      const q = this.toScreen(cam.view, at);
      if (q) this.chip(text, q[0], q[1] - 21, 'center');
    }
    this.sizes(cam);
  }
  // Coloured rectangles in the scene: one section, or the outside of a block
  // with the corner nearest to the viewer cut out. [corner, right, up, shade]
  sheets(cam) {
    const { layers, space: s } = this,
      out = [];
    if (layers.slice) out.push([...this.sliceFrame(), 1]);
    if (!layers.block) return out;
    const { cut } = this.look;
    const at = [0, 1, 2].map((k) => s.lo[k] + cut['xyz'[k]] * (s.hi[k] - s.lo[k]));
    const near = [0, 1, 2].map((k) => (cam.eye[k] > (s.lo[k] + s.hi[k]) / 2 ? s.hi[k] : s.lo[k]));
    const far = [0, 1, 2].map((k) => (near[k] === s.hi[k] ? s.lo[k] : s.hi[k]));
    const face = (k, level, i, a, b, j, c, d, shade) => {
      if (a === b || c === d) return;
      const p = [0, 0, 0],
        right = [0, 0, 0],
        up = [0, 0, 0];
      p[k] = level;
      p[i] = a;
      p[j] = c;
      right[i] = b - a;
      up[j] = d - c;
      out.push([p, right, up, shade]);
    };
    for (let k = 0; k < 3; k++) {
      const [i, j] = [0, 1, 2].filter((q) => q !== k);
      // Even light from the camera, slightly different on each direction.
      const shade = [1, 0.86, 0.93][k];
      const seen = near[k] === s.hi[k] ? cam.eye[k] > near[k] : cam.eye[k] < near[k];
      if (seen) {
        face(k, near[k], i, far[i], at[i], j, far[j], near[j], shade);
        face(k, near[k], i, at[i], near[i], j, far[j], at[j], shade);
      }
      face(k, at[k], i, at[i], near[i], j, at[j], near[j], shade * 0.94);
    }
    return out;
  }
  surfaceShade() {
    const signed = this.space.surfaceRange && this.space.surfaceRange[0] < 0 && this.space.surfaceRange[1] > 0;
    const key = signed ? 'split' : 'mist';
    if (this.surfaceKey !== key) {
      this.surfaceTexture?.free();
      this.surfaceTexture = texture(this.gl, { size: [256, 1], data: lut(key), linear: true });
      this.surfaceKey = key;
    }
    return this.surfaceTexture;
  }
  sliceFrame() {
    const { lo, hi } = this.space,
      { axis, at } = this.look.slice;
    const k = 'xyz'.indexOf(axis),
      [i, j] = [0, 1, 2].filter((q) => q !== k);
    const corner = [...lo],
      right = [0, 0, 0],
      up = [0, 0, 0];
    corner[k] = lo[k] + at * (hi[k] - lo[k]);
    right[i] = hi[i] - lo[i];
    up[j] = hi[j] - lo[j];
    return [corner, right, up];
  }
  // Depth of the opaque bodies alone, so the haze stops at them.
  depthPass(cam, solids) {
    const { gl } = this,
      W = gl.drawingBufferWidth,
      H = gl.drawingBufferHeight;
    if (!this.depth || this.depth.size[0] !== W || this.depth.size[1] !== H) {
      this.depth?.free();
      this.depth = texture(gl, { size: [W, H], format: 'depth' });
      this.depthFrame ||= gl.createFramebuffer();
      gl.bindFramebuffer(gl.FRAMEBUFFER, this.depthFrame);
      gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.DEPTH_ATTACHMENT, gl.TEXTURE_2D, this.depth.texture, 0);
    }
    gl.bindFramebuffer(gl.FRAMEBUFFER, this.depthFrame);
    gl.clear(gl.DEPTH_BUFFER_BIT);
    this.programs.depthOnly.use({ view: cam.view });
    solids();
    gl.bindFramebuffer(gl.FRAMEBUFFER, null);
    return this.depth;
  }
  pickSpace(cam, x, y) {
    const s = this.space,
      [a, b] = this.ray(cam.back, x, y),
      d = sub(b, a);
    let best = null,
      near = Infinity;
    for (const [corner, right, up] of s.values ? this.sheets(cam) : []) {
      const k = [0, 1, 2].find((q) => !right[q] && !up[q]);
      if (Math.abs(d[k]) < 1e-12) continue;
      const t = (corner[k] - a[k]) / d[k];
      const p = a.map((v, i) => v + t * d[i]);
      const span = [0, 1, 2].every((q) => {
        const w = right[q] + up[q],
          u = w ? (p[q] - corner[q]) / w : 0;
        return u >= 0 && u <= 1;
      });
      const v = t > 0 && t < 1 && t < near && span ? s.values.at(...p) : null;
      const r = s.duct ? Math.hypot(p[1] - s.duct.y, p[2] - s.duct.z) : 0;
      if (v && (!s.duct || (r < s.duct.outer && r > (s.duct.inner || 0)))) {
        near = t;
        best = { at: p, value: v[0], interpolated: true };
        const u = s.grid.at(...p);
        if (u) best.vector = [...u];
      }
    }
    if (s.body) {
      const { xyz, tri, pressure } = s.body;
      for (let q = 0; q < tri.length; q += 3) {
        const p = [0, 1, 2].map((c) => [0, 1, 2].map((e) => xyz[3 * tri[q + c] + e]));
        const e1 = sub(p[1], p[0]),
          e2 = sub(p[2], p[0]),
          h = cross(d, e2),
          det = dot(e1, h);
        if (Math.abs(det) < 1e-18) continue;
        const o = sub(a, p[0]),
          u = dot(o, h) / det;
        if (u < 0 || u > 1) continue;
        const g = cross(o, e1),
          v = dot(d, g) / det;
        if (v < 0 || u + v > 1) continue;
        const t = dot(e2, g) / det;
        if (t > 0 && t < near) {
          near = t;
          best = {
            at: a.map((z, i) => z + t * d[i]),
            surface: true,
            value:
              (1 - u - v) * pressure[tri[q]] + u * pressure[tri[q + 1]] + v * pressure[tri[q + 2]],
          };
        }
      }
    }
    return best;
  }

  drawTank() {
    const { gl } = this,
      t = this.tank,
      cam = this.camera();
    const { blend, place, pole } = this.tankFrame();
    gl.enable(gl.DEPTH_TEST);
    this.programs.tank.use({
      film: t.film,
      level: t.level,
      blend,
      top: t.top,
      absorb: 5 / t.box[0],
      clock: this.clock,
      tiles: 16,
      size: t.box,
      eye: cam.eye,
      light: norm([0.35, 0.85, 0.32]),
      back: cam.back,
      view: cam.view,
      place,
      pole,
      radii: t.radii || [1, 1],
      count: t.tracks?.count || 0,
    });
    gl.bindVertexArray(this.blank);
    gl.drawArrays(gl.TRIANGLES, 0, 3);
    this.programs.ribbon.use({
      view: cam.view,
      eye: cam.eye,
      screen: [this.width * this.dpr, this.height * this.dpr],
      width: 1.2 * this.dpr,
      clock: 0,
      period: 0,
      rest: 1,
      alpha: 0.42,
      tube: 0,
      tinted: 0,
      paint: [0.82, 0.92, 1],
      light,
      lut: this.palette(),
    });
    t.frame.draw();
    this.project = (p) => this.toScreen(cam.view, p);
    this.pick = null;
    this.sizes(cam);
  }

  // ---- marks on the 2D canvas --------------------------------------------
  annotate(s) {
    const { c, flat: f } = this;
    if (f.solids.length) {
      for (const loop of f.solids) {
        c.beginPath();
        let ax = Infinity,
          bx = -Infinity,
          ay = Infinity,
          by = -Infinity;
        loop.forEach((p, i) => {
          const [x, y] = s.to(...p);
          ax = Math.min(ax, x);
          bx = Math.max(bx, x);
          ay = Math.min(ay, y);
          by = Math.max(by, y);
          i ? c.lineTo(x, y) : c.moveTo(x, y);
        });
        c.closePath();
        const r = Math.max(bx - ax, by - ay);
        const g = c.createRadialGradient(ax + r * 0.34, ay + (by - ay) * 0.2, r * 0.03, ax + r * 0.5, (ay + by) / 2, r * 0.95);
        g.addColorStop(0, '#f1f1f3');
        g.addColorStop(0.5, '#b9bac1');
        g.addColorStop(1, '#6d6f78');
        c.fillStyle = f.angle ? '#26272b' : g;
        c.fill();
      }
    }
    if (this.layers.mesh && f.edges) {
      c.beginPath();
      for (let k = 0; k < f.edges.length; k += 4) {
        c.moveTo(...s.to(f.edges[k], f.edges[k + 1]));
        c.lineTo(...s.to(f.edges[k + 2], f.edges[k + 3]));
      }
      c.lineWidth = 0.6;
      c.strokeStyle = 'rgba(255,255,255,.34)';
      c.stroke();
    }
    if (this.layers.force) this.forceArrow((p) => s.to(p[0], p[1]), f.hi[1] - f.lo[1]);
    if (!this.bare) {
      this.axes(s);
      for (const [text, at, side] of this.notes || []) this.chip(text, ...s.to(...at), side);
    }
    this.hooks.marks?.(c, s);
  }
  // An arrow whose direction is the computed force. Its length is fixed.
  forceArrow(to, size) {
    const f = this.force;
    if (!f) return;
    const l = Math.hypot(...f.vector);
    if (!(l > 0)) return;
    const a = to(f.at),
      b = to(f.at.map((v, i) => v + (f.vector[i] / l) * size * 0.34));
    if (!a || !b) return;
    const dx = b[0] - a[0],
      dy = b[1] - a[1],
      n = Math.hypot(dx, dy);
    if (n < 12) return;
    const { c } = this,
      u = dx / n,
      v = dy / n;
    c.save();
    c.lineCap = 'round';
    c.shadowColor = 'rgba(0,0,0,.5)';
    c.shadowBlur = 6;
    c.strokeStyle = c.fillStyle = '#ffffff';
    c.lineWidth = 3;
    c.beginPath();
    c.moveTo(a[0], a[1]);
    c.lineTo(b[0] - u * 9, b[1] - v * 9);
    c.stroke();
    c.beginPath();
    c.moveTo(b[0], b[1]);
    c.lineTo(b[0] - u * 13 - v * 6, b[1] - v * 13 + u * 6);
    c.lineTo(b[0] - u * 13 + v * 6, b[1] - v * 13 - u * 6);
    c.fill();
    c.restore();
    if (f.label) this.chip(f.label, b[0] + u * 10 + (u >= 0 ? 0 : -1), b[1] + v * 10, u >= -0.2 ? 'left' : 'right');
  }
  chip(text, x, y, align = 'left') {
    if (this.quiet) return; // small pictures carry no text
    const { c } = this;
    c.save();
    c.font = '600 15px -apple-system, "Hiragino Sans", system-ui, sans-serif';
    const w = c.measureText(text).width + 24;
    let l = align === 'left' ? x : align === 'right' ? x - w : x - w / 2;
    l = clamp(l, 6, this.width - w - 6);
    const t = clamp(y - 15, 6, this.height - 36);
    c.fillStyle = 'rgba(14,14,16,.84)';
    c.beginPath();
    c.roundRect(l, t, w, 30, 15);
    c.fill();
    c.fillStyle = '#fff';
    c.textAlign = 'left';
    c.textBaseline = 'middle';
    c.fillText(text, l + 12, t + 15.5);
    c.restore();
  }
  axes(s) {
    const { c, flat: f } = this;
    const unit = f.unit ?? 'm';
    c.save();
    c.font = '14px -apple-system, "Hiragino Sans", system-ui, sans-serif';
    c.fillStyle = 'rgba(238,238,243,.82)';
    c.strokeStyle = 'rgba(235,235,240,.4)';
    c.lineWidth = 1;
    const pad = this.pads;
    const run = (axis) => {
      const lo = f.lo[axis],
        hi = f.hi[axis],
        px = (hi - lo) * s.k;
      const step = nice((hi - lo) / Math.max(1.2, px / (axis ? 54 : 112)));
      const digits = Math.max(0, -Math.floor(Math.log10(step) + 1e-9));
      c.beginPath();
      for (let k = Math.ceil(lo / step - 1e-6); k * step <= hi + step * 1e-6; k++) {
        const v = k * step;
        const p = axis ? s.to(f.lo[0], v) : s.to(v, f.lo[1]);
        const n = axis ? [-Math.cos(f.angle), Math.sin(f.angle)] : [Math.sin(f.angle), Math.cos(f.angle)];
        if (!f.angle) {
          if (axis) p[0] = clamp(p[0], pad.l, this.width - pad.r);
          else p[1] = clamp(p[1], pad.t, this.height - pad.b);
          if (axis ? p[1] < pad.t - 2 || p[1] > this.height - pad.b + 2 : p[0] < pad.l - 2 || p[0] > this.width - pad.r + 2)
            continue;
        }
        c.moveTo(p[0] + n[0] * 3, p[1] + n[1] * 3);
        c.lineTo(p[0] + n[0] * 7, p[1] + n[1] * 7);
        c.textAlign = axis ? 'right' : 'center';
        c.textBaseline = axis ? 'middle' : 'top';
        const label = digits > 5 || Math.abs(v) >= 1e5 ? fmt(v, 3) : v.toFixed(digits);
        const last = !axis && (k + 1) * step > hi + step * 1e-6;
        c.fillText(label + (last && unit ? ' ' + unit : ''), p[0] + n[0] * 11, p[1] + n[1] * 10);
      }
      c.stroke();
    };
    run(0);
    run(1);
    c.restore();
  }
  // Direction mark and overall sizes for the perspective views.
  sizes(cam) {
    if (this.bare) return;
    const { c } = this,
      [lo, hi] = this.bounds();
    const x = this.width - 54,
      y = this.height - 122;
    const o = mat.apply(cam.view, lo.map((v, i) => (v + hi[i]) / 2));
    c.save();
    c.font = '600 14px -apple-system, system-ui, sans-serif';
    c.textAlign = 'center';
    c.textBaseline = 'middle';
    c.lineWidth = 2;
    c.lineCap = 'round';
    const size = Math.max(...hi.map((v, i) => v - lo[i])) * 0.05;
    const names = this.mode === 'relief' ? ['x', 'y', ''] : ['x', 'y', 'z'];
    names.forEach((name, i) => {
      if (!name) return;
      const p = lo.map((v, k) => (v + hi[k]) / 2 + (k === i ? size : 0));
      const q = mat.apply(cam.view, p);
      const dx = ((q[0] - o[0]) * this.width) / 2,
        dy = (-(q[1] - o[1]) * this.height) / 2;
      const k = 27 / Math.max(1e-6, Math.max(...names.map((_, j) => {
        const r = mat.apply(cam.view, lo.map((v, m) => (v + hi[m]) / 2 + (m === j ? size : 0)));
        return Math.hypot(((r[0] - o[0]) * this.width) / 2, ((r[1] - o[1]) * this.height) / 2);
      })));
      c.strokeStyle = 'rgba(235,235,240,.5)';
      c.beginPath();
      c.moveTo(x, y);
      c.lineTo(x + dx * k, y + dy * k);
      c.stroke();
      c.fillStyle = 'rgba(240,240,245,.95)';
      c.fillText(name, x + dx * k * 1.44, y + dy * k * 1.44);
    });
    c.restore();
    this.hooks.marks?.(c, null);
  }

  // ---- pictures ----------------------------------------------------------
  paint(w, h, d, bare, { backdrop = '#0b0b0d', cover = null, quiet = false } = {}) {
    const keep = [this.canvas.width, this.canvas.height];
    this.bare = bare;
    this.cover = cover;
    this.quiet = quiet;
    this.fitted = null;
    this.linesStale = true;
    this.draw({ w, h, d });
    const out = document.createElement('canvas');
    out.width = Math.round(w * d);
    out.height = Math.round(h * d);
    const c = out.getContext('2d');
    c.fillStyle = backdrop;
    c.fillRect(0, 0, out.width, out.height);
    c.drawImage(this.canvas, 0, 0, out.width, out.height);
    c.drawImage(this.over, 0, 0, out.width, out.height);
    this.bare = false;
    this.cover = null;
    this.quiet = false;
    this.fitted = null;
    this.linesStale = true;
    [this.canvas.width, this.canvas.height] = keep;
    this.touch();
    return out;
  }
}

export function nice(x) {
  const p = 10 ** Math.floor(Math.log10(x)),
    f = x / p;
  return (f < 1.5 ? 1 : f < 3.5 ? 2 : f < 7.5 ? 5 : 10) * p;
}

// Ear clipping for one simple counter-clockwise outline.
function triangulate(line) {
  const p = line.slice(),
    out = [];
  if (Math.hypot(p[0][0] - p.at(-1)[0], p[0][1] - p.at(-1)[1]) < 1e-12) p.pop();
  const turn = (a, b, c) => (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0]);
  let guard = p.length * p.length;
  while (p.length > 3 && guard-- > 0) {
    let cutOne = false;
    for (let i = 0; i < p.length; i++) {
      const a = p[(i + p.length - 1) % p.length],
        b = p[i],
        c = p[(i + 1) % p.length];
      if (turn(a, b, c) <= 0) continue;
      if (p.some((q) => q !== a && q !== b && q !== c && turn(a, b, q) >= 0 && turn(b, c, q) >= 0 && turn(c, a, q) >= 0))
        continue;
      out.push([a, b, c]);
      p.splice(i, 1);
      cutOne = true;
      break;
    }
    if (!cutOne) break;
  }
  if (p.length === 3) out.push(p);
  return out;
}

// Starting points for 3D streamlines: dense near a body, spread elsewhere.
export function seedPoints({ lo, hi, body, duct }) {
  const seeds = [];
  if (duct) {
    const r0 = duct.inner || 0,
      x = lo[0] + 0.02 * (hi[0] - lo[0]);
    for (const [r, n] of [
      [0.12, 5],
      [0.36, 9],
      [0.62, 13],
      [0.86, 17],
    ])
      for (let i = 0; i < n; i++) {
        const a = (2 * Math.PI * (i + r * 3)) / n,
          q = r0 + r * (duct.outer - r0);
        seeds.push([x, duct.y + q * Math.cos(a), duct.z + q * Math.sin(a)]);
      }
    return seeds;
  }
  if (!body) {
    const x = lo[0] + 0.02 * (hi[0] - lo[0]);
    for (let j = 0; j < 6; j++)
      for (let k = 0; k < 6; k++)
        seeds.push([x, lo[1] + ((j + 0.5) / 6) * (hi[1] - lo[1]), lo[2] + ((k + 0.5) / 6) * (hi[2] - lo[2])]);
    return seeds;
  }
  const a = [Infinity, Infinity, Infinity],
    b = [-Infinity, -Infinity, -Infinity];
  body.xyz.forEach((v, i) => {
    a[i % 3] = Math.min(a[i % 3], v);
    b[i % 3] = Math.max(b[i % 3], v);
  });
  const c = a.map((v, i) => (v + b[i]) / 2),
    s = Math.max(...b.map((v, i) => v - a[i]));
  // Two crossing sheets through the body, closer together near it, so the
  // body itself stays in sight. A few more start in the wake.
  const x = lo[0] + 0.01 * (hi[0] - lo[0]);
  for (const k of [1, 2])
    for (let i = -8; i <= 8; i++) {
      const p = [x, c[1], c[2]],
        t = i / 8;
      if (k === 1 && !i) continue;
      const room = t < 0 ? c[k] - lo[k] : hi[k] - c[k];
      p[k] = c[k] + Math.sign(t) * room * 0.94 * Math.abs(t) ** 1.35;
      seeds.push(p);
    }
  for (let i = 1; i <= 10; i++)
    seeds.push([
      b[0] + (0.08 + 0.4 * halton(i, 2)) * s,
      c[1] + (halton(i, 3) - 0.5) * (b[1] - a[1]) * 0.9,
      c[2] + (halton(i, 5) - 0.5) * (b[2] - a[2]) * 0.9,
    ]);
  return seeds;
}
export { loops, cut, area };
