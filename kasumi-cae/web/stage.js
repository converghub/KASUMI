// The drawing surface: a WebGL canvas for fields and a 2D canvas above it
// for axes, bodies and marks. All positions are in the saved units.
import { program, texture, mesh, mat, sub, cross, norm, dot } from './gl.js';
import * as glsl from './shaders.js';
import { Grid, Tracers, evenLines, spaceLines, eddyLines, upstream, follow, tubes, dilate, loops, cut, area, halton } from './flow.js';
import { lut } from './colors.js';
import { Cinema } from './cinema.js';
import { clamp, fmt } from './util.js';

const FOV = 0.5;
// Paths of one thread of smoke: rings along it, points around it, layers.
const WEAVE = { around: 32, shells: 5 };
// Dye of the air that circles behind a body, in linear light.
export const DYE = [0.84, 0.13, 0.36];
const still = matchMedia('(prefers-reduced-motion: reduce)');
const light = norm([0.42, 0.82, 0.5]);
export const angles = {
  tilt: [-0.62, 0.42],
  front: [0, 0.02],
  side: [-Math.PI / 2, 0.02],
  top: [0, 1.5],
};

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
      for (const [k, v] of Object.entries(glsl)) if (Array.isArray(v)) this.programs[k] = program(gl, ...v, k);
      this.blank = gl.createVertexArray();
      this.cinema = new Cinema(gl);
    }
    this.layers = {
      smoke: false,
      tracers: true,
      lines: false,
      contour: false,
      mesh: false,
      slice: true,
      haze: false,
      iso: false,
      surface: true,
      force: true,
      ties: true,
      lid: false,
      silk: true,
    };
    this.look = { density: 1, speed: 1, level: 0.6, haze: 0.5, slice: { axis: 'z', at: 0.5 } };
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
    this.guide?.stop(true);
    for (const t of this.owned || []) t.free();
    this.owned = [];
    for (const k of ['frame', 'marks']) this.space?.[k]?.free();
    if (this.space) this.dropSmoke();
    this.mode = 'none';
    this.flat = this.space = this.tank = this.lane = this.stack = this.tracers = this.lineMesh = this.pick = null;
    this.lineList = null;
    this.marks = [];
    this.zero = 0; // where the shown unit starts
    this.say = (v) => fmt(v, 3);
    this.cinema?.free();
    if (this.cinema) this.cinema.burst = 1;
    this.most = undefined;
    this.quality = this.best = 1;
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
    // Another field of the same run goes on from the same moment.
    if (extra.reel && keep?.reel) for (const k of ['now', 'playing', 'rate', 'loop', 'paths']) extra.reel[k] = keep.reel[k];
    f.version = (f.version || 0) + 1;
    if (f.field && f.w === w && f.h === h) f.field.write(pack);
    else f.field = this.own(texture(gl, { size: [w, h], format: 'rg32f', data: pack }));
    const dx = (x[w - 1] - x[0]) / (w - 1),
      dy = (y[h - 1] - y[0]) / (h - 1);
    Object.assign(f, { arr, w, h, dx, dy, angle: 0, disc: null, crop: null, solids: [], ...extra });
    f.lo = [x[0], y[0]];
    f.hi = [x[w - 1], y[h - 1]];
    f.values = new Grid([x, y], [filled]);
    f.wind?.free();
    f.wind = null;
    if (f.reel) f.reel.drawn = null;
    if (velocity) {
      f.grid = new Grid([x, y], velocity);
      this.tracers = this.lineList = null;
    } else f.grid = this.tracers = this.lineList = null;
    if (this.mode !== 'flat' && this.mode !== 'relief') {
      this.mode = extra.mode || 'flat';
      this.home();
    }
    this.touch();
  }
  // Values and velocity of the plane at the shown time.
  roll() {
    const f = this.flat,
      r = f.reel;
    if (!r || r.drawn === r.now) return;
    const { film } = r,
      { values, velocity } = f.arr,
      n = f.w * f.h,
      pack = (r.pack ||= new Float32Array(2 * n).fill(1));
    film.mix(r.field, r.now, values);
    if (r.tint) values.set(r.tint({ ...f.arr, values: values.slice() }).values);
    ['ux', 'uy'].forEach((k, i) => film.mix(k, r.now, velocity[i]));
    for (let i = 0; i < n; i++) pack[2 * i] = values[i];
    f.field.write(pack);
    f.values.channels[0] = values;
    f.version++;
    f.windy = false;
    r.drawn = r.now;
  }
  // The velocity as a texture, for the streaks.
  breeze() {
    const f = this.flat;
    if (!f.grid) return null;
    if (f.wind && f.windy !== false) return f.wind;
    const [u, v] = f.grid.channels,
      top = f.grid.top || 1,
      pack = (f.windPack ||= new Float32Array(2 * f.w * f.h));
    for (let i = 0; i < u.length; i++) {
      pack[2 * i] = u[i] === u[i] ? u[i] / top : 0;
      pack[2 * i + 1] = v[i] === v[i] ? v[i] / top : 0;
    }
    if (f.wind) f.wind.write(pack);
    else f.wind = this.own(texture(this.gl, { size: [f.w, f.h], format: 'rg16f', data: pack, linear: true }));
    f.windy = true;
    return f.wind;
  }
  get dots() {
    if (!this.dotMap) {
      const n = 256,
        data = new Uint8Array(4 * n * n);
      for (let i = 0; i < n * n; i++) data.fill(255 * Math.random(), 4 * i, 4 * i + 4);
      this.dotMap = texture(this.gl, { size: [n, n], data, linear: true, repeat: true });
    }
    return this.dotMap;
  }
  // Lines that the gas carries with it.
  drawNet(view, raised) {
    const { gl, flat: f } = this,
      { film, now } = f.reel,
      net = film.net(),
      [a, b, blend] = film.around(now);
    f.reel.paths ||= this.own(texture(gl, { size: [net.points, net.count * net.times], format: 'rg32f', data: net.place }));
    this.programs.net.use({
      paths: f.reel.paths,
      bed: raised ? this.cinema.targets.bed.map : f.reel.paths,
      raised,
      view,
      box: [...f.lo, f.hi[0] - f.lo[0], f.hi[1] - f.lo[1]],
      screen: [this.width * this.dpr, this.height * this.dpr],
      points: net.points,
      rowA: a * net.count,
      rowB: b * net.count,
      blend,
      width: 1.15 * this.dpr,
      alpha: raised ? 0.46 : 0.42,
    });
    gl.bindVertexArray(this.blank);
    gl.drawArraysInstanced(gl.TRIANGLE_STRIP, 0, 2 * net.points, net.count);
  }

  // Whole fields of a three-dimensional case.
  // `plane` marks a flow that is the same at every depth.
  // `front` is the line of a shock in such a flow, above a wedge.
  setSpace({ axes, velocity, body, duct, plane, front, seeds }) {
    this.clear();
    const s = (this.space = { body, duct, plane, front });
    s.axes = axes;
    s.lo = axes.map((a) => a[0]);
    s.hi = axes.map((a) => a[a.length - 1]);
    s.n = axes.map((a) => a.length);
    s.grid = new Grid(axes, velocity);
    s.flow = { lo: s.lo, hi: s.hi, n: s.n, grid: s.grid };
    this.dropSmoke();
    s.eddies = null;
    s.frame = this.polylines(this.edges(s));
    if (front) s.marks = this.polylines([s.lo[2], s.hi[2]].map((z) => front.map(([x, y]) => [x, y, z, 0, 0])));
    s.seeds = seeds;
    if (body) s.mesh = this.own(this.facets(body));
    if (body && !duct) {
      s.focus = this.around(body);
      const [a, b] = extent(body.xyz),
        size = Math.max(b[1] - a[1], b[2] - a[2]),
        mid = a.map((v, i) => (v + b[i]) / 2);
      s.bend = { size, at: [b[0] + 0.45 * size, mid[1], mid[2]], by: [1.1 * size, 0.55 * size, 0.55 * size] };
      if (plane) {
        const thick = b[1] - a[1];
        s.bend = { size: thick, at: [b[0] + 0.8 * thick, mid[1], mid[2]], by: [1.6 * thick, 1.1 * thick, 1e3 * thick] };
      }
      if (front) {
        // The flow has detail everywhere, so its map is even.
        const all = s.hi[0] - s.lo[0];
        s.bend = { size: 0.3 * all, at: mid, by: [1e3 * all, 1e3 * all, 1e3 * all] };
        s.wave = this.own(this.curtain(front, s.lo[2], s.hi[2]));
      }
    }
    if (duct) s.shell = this.own(this.shell(s.lo[0], s.hi[0], duct, duct.outer));
    if (duct?.inner) s.core = this.own(this.shell(s.lo[0], s.hi[0], duct, duct.inner));
    this.mode = 'space';
    this.home();
    this.touch();
  }
  // A line drawn out along the depth.
  curtain(line, z0, z1) {
    const at = [],
      normal = [];
    for (let i = 1; i < line.length; i++) {
      const [a, b] = [line[i - 1], line[i]],
        n = norm([a[1] - b[1], b[0] - a[0], 0]);
      for (const [p, z] of [
        [a, z0],
        [b, z0],
        [b, z1],
        [a, z0],
        [b, z1],
        [a, z1],
      ]) {
        at.push(p[0], p[1], z);
        normal.push(...n);
      }
    }
    return mesh(this.gl, [
      [new Float32Array(at), 3],
      [new Float32Array(normal), 3],
      [new Float32Array(at.length / 3), 1],
    ]);
  }
  // The body, some room before it and more behind it, where the flow has
  // something to show.
  around(body) {
    if (this.space.front) return [this.space.lo, this.space.hi];
    const { lo, hi } = this.space,
      [a, b] = extent(body.xyz),
      size = Math.max(...b.map((v, i) => v - a[i])),
      room = this.space.plane
        ? [
            [0.5, 1.1],
            [0.36, 0.36],
            [0, 0],
          ]
        : [
            [1.55, 2.9],
            [0.72, 0.72],
            [0.72, 0.72],
          ];
    const [p, q] = [a.map((v, i) => Math.max(lo[i], v - room[i][0] * size)), b.map((v, i) => Math.min(hi[i], v + room[i][1] * size))];
    // The walls of a narrow channel belong to the picture.
    if (this.space.plane && hi[1] - lo[1] < 6 * (b[1] - a[1])) [p[1], q[1]] = [lo[1], hi[1]];
    return [p, q];
  }
  // A finer flow around the body follows later, and the smoke waits for it.
  setAir(promise) {
    const s = this.space;
    s.waiting = promise
      .catch(() => null)
      .then((air) => {
        s.waiting = null;
        if (!air || this.space !== s) return;
        const { axes, velocity, fluid } = air;
        s.flow = { lo: axes.map((a) => a[0]), hi: axes.map((a) => a.at(-1)), n: axes.map((a) => a.length), grid: new Grid(axes, velocity), fluid };
        s.grid.inner = s.flow.grid;
        this.dropSmoke();
        s.eddies = this.eddies();
        this.lineList = null;
        s.rounds = {};
        for (const k of ['upright', 'flat']) if (s.eddies[k].length) s.rounds[k] = this.polylines(s.eddies[k], s.flow.grid.top);
        this.touch();
      });
    return s.waiting;
  }
  // Everything that was derived from the flow for its smoke.
  dropSmoke() {
    const s = this.space;
    s.air?.free();
    for (const t of Object.values(s.threads || {})) t.paths?.free();
    for (const t of Object.values(s.rounds || {})) t.free();
    s.air = s.born = s.threads = s.rounds = s.eddyMiddle = null;
  }
  // Closed paths of air that circles behind the body. Slow flow has none.
  eddies() {
    if (this.space.front) return { upright: [], flat: [] };
    const { flow, body, bend, plane } = this.space,
      [a, b] = extent(body.xyz),
      { size } = bend,
      middle = a.map((v, i) => (v + b[i]) / 2);
    if (plane) middle[2] = b[2];
    return eddyLines(flow.grid, {
      lo: [b[0] - 0.25 * size, a[1], a[2]],
      hi: [b[0] + (plane ? 3.2 : 1.6) * size, b[1], b[2]],
      middle,
      size,
      fluid: flow.fluid,
      planes: plane ? [2] : [2, 1],
    });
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
  // Water: movie holds the stored times and tracks the floats.
  setTank(tank) {
    if (!this.tank) {
      this.clear();
      this.mode = 'tank';
      this.tank = { ...tank, now: tank.time.at(-1), pair: null };
      tank.movie.onload = () => this.touch();
      this.home();
    } else Object.assign(this.tank, tank);
    this.touch();
  }
  // Waves along one direction run through a thing on the table: a glass tube,
  // or a slab of gas, liquid and solid. Behind it stands the graph. Lengths are
  // parts of the drawn length.
  setLane({ film, ...more }) {
    if (!this.lane) {
      this.clear();
      this.mode = 'lane';
      const r = 0.05,
        // The slab keeps its depth. Nothing changes along its height, and
        // along the width of a tube, so those are free.
        slab = film.solid ? [0.16, clamp(2 / (film.hi - film.lo), 0.2, 0.6), 0] : [2.5 * r, 2.5 * r, r],
        [w, h] = film.size;
      this.lane = {
        film,
        time: film.time,
        now: film.time[0],
        playing: false,
        slab,
        board: [slab[0] + 0.012, slab[0] + 0.4, -0.004],
        map: this.own(texture(this.gl, { size: [w, h], format: 'rg16f', linear: true })),
        pack: new Float32Array(2 * w * h),
      };
      Object.assign(this.lane, more);
      this.home();
    } else Object.assign(this.lane, more);
    this.lane.drawn = null;
    this.touch();
  }
  // A shock that crosses four layers at once.
  setStack({ film, ...more }) {
    if (!this.stack) {
      this.clear();
      this.mode = 'stack';
      const long = film.hi - film.lo,
        slab = [(film.thick[1] - film.thick[0]) / long, (film.near - film.far) / long];
      this.stack = {
        film,
        long,
        time: film.time,
        now: film.time[0],
        playing: false,
        slab,
        board: [slab[0] + 0.012, slab[0] + 0.34, -0.004],
        map: this.own(texture(this.gl, { size: film.size, format: 'rgba16f', linear: true })),
        pack: new Float32Array(4 * film.size[0] * film.size[1]),
      };
      Object.assign(this.stack, more);
      this.home();
    } else Object.assign(this.stack, more);
    this.stack.drawn = null;
    this.touch();
  }
  // Whatever plays: the water, a wave, a plane with times.
  get reel() {
    return { tank: this.tank, lane: this.lane, stack: this.stack }[this.mode] || this.flat?.reel;
  }
  // What the tank holds now, or a moment ago while the next times load.
  moment() {
    const t = this.tank,
      { time, movie, box } = t,
      next = movie.around(t.now);
    if (next.every((k) => movie.has(k))) t.pair = next;
    else movie.want(t.now);
    if (!t.pair) return null;
    const [a, b] = t.pair,
      now = clamp(t.now, time[a], time[b]),
      blend = b > a ? (now - time[a]) / (time[b] - time[a]) : 0;
    const high = Math.max(...t.pair.map((k) => movie.frames.get(k)?.top ?? t.high ?? 1));
    t.high = high;
    const place = new Float32Array(24),
      pole = new Float32Array(24);
    if (t.tracks) {
      const { count, times, values } = t.tracks;
      let s = 0,
        e = times.length - 1;
      while (e - s > 1) {
        const m = (s + e) >> 1;
        if (times[m] <= now) s = m;
        else e = m;
      }
      const w = clamp((now - times[s]) / (times[e] - times[s] || 1), 0, 1);
      for (let i = 0; i < count; i++) {
        const at = (k, c) => values[6 * (k * count + i) + c];
        const axis = norm([3, 4, 5].map((c) => (1 - w) * at(s, c) + w * at(e, c)));
        for (let c = 0; c < 3; c++) {
          place[3 * i + c] = (1 - w) * at(s, c) + w * at(e, c);
          pole[3 * i + c] = axis[c];
        }
      }
    }
    return { a, b, blend, place, pole, count: t.tracks?.count || 0, top: box[1] * Math.min(1, high + 3 / t.size[2]) };
  }

  // ---- camera ------------------------------------------------------------
  home(name = 'tilt') {
    let [yaw, pitch] = this.mode === 'relief' && name === 'tilt' ? [-0.42, 0.62] : angles[name];
    if (this.mode === 'tank' && name === 'tilt') yaw = this.tank?.yaw ?? yaw;
    if (this.mode === 'stack' && name === 'tilt') [yaw, pitch] = [-0.56, 0.36];
    if (this.mode === 'lane' && name === 'tilt') [yaw, pitch] = this.lane.film.solid ? [-0.22, 0.4] : [-0.2, 0.24];
    if (this.mode === 'space' && this.space.focus && name === 'tilt') [yaw, pitch] = this.space.plane ? [-0.44, 0.2] : [-0.5, 0.27];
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
  // Two figures side by side frame boxes of one size, so that a body that is
  // twice as large looks twice as large.
  // Two compared scenes share one scale, unless one would be a speck in it.
  get alike() {
    if (!this.twin || this.twin.mode !== this.mode) return false;
    if (this.mode === 'flat') return Math.abs(this.sheet().k / this.twin.sheet().k - 1) < 0.02;
    if (!this.lit) return false;
    const [a, b] = [this, this.twin].map((s) => {
      const [lo, hi] = s.frame();
      return Math.hypot(...hi.map((v, i) => v - lo[i]));
    });
    return Math.max(a, b) < 4 * Math.min(a, b);
  }
  bounds() {
    const [lo, hi] = this.frame(),
      twin = this.alike && this.twin.frame();
    if (!twin) return [lo, hi];
    const more = lo.map((v, i) => Math.max(0, twin[1][i] - twin[0][i] - hi[i] + v) / 2);
    return [lo.map((v, i) => v - more[i]), hi.map((v, i) => v + more[i])];
  }
  frame() {
    if (this.mode === 'tank') return [[0, 0, 0], this.tank.box];
    if (this.mode === 'lane' || this.mode === 'stack') {
      const { slab, board } = this[this.mode];
      return [[-0.03, 0, board[2]], [1.03, board[1] + 0.06, slab[1]]];
    }
    if (this.mode === 'space') return this.space.focus || [this.space.lo, this.space.hi];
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
    return new Float32Array([k, 0, 0, 0, 0, k, 0, 0, 0, 0, k, 0, -c[0] * k, -c[1] * k, -c[2] * k, 1]);
  }
  // Distance from the middle of the view to the farthest corner of the scene.
  reach() {
    const s = this.mode === 'space' && this.space;
    if (!s?.focus) return 1.6;
    const [a, b] = this.bounds(),
      far = s.lo.map((v, i) => Math.max((a[i] + b[i]) / 2 - v, s.hi[i] - (a[i] + b[i]) / 2));
    return (2.4 * Math.hypot(...far)) / Math.hypot(...b.map((v, i) => v - a[i]));
  }
  camera() {
    const w = this.width,
      h = this.height,
      { yaw, pitch, zoom, px, py } = this.cam;
    const M = this.model(),
      reach = this.reach();
    const dir = [Math.sin(yaw) * Math.cos(pitch), Math.sin(pitch), Math.cos(yaw) * Math.cos(pitch)];
    const at = (dist) => {
      const eye = dir.map((v) => v * dist);
      const V = mat.look(eye, [0, 0, 0], [0, 1, 0]);
      V[12] += (px + (this.slide || 0)) * dist;
      V[13] += (py + (this.raise || 0)) * dist;
      const P = mat.perspective(FOV, w / h, Math.max(0.01, dist - reach), dist + reach);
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
        free = top ? (0.97 * (h - top - low)) / h : 0.84,
        wide = this.mode === 'relief' && !this.bare ? 1.9 - 200 / w : 1.88;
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
        // Half of the width and height that the corners take, and the middle.
        const all = [];
        for (let q = 0; q < 8; q++) all.push(mat.apply(T, [q & 1 ? hi[0] : lo[0], q & 2 ? hi[1] : lo[1], q & 4 ? hi[2] : lo[2]]));
        const span = (i) => [Math.min(...all.map((c) => c[i])), Math.max(...all.map((c) => c[i]))];
        const [x, y] = [span(0), span(1)],
          ok = all.every((c) => c[3] > 0) && x[1] - x[0] < wide && y[1] - y[0] < 2 * free;
        if (ok) {
          b = m;
          this.raise = ((low - top) / h - (y[0] + y[1]) / 2) * Math.tan(FOV / 2);
          this.slide = (-(x[0] + x[1]) / 2) * Math.tan(FOV / 2) * (w / h);
        } else a = m;
      }
      this.fitted = { w, h, dist: b };
    }
    // The second figure has more room, but keeps the scale of the first.
    const dist = Math.max(this.fitted.dist, (this.slim && this.alike && this.twin.fitted?.dist) || 0);
    const { V, P, eye } = at(dist / zoom);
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
      this.guide?.stop(true);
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

  // Shifts of the camera that bring a point to the middle of the picture, a
  // little above the sentence of a guided look.
  aim(point, { yaw, pitch, zoom }) {
    const dir = [Math.sin(yaw) * Math.cos(pitch), Math.sin(pitch), Math.cos(yaw) * Math.cos(pitch)],
      at = mat.apply(this.model(), point).slice(0, 3),
      dot = (a, b) => a.reduce((sum, v, i) => sum + v * b[i], 0),
      right = [Math.cos(yaw), 0, -Math.sin(yaw)],
      up = [-Math.sin(yaw) * Math.sin(pitch), Math.cos(pitch), -Math.cos(yaw) * Math.sin(pitch)],
      { dist } = this.fitted || {};
    if (!dist) return {};
    const wide = dist / zoom - dot(dir, at);
    return {
      px: (-dot(right, at) * zoom) / dist - (this.slide || 0),
      py: (-dot(up, at) * zoom) / dist - (this.raise || 0) + (0.09 * Math.tan(FOV / 2) * wide * zoom) / dist,
    };
  }

  // Take a goal of the camera back until the height of the scene fits between
  // the names above it and the sentence of a guided look below it.
  within(goal, top = 50, foot = 104) {
    const kept = this.cam,
      [lo, hi] = this.bounds(),
      room = this.height - top - foot;
    for (let k = 0; k < 14; k++) {
      this.cam = { ...kept, ...goal };
      const { view } = this.camera(),
        rows = [];
      for (let q = 0; q < 8; q++) {
        const p = this.toScreen(view, [q & 1 ? hi[0] : lo[0], q & 2 ? hi[1] : lo[1], q & 4 ? hi[2] : lo[2]]);
        if (p) rows.push(p[1]);
      }
      const [a, b] = [Math.min(...rows), Math.max(...rows)];
      if (b - a > room && k < 13) {
        const less = Math.max(0.8, Math.min(0.985, room / (b - a)));
        goal.zoom *= less;
        goal.px *= less;
        continue;
      }
      // Pixels to the units of the shift, at the middle of the scene.
      const shift = a < top ? top - a : b > this.height - foot ? this.height - foot - b : 0;
      goal.py -= (2 * shift * Math.tan(FOV / 2)) / this.height;
      break;
    }
    this.cam = kept;
  }

  // ---- frame loop --------------------------------------------------------
  touch() {
    this.dirty = true;
    if (!this.ticket) this.ticket = requestAnimationFrame(this.loop);
  }
  get moving() {
    if (this.mode === 'none' || this.mode === 'custom' || this.paused) return false;
    const { tracers, lines, smoke, silk } = this.layers;
    if (this.reel) return this.reel.playing;
    if (silk && this.mode === 'flat' && !this.flat.plain && this.flat.grid?.top > 0) return !still.matches;
    const flow = this.mode === 'space' ? this.space.grid : this.flat?.grid;
    return Boolean(flow) && flow.top > 0 && (tracers || lines || (smoke && this.mode === 'space')) && !still.matches;
  }
  loop(now) {
    this.ticket = 0;
    const dt = Math.min(0.05, (now - (this.last || now)) / 1000);
    this.last = now;
    let eased = Boolean(this.guide);
    this.guide?.step(dt);
    for (const k of Object.keys(this.goal)) {
      const gap = this.goal[k] - this.cam[k];
      if (Math.abs(gap) > 1e-4) {
        this.cam[k] += still.matches ? gap : gap * (1 - Math.exp(-dt * (k === 'lift' ? 4 : 11)));
        eased = true;
      } else this.cam[k] = this.goal[k];
    }
    if (this.touring) this.goal.yaw = this.cam.yaw = this.cam.yaw + dt * 0.35;
    const moving = this.moving || this.touring || eased;
    if (moving || this.dirty || this.refining) {
      // While nothing changes, a lit picture gathers more samples. While only
      // the smoke moves, it keeps a short memory.
      const plain = this.mode === 'relief' && !this.reel?.playing;
      const how = this.dirty || eased || this.touring ? 'moving' : !moving || plain ? 'still' : this.mode === 'space' ? 'calm' : 'moving';
      this.dirty = false;
      this.advance(dt);
      this.draw(null, how);
      this.pace(dt, moving);
    }
    if (moving || this.dirty || this.refining) this.ticket ||= requestAnimationFrame(this.loop);
    else this.last = 0;
  }
  get lit() {
    return ['tank', 'space', 'lane', 'stack', 'relief'].includes(this.mode);
  }
  get refining() {
    return this.lit && this.cinema?.refining && !document.hidden;
  }
  // Lower the resolution of ray-traced views if the machine falls behind.
  pace(dt, moving) {
    if (!moving || dt <= 0 || document.hidden) return;
    this.mean = 0.9 * (this.mean || dt) + 0.1 * dt;
    this.count = (this.count || 0) + 1;
    if (this.count < 30) return;
    const { cinema } = this;
    // A fast machine gets its full resolution back first, and then several
    // samples per picture, for smooth edges.
    if (this.mean < 0.019 && this.quality < this.best) this.quality = Math.min(this.best, this.quality + 0.15);
    else if (this.mean < 0.019 && this.lit && cinema.burst < (this.most ?? 5)) cinema.burst++;
    else if (this.mean > 0.024 && cinema?.burst > 1) this.most = --cinema.burst;
    else if (this.mean > 0.03 && this.quality > 0.5) {
      // Do not try a resolution again that has failed twice.
      if (this.missed === this.quality) this.best = Math.max(0.5, this.quality - 0.15);
      this.missed = this.quality;
      this.quality = Math.max(0.5, this.quality - 0.15);
    } else return;
    this.count = 0;
  }
  advance(dt) {
    if (this.paused) dt = 0;
    this.clock += dt * this.look.speed;
    const t = this.reel;
    if (t?.playing) {
      const end = t.time.at(-1),
        next = Math.min(end, t.now + dt * t.rate);
      t.movie?.want(next, 8);
      // Wait for a time that is still on its way.
      if (!t.movie || t.movie.ready(next)) t.now = next;
      if (t.now >= end) {
        if (t.loop && (t.rest = (t.rest || 0) + dt) > 1.4) {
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
    // In a run with times the particles move with the gas of that moment.
    const pace = t ? (t.playing ? t.rate : 0) : (this.look.speed * this.timescale) / (this.mode === 'flat' ? Math.sqrt(Math.max(1, this.cam.zoom)) : 1);
    if (dt > 0 && !still.matches && pace)
      this.tracers.step(dt, pace, this.mode === 'relief' ? this.lifter() : null);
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
  draw(target = null, how = 'moving') {
    const { gl, canvas, over } = this;
    const box = target || { w: canvas.clientWidth, h: canvas.clientHeight, d: Math.min(devicePixelRatio || 1, 3) };
    if (!box.w || !box.h) return;
    this.width = box.w;
    this.height = box.h;
    const d = this.lit && !target ? Math.min(box.d, 2) * (how === 'still' ? 1 : this.quality) : box.d;
    this.dpr = d;
    const W = Math.round(box.w * d),
      H = Math.round(box.h * d);
    if (canvas.width !== W || canvas.height !== H) {
      canvas.width = W;
      canvas.height = H;
      this.cinema?.restart();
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
    else if (this.mode === 'relief') this.drawRelief(how);
    else if (this.mode === 'space') this.drawSpace(how);
    else if (this.mode === 'tank') this.drawTank(how);
    else if (this.mode === 'lane') this.drawLane(how);
    else if (this.mode === 'stack') this.drawStack(how);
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
    this.roll();
    const { gl } = this,
      s = this.sheet(),
      f = this.flat,
      wind = this.layers.silk && !f.plain && !this.quiet && this.breeze();
    gl.disable(gl.DEPTH_TEST);
    this.programs.flat.use({
      silk: Boolean(wind),
      wind: wind || f.field,
      dots: this.dots,
      // One dot is about a point of the screen. In the time that the mean
      // covers, the fastest gas moves 34 points.
      dotSize: (256 * 1.5) / s.k,
      reach: 34 / s.k / 20,
      fine: this.quality > 0.7 ? 20 : 12,
      phase: still.matches ? 0 : 0.55 * this.clock,
      ...this.sheetUniforms(),
      view: s.view,
      dim: this.layers.tracers || this.layers.lines ? 0.9 : 1,
    });
    gl.disable(gl.BLEND); // the first layer replaces the cleared frame
    gl.bindVertexArray(this.blank);
    gl.drawArrays(gl.TRIANGLE_STRIP, 0, 4);
    gl.enable(gl.BLEND);
    if (this.layers.lines) this.drawLines(s.view, null, 1.7);
    if (this.layers.tracers) this.drawTracers(s.view, 1.7);
    if (f.reel && this.layers.ties) this.drawNet(s.view, false);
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
  drawRelief(how) {
    this.roll();
    const { gl } = this,
      cam = this.camera(),
      f = this.flat,
      k = cam.M[0],
      up = Math.max(cam.M[9], 1e-4),
      [x0, y0] = f.lo,
      [x1, y1] = f.hi,
      // From the plane to the block on the table, and back.
      into = new Float32Array([k, 0, 0, 0, 0, 0, -k, 0, 0, up, 0, 0, -k * x0, 0, k * y1, 1]),
      from = mat.invert(into),
      sheet = this.sheetUniforms(),
      { lo, hi } = this.color,
      span = hi - lo || 1,
      base = 0.035,
      gap = nice(Math.max(x1 - x0, y1 - y0) / 8),
      { step: tick, out } = ticks(lo, lo + span, 4, this.zero);
    this.cinema.relief([gl.drawingBufferWidth, gl.drawingBufferHeight], f, {
      how,
      cam: { back: mat.mul(into, cam.back), view: mat.mul(cam.view, from), eye: mat.apply(into, cam.eye).slice(0, 3) },
      key: [0.6, 0.64, -0.42],
      sheet,
      scale: k,
      size: [k * (x1 - x0), up, k * (y1 - y0)],
      more: {
        base,
        lid: up * 1.04 + 0.012,
        step1: Math.max(0.0065, 1.2 * k * Math.min(f.dx, f.dy)),
        pix: (2 * Math.tan(FOV / 2)) / gl.drawingBufferHeight,
        tiles: [gap, gap],
        origin: [0, 0, k, 0],
        squared: !(f.reel && this.layers.ties),
        rule: [((out[0] ?? lo) - lo) / span, tick / span],
        ring: f.disc ? [k * (f.disc.x - x0), k * (y1 - f.disc.y), k * f.disc.outer, f.disc.inner ? k * f.disc.inner : -1] : [0, 0, 0, 0],
      },
    });
    gl.depthMask(false);
    if (this.layers.lines) this.drawLines(cam.view, cam.eye, 1.7);
    if (this.layers.tracers) this.drawTracers(cam.view, 1.8);
    if (f.reel && this.layers.ties) this.drawNet(cam.view, true);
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
    if (!this.bare) this.nameRelief(cam, base / up);
    this.hooks.marks?.(this.c, null);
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
      if (s.plane) {
        const { grid, n, hi, lo } = s,
          front = new Grid(s.axes.slice(0, 2), grid.channels.slice(0, 2).map((v) => v.subarray(0, n[0] * n[1]))),
          lines = evenLines(front, [lo[0], lo[1], hi[0], hi[1]], (hi[1] - lo[1]) / 17);
        for (const l of lines) for (const p of l) p[2] = hi[2];
        return lines;
      }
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
  // The streamlines of the present view. False where nothing flows.
  lines() {
    const grid = this.mode === 'space' ? this.space.grid : this.flat.grid;
    if (!grid) return false;
    const settled = Math.abs(this.goal.zoom - this.cam.zoom) < 0.01;
    if (!this.lineList || (this.linesStale && this.mode === 'flat' && settled)) {
      this.lineMesh?.free();
      this.lineList = this.buildLines();
      this.lineMesh = this.polylines(this.lineList, grid.top);
      this.linesStale = false;
    }
    return true;
  }
  drawLines(view, eye, width) {
    if (!this.lines()) return;
    this.programs.ribbon.use({
      view,
      eye: eye || [0, 0, 1],
      screen: [this.width * this.dpr, this.height * this.dpr],
      width: width * this.dpr,
      clock: this.clock * 0.42,
      period: still.matches ? 0 : this.timescale * 2.3,
      rest: 0.42,
      alpha: 0.9,
      tube: 0,
      tinted: 0,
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

  // Where smoke or dye enters, in the units of the data, and its rhythm.
  nozzles() {
    const s = this.space,
      { lo, hi, grid, body, duct } = s;
    if (!(grid.typical > 0)) return null;
    const cross = (hi[0] - lo[0]) / grid.typical;
    if (!body) return { style: 1, rake: [0, 0, 1, 1], rows: 0, cross, beat: cross / 3.2, milk: 7 / (hi[1] - lo[1]), thick: 0 };
    const { size } = s.bend,
      w = (s.front ? 0.011 : s.plane ? 0.02 : 0.0155) * size;
    // A plane flow has several such rows, one behind the other.
    if (s.plane) {
      const gap = Math.max((s.front ? 0.12 : 0.19) * size, (hi[1] - lo[1]) / 21),
        back = (hi[2] - lo[2]) / 2.2;
      return {
        style: 0,
        rake: [this.divide()[0], hi[2] - 2.2 * w, gap, w],
        rows: Math.ceil((hi[1] - lo[1]) / gap / (s.front ? 1 : 2)) + 1,
        behind: [back, this.layers.slice ? 0 : 2],
        cross,
        beat: cross / 7,
        milk: 0.85 / w,
        thick: 0.5 / size,
      };
    }
    return {
      style: 0,
      // One straight row of nozzles. Its middle, between two of them, is
      // where the flow divides: smoke from there would spread to a film.
      rake: [...this.divide(), 0.145 * size, w],
      rows: 6,
      cross,
      beat: cross / 7,
      milk: 0.85 / w,
      thick: 1.15 / size,
    };
  }
  // Where on the inlet the air comes in that meets the front of the body, at
  // the points of highest pressure.
  divide() {
    return (this.space.split ||= this.findDivide());
  }
  findDivide() {
    const { body, plane, grid, lo, hi } = this.space,
      { xyz, pressure } = body,
      [a, b] = extent(xyz);
    if (this.space.front) return [lo[1], hi[2]];
    if (plane) {
      // Air from above this height passes over the body.
      const middle = (a[1] + b[1]) / 2;
      let [low, high] = [lo[1], hi[1]];
      for (let k = 0; k < 22; k++) {
        const y = (low + high) / 2,
          line = follow(grid, [lo[0], y, hi[2]], (a[0] + b[0]) / 2);
        if (line[1] > middle) high = y;
        else low = y;
      }
      return [(low + high) / 2, hi[2]];
    }
    const order = Array.from(pressure.keys()).sort((i, j) => pressure[j] - pressure[i]),
      top = order.slice(0, Math.max(3, Math.round(order.length * 0.012)));
    let y = 0,
      z = 0;
    for (const i of top) {
      y += xyz[3 * i + 1] / top.length;
      z += xyz[3 * i + 2] / top.length;
    }
    return upstream(this.space.grid, [a[0] - 0.12 * (b[1] - a[1]), y, z]).slice(1);
  }
  smokeNow() {
    const s = this.space;
    if (!this.layers.smoke || s.waiting) return null;
    if (s.nozzles === undefined || s.backed !== this.layers.slice) s.nozzles = this.nozzles();
    s.backed = this.layers.slice;
    if (!s.nozzles) return null;
    const { beat } = s.nozzles,
      now = (this.clock * this.timescale) % (4096 * beat);
    // Smoke starts to come in once its paths are known.
    const age = s.born == null || still.matches || this.bare ? 1e9 : (this.clock - s.born) * this.timescale;
    // The row stands upright, and lies flat when it is seen from above.
    const t = s.plane ? 0 : clamp((Math.abs(this.cam.pitch) - 0.85) / 0.35, 0, 1),
      flat = t * t * (3 - 2 * t);
    const { style } = s.nozzles,
      rows = [
        ['upright', 1 - flat],
        ['flat', flat],
      ].filter(([, part]) => part > 0.01);
    return { ...s.nozzles, now, age, mix: [1 - flat, flat], rows: s.nozzles.rows, sets: style === 0 ? rows : [], threads: [], box: this.circling() };
  }
  // Where the air circles behind the body, or null.
  circling() {
    const { eddies, body, bend, plane } = this.space;
    if (!eddies || !(eddies.upright.length + eddies.flat.length)) return null;
    const [a, b] = extent(body.xyz);
    return [
      [b[0] - 0.2 * bend.size, a[1] - 0.08 * bend.size, a[2] - 0.08 * bend.size],
      [b[0] + (plane ? 6 : 3) * bend.size, b[1] + 0.08 * bend.size, b[2] + (plane ? 0 : 0.08 * bend.size)],
    ];
  }
  // One more part of what the smoke needs. True when all of it is there.
  prepare(smoke) {
    const s = this.space;
    this.cinema.origins(s);
    let ready = this.cinema.trace(s, smoke.rake);
    smoke.threads = [];
    for (const [kind, strength] of smoke.sets) {
      const t = this.weave(kind);
      if (!t.paths) ready = false;
      else
        for (let k = smoke.behind?.[1] || 0; k >= 0; k--)
          smoke.threads.push({ ...WEAVE, rings: t.rings, paths: t.paths, count: t.count, strength: strength * [1, 0.3, 0.14][k], shift: [0, 0, k ? -k * smoke.behind[0] : 0] });
    }
    return ready;
  }
  // The paths of one row of nozzles, nozzle by nozzle.
  weave(kind) {
    const s = this.space,
      t = ((s.threads ||= {})[kind] ||= {});
    if (t.paths) return t;
    if (!t.job) {
      const { rake, rows } = s.nozzles,
        [y, z, gap] = rake,
        w = 2.1 * rake[3],
        k = kind === 'upright' ? 1 : 2,
        [a, b] = extent(s.body.xyz),
        { size } = s.bend;
      const at = Array.from({ length: 2 * rows }, (_, i) => (i + 0.5 - rows) * gap)
        .map((v) => (k === 1 ? [y + v, z] : [y, z + v]))
        .filter((p) => p.every((v, i) => v - w > s.lo[i + 1] && v + w < s.hi[i + 1]));
      const { around, shells } = WEAVE,
        every = 2;
      // Short steps near the body and its wake, longer ones elsewhere.
      const near = s.plane ? 2.6 : 1.4,
        pace = (x) => size * clamp(0.0125 + 0.04 * Math.max((a[0] - x) / size - 0.35, (x - b[0]) / size - near), 0.0125, 0.09);
      let steps = 60;
      for (let x = s.lo[0]; x < s.hi[0]; x += pace(x)) steps++;
      const rings = Math.ceil(steps / every);
      t.count = at.length;
      t.rings = rings;
      t.job = tubes(s.grid, {
        at,
        radii: Array.from({ length: shells + 1 }, (_, j) => (w * j) / shells),
        around,
        rings,
        every,
        end: s.hi[0],
        pace,
      });
    }
    const { value, done } = t.job.next();
    if (done) {
      t.paths = texture(this.gl, { size: [t.rings, value.length / 4 / t.rings], format: 'rgba32f', data: value });
      t.job = null;
    }
    return t;
  }
  drawSpace(how) {
    const { gl, layers, look } = this,
      s = this.space,
      cam = this.camera(),
      pal = this.palette(),
      { lo, hi } = this.color,
      size = Math.min(s.hi[1] - s.lo[1], s.hi[2] - s.lo[2]),
      smoke = this.smokeNow();
    const cords = layers.lines && this.lines() && {
      mesh: this.lineMesh,
      width: size * (s.body ? 0.0058 : 0.0085),
      clock: this.clock * 0.42,
      period: still.matches ? 0 : this.timescale * 2.3,
      lut: this.speedShade(),
    };
    const ready = smoke && this.prepare(smoke),
      rounds = ready && s.rounds?.[smoke.mix[0] > 0.5 ? 'upright' : 'flat'];
    const eddy = rounds && {
      mesh: rounds,
      width: size * 0.0034,
      clock: this.clock * 0.42,
      period: still.matches ? 0 : this.timescale * 2.3,
      plain: true,
      tone: DYE,
      lut: this.speedShade(),
    };
    this.cinema.space([gl.drawingBufferWidth, gl.drawingBufferHeight], s, {
      how,
      cam,
      smoke: ready ? smoke : null,
      cords: [cords, eddy].filter(Boolean),
      dye: DYE,
      key: [0.24, 0.93, 0.2],
      light: this.quality < 0.8,
      lut: pal,
      window: s.cloud && [(lo - s.base) / s.unit, (hi - s.base) / s.unit],
      // The body wears its own scale, or the scale of the field if that is
      // what its surface carries.
      tone: s.front ? [0.25, 0.26, 0.28] : [0.5, 0.51, 0.53],
      // One flat face would mirror the whole lamp.
      gloss: s.front ? 0.2 : 0.6,
      rise: s.body && [(s.extent ||= extent(s.body.xyz))[0][1], s.extent[1][1]],
      surface: s.skinField
        ? { tinted: true, range: [lo, hi], lut: pal }
        : { tinted: Boolean(s.mesh && layers.surface && s.surfaceRange), range: s.surfaceRange || [0, 1], lut: this.surfaceShade() },
      sheet: layers.slice ? this.sliceFrame() : null,
      bands: layers.contour ? 14 : 0,
      tiles: nice(Math.max(...s.hi.map((v, i) => v - s.lo[i])) / 12),
      fog: (layers.haze || layers.iso) && {
        amount: Math.pow(look.haze * 1.7, 2.2),
        level: s.cloud ? (lo - s.base + look.level * (hi - lo)) / s.unit : 0,
        twoSided: this.color.scale === 'split' ? 1 : 0,
        iso: layers.iso ? 1 : 0,
        haze: layers.haze ? 1 : 0,
      },
    });
    if (smoke && !ready) this.dirty = true;
    else if (smoke && s.born == null) s.born = this.clock;
    // Marks over the finished picture. Its depth came along.
    gl.bindFramebuffer(gl.FRAMEBUFFER, null);
    gl.viewport(0, 0, gl.drawingBufferWidth, gl.drawingBufferHeight);
    gl.enable(gl.DEPTH_TEST);
    gl.depthMask(false);
    const outline = {
      view: cam.view,
      eye: cam.eye,
      screen: [this.width * this.dpr, this.height * this.dpr],
      width: 1.1 * this.dpr,
      clock: 0,
      period: 0,
      rest: 1,
      alpha: 0.3,
      tube: 0,
      tinted: 0,
      paint: [0.8, 0.86, 0.95],
      light,
      lut: pal,
    };
    if (!s.focus) {
      this.programs.ribbon.use(s.duct ? { ...outline, width: 1.5 * this.dpr, alpha: 0.6 } : outline);
      s.frame.draw();
    }
    if (s.marks) {
      this.programs.ribbon.use({ ...outline, width: 1.6 * this.dpr, alpha: 0.85, paint: [1, 1, 1] });
      s.marks.draw();
    }
    if (layers.tracers) this.drawTracers(cam.view, 1.7);
    gl.depthMask(true);
    this.project = (p) => this.toScreen(cam.view, p);
    this.pick = (x, y) => this.pickSpace(cam, x, y);
    if (layers.force && this.force) this.forceArrow((p) => this.toScreen(cam.view, s.plane ? [p[0], p[1], s.hi[2]] : p), size, s.body);
    if (layers.smoke && s.born != null && s.eddies?.upright.length) this.pointer('後ろで回り続ける流れ', this.toScreen(cam.view, this.eddyCore()), '#ec6ba3');
    for (const { text, at, shift } of s.labels || []) {
      const q = this.toScreen(cam.view, at);
      if (q && shift) this.pointer(text, q, null, shift);
      else if (q) this.chip(text, q[0], q[1], 'center');
    }
    this.sizes(cam);
  }
  surfaceShade() {
    return (this.surfaceTexture ||= texture(this.gl, { size: [256, 1], data: lut('press'), linear: true }));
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
  pickSpace(cam, x, y) {
    const s = this.space,
      [a, b] = this.ray(cam.back, x, y),
      d = sub(b, a);
    let best = null,
      near = Infinity;
    for (const [corner, right, up] of s.values && this.layers.slice ? [this.sliceFrame()] : []) {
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

  drawTank(how) {
    const t = this.tank,
      moment = this.moment(),
      cam = this.camera();
    if (!moment) return;
    const { x, y } = this.lensAxes(cam);
    this.cinema.tank([this.gl.drawingBufferWidth, this.gl.drawingBufferHeight], t, {
      how,
      light: this.quality < 0.8,
      cam: { ...cam, right: x, over: y },
      moment,
      radii: t.radii || [1, 1],
      tiles: t.tiles,
      paint: this.layers.speed ? 0.82 : 0,
      lut: this.palette(),
      range: [this.color.lo, this.color.hi],
    });
    this.project = (p) => this.toScreen(cam.view, p);
    this.pick = null;
    this.sizes(cam);
  }
  drawLane(how) {
    const { gl } = this,
      s = this.lane,
      cam = this.camera(),
      { film, slab, board, base, unit } = s,
      { lo, hi } = this.color,
      span = film.hi - film.lo,
      X = (x) => (x - film.lo) / span,
      now = film.at(s.now),
      fronts = film.fronts(s.now),
      { lines } = film.ties(s.now),
      pad = (list, n) => Float32Array.from({ length: n }, (_, i) => list[i] ?? 9);
    const key = s.now + s.field;
    if (s.drawn !== key) {
      s.map.write(film.fill(s.pack, s.now, [{ field: s.field, base, unit }, { field: 'density', base: 0, unit: s.dense }]));
      s.drawn = key;
    }
    const sharp = fronts.filter((f) => !f.fan).map((f) => X(f.x)),
      step = nice(span / 6);
    this.cinema.lane([gl.drawingBufferWidth, gl.drawingBufferHeight], {
      how,
      cam,
      key: [0.3, 0.9, 0.42],
      film: s.map,
      lut: this.palette(),
      cuts: pad(now.cuts.map(X), 12),
      kinds: pad(now.kinds, 12),
      sharp: Float32Array.from({ length: 12 }, (_, i) => (sharp.some((x) => Math.abs(x - X(now.cuts[i] ?? 9e9)) < 1e-6) ? 1 : 0)),
      covered: Boolean(this.layers.lid),
      rule: [X(Math.ceil(film.lo / step) * step), step / span],
      count: now.kinds.length,
      ties: pad(lines.map(X), 192),
      tied: this.layers.ties ? Math.min(192, lines.length) : 0,
      fronts: pad(sharp, 8),
      fronted: Math.min(8, sharp.length),
      each: film.inside,
      pix: (2 * Math.tan(FOV / 2)) / gl.drawingBufferHeight,
      middle: 0.5,
      window: [(lo - base) / unit, (hi - base) / unit],
      level: [(s.low - base) / unit, (s.high - base) / unit],
      slab,
      board,
    });
    const height = (v) => board[0] + (board[1] - board[0]) * clamp((v - s.low) / (s.high - s.low || 1), 0, 1);
    this.project = ([x]) => this.toScreen(cam.view, [X(x), height(film.value(s.field, s.now, x)), board[2]]);
    this.pick = (x, y) => this.pickLane(cam, x, y);
    if (!this.bare) this.nameLane(cam, { X, height, now, fronts });
    this.hooks.marks?.(this.c, null);
  }
  drawStack(how) {
    const { gl } = this,
      s = this.stack,
      cam = this.camera(),
      { film, long, slab, board, base, unit } = s,
      { lo, hi } = this.color,
      Y = (y) => (y - film.lo) / long,
      Z = (x) => (x - film.far) / long,
      front = film.frontAt(s.now),
      key = s.now + s.field;
    if (s.drawn !== key) {
      s.map.write(
        film.fill(s.pack, s.now, [
          { field: s.field, base, unit },
          { field: 'ux', base: 0, unit: long },
          { field: 'density', base: 0, unit: film.thin() },
        ]),
      );
      s.drawn = key;
    }
    const [at, radius] = film.bowl,
      gap = 1 / 40,
      ahead = film.value('ux', s.now, at, 0, 0) - film.pace,
      step = nice((film.near - film.far) / 4);
    this.cinema.lane(
      [gl.drawingBufferWidth, gl.drawingBufferHeight],
      {
        how,
        cam,
        key: [0.3, 0.9, 0.42],
        film: s.map,
        lut: this.palette(),
        from: film.layers.map((e) => Y(e[0])),
        to: film.layers.map((e) => Y(e[1])),
        bowl: [Y(at), slab[0] / 2, radius / long],
        size: [1, slab[0], slab[1]],
        board,
        sheet: [s.now, film.pace / long, (gap * long) / ahead, gap],
        tick: [Z(0), step / long],
        window: [(lo - base) / unit, (hi - base) / unit],
        level: [(s.low - base) / unit, (s.high - base) / unit],
        jump: film.jumps(),
        front: Z(front),
        each: film.inside,
        pix: (2 * Math.tan(FOV / 2)) / gl.drawingBufferHeight,
        covered: Boolean(this.layers.lid),
        tied: Boolean(this.layers.ties),
      },
      'stack',
      slab[1] / 2,
    );
    const height = (v) => board[0] + (board[1] - board[0]) * clamp((v - s.low) / (s.high - s.low || 1), 0, 1);
    this.project = ([x, y]) => this.toScreen(cam.view, [Y(y), height(film.value(s.field, s.now, y, 0, x > front ? 1 : 0)), board[2]]);
    this.pick = (x, y) => this.pickStack(cam, x, y, front);
    if (!this.bare) this.nameStack(cam, { Y, Z, height, front, step });
    this.hooks.marks?.(this.c, null);
  }
  // Scales on three edges, the four layers, the front, and the two curves.
  nameStack(cam, { Y, Z, height, front, step }) {
    const { c } = this,
      s = this.stack,
      { film, slab, board } = s,
      to = (...p) => this.toScreen(cam.view, p),
      { yaw } = cam.yaw == null ? this.cam : cam,
      behind = Math.cos(yaw) < 0,
      rim = behind ? -0.026 : slab[1] + 0.026, // the long edge nearest to the viewer
      right = Math.sin(yaw) > 0 === !behind;
    c.save();
    c.font = '14px -apple-system, "Hiragino Sans", system-ui, sans-serif';
    c.fillStyle = 'rgba(238,238,243,.82)';
    c.strokeStyle = 'rgba(235,235,240,.42)';
    c.lineWidth = 1;
    const say = (v, gap) => v.toFixed(Math.max(0, -Math.floor(Math.log10(gap) + 1e-9)));
    // Places across the layers and along the wave.
    const row = (a, b, gap, spot, name, out) => {
      c.beginPath();
      let last = null;
      const list = [];
      for (let k = Math.ceil(a / gap - 1e-6); k * gap <= b + 1e-6 * gap; k++) list.push(k * gap);
      for (const v of list) {
        const [p, q] = [spot(v, 0.3), spot(v, 1)];
        if (!p || !q || (last && Math.hypot(q[0] - last[0], q[1] - last[1]) < 24)) continue;
        c.moveTo(...p);
        c.lineTo(...q);
        c.textAlign = out ? 'center' : q[0] > p[0] ? 'left' : 'right';
        c.textBaseline = out ? 'top' : 'middle';
        c.fillText(say(v, gap), q[0] + (out ? 0 : q[0] > p[0] ? 5 : -5), q[1] + (out ? 5 : 3));
        last = q;
      }
      c.stroke();
      const p = spot((a + b) / 2, 1);
      if (p && name) c.fillText(name, p[0], p[1]);
    };
    row(film.lo, film.hi, nice((film.hi - film.lo) / 6), (y, k) => to(Y(y), 0, behind ? rim * k : slab[1] + 0.026 * k), '', true);
    // The short edge that turns towards the viewer.
    const end = Math.sin(yaw) > 0 ? 1 : 0;
    row(film.far, film.near, step, (x, k) => to(end + (end ? 0.02 : -0.02) * k, 0, Z(x)), '', false);
    // Values beside the graph, on the side where it is free.
    const post = Math.sin(yaw) > 0 ? 0 : 1,
      p0 = to(post, board[0], board[2]),
      p1 = to(1 - post, board[0], board[2]),
      side = p0 && p1 && p0[0] < p1[0] ? -1 : 1;
    c.textAlign = side < 0 ? 'right' : 'left';
    c.textBaseline = 'middle';
    for (const v of ticks(s.low, s.high, 3.4, this.zero).out) {
      const p = to(post, height(v), board[2]);
      if (p) c.fillText(this.say(v), p[0] + side * 10, p[1]);
    }
    c.restore();
    film.layers.forEach(([a, b], i) => {
      const p = to(Y((a + b) / 2), slab[0] * 0.5, behind ? 0 : slab[1]);
      if (p) this.chip(['気体', '液体', '固体'][film.kinds[i] - 1], p[0], p[1], 'center');
    });
    this.pointer('衝撃波', to(end, slab[0], Z(front)), null, [end ? 58 : -58, -46]);
    // The curves are named where they lie furthest apart.
    let best = null;
    for (let k = 3; k < 29; k++) {
      const y = film.lo + (k / 31) * (film.hi - film.lo),
        [u, v] = [0, 1].map((q) => height(film.value(s.field, s.now, y, 0, q)));
      if (!best || Math.abs(u - v) > 1.02 * Math.abs(best.u - best.v)) best = { y, u, v };
    }
    if (best && Math.abs(best.u - best.v) > 0.012) {
      const up = best.v > best.u;
      const names = [
        ['通る前', best.u, up ? -1 : 1],
        ['通った後', best.v, up ? 1 : -1],
      ];
      for (const [text, v, way] of names) {
        const x = clamp(Y(best.y) + (way > 0 ? -0.09 : 0.09), 0.06, 0.94),
          h = height(film.value(s.field, s.now, film.lo + x * s.long, 0, text === '通る前' ? 0 : 1));
        this.pointer(text, to(x, h, board[2]), null, [way > 0 ? -46 : 46, -34]);
      }
    }
  }
  pickStack(cam, x, y, front) {
    const [a, b] = this.ray(cam.back, x, y),
      { film, slab, board, field, now, long } = this.stack,
      size = [1, ...slab],
      hits = [];
    for (let k = 0; k < 3; k++)
      for (const v of k === 2 ? [0, size[2], board[2]] : [0, size[k]]) {
        const t = (v - a[k]) / (b[k] - a[k]),
          p = a.map((q, i) => q + t * (b[i] - q));
        const graph = k === 2 && v === board[2];
        if (!(t > 0 && t < 1) || p[0] < 0 || p[0] > 1) continue;
        if (graph ? p[1] > board[0] - 0.02 && p[1] < board[1] + 0.02 : p.every((q, i) => q > -1e-6 && q < size[i] + 1e-6)) hits.push({ t, p, graph });
      }
    if (!hits.length) return null;
    const { p, graph } = hits.reduce((m, h) => (h.t < m.t ? h : m)),
      at = film.lo + p[0] * long;
    if (graph) {
      const [u, v] = [0, 1].map((side) => film.value(field, now, at, 0, side));
      return { text: 'y ' + fmt(at, 4) + '　通る前 ' + this.say(u), value: v, at: [film.near, at] };
    }
    const wave = film.far + p[2] * long,
      up = film.thick[0] + p[1] * long;
    return { text: ['x ' + fmt(wave, 4), 'y ' + fmt(at, 4), 'z ' + fmt(up, 4)].join('  '), at: [wave, at], value: film.value(field, now, at, up, wave > front ? 1 : 0) };
  }
  // Scales, the three materials, and a name over every wave.
  nameLane(cam, { X, height, now, fronts }) {
    const { c } = this,
      s = this.lane,
      { film, slab, board } = s,
      to = (x, y, z) => this.toScreen(cam.view, [x, y, z]);
    c.save();
    c.font = '14px -apple-system, "Hiragino Sans", system-ui, sans-serif';
    c.fillStyle = 'rgba(238,238,243,.82)';
    c.strokeStyle = 'rgba(235,235,240,.42)';
    c.lineWidth = 1;
    const behind = Math.cos(cam.yaw ?? this.cam.yaw) < 0,
      end = behind ? 1 : 0;
    c.textBaseline = 'middle';
    const p0 = to(end, board[0], board[2]),
      side = p0 && p0[0] < this.width / 2 ? -1 : 1;
    c.textAlign = side < 0 ? 'right' : 'left';
    for (const v of ticks(s.low, s.high, 3.4, this.zero).out) {
      const p = to(end, height(v), board[2]);
      if (p) c.fillText(this.say(v), p[0] + side * 10, p[1]);
    }
    // Places along the front edge of the table.
    const span = film.hi - film.lo,
      gap = nice(span / 6),
      digits = Math.max(0, -Math.floor(Math.log10(gap) + 1e-9));
    c.textAlign = 'center';
    c.textBaseline = 'top';
    c.beginPath();
    const last = Math.floor(film.hi / gap + 1e-6);
    for (let k = Math.ceil(film.lo / gap - 1e-6); k <= last; k++) {
      const [a, b] = [0.008, 0.026].map((d) => to(X(k * gap), 0, slab[1] + d));
      if (!a || !b) continue;
      c.moveTo(...a);
      c.lineTo(...b);
      c.fillText((k * gap).toFixed(digits) + (k === last && s.length ? ' ' + s.length : ''), b[0], b[1] + 5);
    }
    c.stroke();
    c.restore();
    if (film.solid) {
      const at = (k) => now.cuts[k];
      const places = [1, 2, 3].map((kind) => [at(now.kinds.indexOf(kind)), at(now.kinds.lastIndexOf(kind) + 1)]);
      places.forEach(([a, b], i) => {
        const p = to(X((a + b) / 2), slab[0] * 0.5, slab[1]);
        if (p) this.chip(['気体', '液体', '固体'][i], p[0], p[1], 'center');
      });
    }
    // Names in one row over the graph, pushed apart where waves are close.
    const list = fronts
      .filter((f) => f.born > 0.004)
      .map((f) => ({ ...f, p: to(X(f.x), board[1], board[2]), q: to(X(f.x), height(film.value(s.field, s.now, f.x)), board[2]) }))
      .filter((f) => f.p && f.q)
      .sort((a, b) => a.p[0] - b.p[0]);
    if (!list.length) return;
    c.save();
    c.font = '600 15px -apple-system, "Hiragino Sans", system-ui, sans-serif';
    for (const f of list) {
      f.wide = c.measureText(f.text).width + 30;
      f.x = clamp(f.p[0], f.wide / 2 + 8, this.width - f.wide / 2 - 8);
    }
    for (let k = 0; k < 24; k++)
      for (let i = 1; i < list.length; i++) {
        const [a, b] = [list[i - 1], list[i]],
          over = (a.wide + b.wide) / 2 - (b.x - a.x);
        if (over <= 0) continue;
        a.x = Math.max(a.wide / 2 + 8, a.x - over / 2);
        b.x = Math.min(this.width - b.wide / 2 - 8, b.x + over / 2);
      }
    const row = Math.min(...list.map((f) => f.p[1])) - 24;
    c.lineCap = 'round';
    for (const f of list) {
      for (const [w, tone] of [
        [4, 'rgba(8,8,10,.4)'],
        [1.5, 'rgba(255,255,255,.75)'],
      ]) {
        c.lineWidth = w;
        c.strokeStyle = tone;
        c.beginPath();
        c.moveTo(f.x, row + 14);
        c.lineTo(f.p[0], f.p[1] - 2);
        if (f.fan) c.lineTo(...f.q);
        c.stroke();
      }
      if (f.fan) {
        c.fillStyle = '#fff';
        c.beginPath();
        c.arc(...f.q, 4, 0, 7);
        c.fill();
      }
    }
    c.restore();
    for (const f of list) this.chip(f.text, f.x, row, 'center');
  }
  pickLane(cam, x, y) {
    const [a, b] = this.ray(cam.back, x, y),
      { film, slab, board, field, now } = this.lane,
      on = (axis, v) => {
        const t = (v - a[axis]) / (b[axis] - a[axis]);
        return t > 0 && t < 1 ? { t, p: a.map((q, i) => q + t * (b[i] - q)) } : null;
      },
      inside = (h, test) => h && h.p[0] >= 0 && h.p[0] <= 1 && test(h.p) && h;
    const hits = [
      inside(on(2, board[2]), (p) => p[1] > board[0] - 0.02 && p[1] < board[1] + 0.02),
      ...(slab[2]
        ? [inside(on(2, slab[1] / 2), (p) => Math.abs(p[1] - slab[0] / 2) < slab[2])]
        : [inside(on(1, slab[0]), (p) => p[2] > 0 && p[2] < slab[1]), inside(on(2, slab[1]), (p) => p[1] > 0 && p[1] < slab[0])]),
    ].filter(Boolean);
    if (!hits.length) return null;
    const { p } = hits.reduce((m, h) => (h.t < m.t ? h : m)),
      at = film.lo + p[0] * (film.hi - film.lo),
      across = p[2] > 0.001 && !slab[2] ? 1 - p[2] / slab[1] : 0.5;
    return { at: [at], value: film.value(field, now, at, across) };
  }
  // Directions across the lens, in the units of the data.
  lensAxes(cam) {
    const [o, a, b] = [
      [0, 0],
      [1, 0],
      [0, 1],
    ].map(([u, v]) => mat.apply(cam.back, [u, v, 0.5]).slice(0, 3));
    return { x: norm(sub(a, o)), y: norm(sub(b, o)) };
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
    if (this.layers.force) this.forceArrow((p) => s.to(p[0], p[1]), f.hi[1] - f.lo[1], f.solids);
    if (!this.bare) {
      this.axes(s);
      for (const [text, at, side, shift] of f.reel?.names?.(f.reel.now) || this.notes || []) {
        if (shift) this.pointer(text, s.to(...at), null, shift);
        else this.chip(text, ...s.to(...at), side);
      }
    }
    this.hooks.marks?.(c, s);
  }
  // An arrow that pushes the body in the direction of the computed force, so
  // that the wake behind the body stays in sight. Its length is fixed.
  forceArrow(to, size, body) {
    const f = this.force;
    if (!f) return;
    const l = Math.hypot(...f.vector);
    if (!(l > 0)) return;
    const way = f.vector.map((v) => v / l);
    if (f.body !== body) {
      f.body = body;
      f.reach = reach(body, f.at, way);
    }
    const at = (d) => to(f.at.map((v, i) => v - way[i] * d));
    const a = at(f.reach + size * 0.26),
      b = at(f.reach + size * 0.012);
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
    if (!f.label) return;
    // Without room before the arrow, its name stands above it.
    c.save();
    c.font = '600 15px -apple-system, "Hiragino Sans", system-ui, sans-serif';
    const wide = c.measureText(f.label).width + 34,
      left = this.mode === 'flat' ? this.pads.l + 4 : 6;
    c.restore();
    if (u >= -0.2 && a[0] - wide < left) this.chip(f.label, left, Math.min(a[1], b[1]) - 28);
    else this.chip(f.label, a[0] - u * 10, a[1] - v * 10, u >= -0.2 ? 'right' : 'left');
  }
  // The middle of the lowest eddy.
  eddyCore() {
    return (this.space.eddyMiddle ||= this.space.eddies.upright
      .map((l) => [0, 1, 2].map((i) => l.reduce((sum, p) => sum + p[i], 0) / l.length))
      .reduce((a, b) => (b[1] < a[1] ? b : a)));
  }
  // A name beside the point that it belongs to, with a line between them.
  pointer(text, at, color, [dx, dy] = [58, 74]) {
    if (!at || this.quiet) return;
    // Keep clear of the sentence of a guided look.
    if (this.guide && at[1] + dy > this.height - 130) dy = -Math.abs(dy);
    const { c } = this,
      x = at[0] + dx,
      y = at[1] + dy;
    c.save();
    c.lineCap = 'round';
    for (const [w, tone] of [
      [5, 'rgba(8,8,10,.55)'],
      [2, '#fff'],
    ]) {
      c.lineWidth = w;
      c.strokeStyle = tone;
      c.beginPath();
      c.moveTo(at[0], at[1]);
      c.lineTo(x, y);
      c.stroke();
    }
    c.fillStyle = '#fff';
    c.beginPath();
    c.arc(at[0], at[1], 4, 0, 7);
    c.fill();
    c.restore();
    this.chip(text, x - 16 * Math.sign(dx), y, dx < 0 ? 'right' : 'left', color);
  }
  chip(text, x, y, align = 'left', dot = null) {
    if (this.quiet) return; // small pictures carry no text
    const { c } = this,
      lead = dot ? 20 : 0;
    c.save();
    c.font = '600 15px -apple-system, "Hiragino Sans", system-ui, sans-serif';
    const w = c.measureText(text).width + 24 + lead;
    let l = align === 'left' ? x : align === 'right' ? x - w : x - w / 2;
    l = clamp(l, 6, this.width - w - 6);
    // The colour scale is in this corner during a guided look.
    const t = clamp(y - 15, this.guide && l < 320 ? 80 : 6, this.height - 36);
    c.fillStyle = 'rgba(14,14,16,.84)';
    c.beginPath();
    c.roundRect(l, t, w, 30, 15);
    c.fill();
    c.fillStyle = '#fff';
    c.textAlign = 'left';
    c.textBaseline = 'middle';
    c.fillText(text, l + 12 + lead, t + 15.5);
    if (dot) {
      c.fillStyle = dot;
      c.beginPath();
      c.arc(l + 18, t + 15, 5.5, 0, 7);
      c.fill();
    }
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
  // Scales along the edges of the model that face the viewer, and names on it.
  nameRelief(cam, foot) {
    const { c, flat: f } = this,
      { lo, hi } = f,
      yaw = this.cam.yaw,
      to = (x, y, v) => this.toScreen(cam.view, [x, y, v]),
      front = Math.cos(yaw) >= 0 ? lo[1] : hi[1],
      side = Math.sin(yaw) < 0 ? lo[0] : hi[0],
      away = side === lo[0] ? hi[0] : lo[0],
      mid = [(lo[0] + hi[0]) / 2, (lo[1] + hi[1]) / 2],
      out = 0.03 / cam.M[0];
    c.save();
    c.font = '14px -apple-system, "Hiragino Sans", system-ui, sans-serif';
    c.lineWidth = 1;
    const run = (axis, place) => {
      const size = hi[axis] - lo[axis],
        ends = [place(lo[axis]), place(hi[axis])];
      if (!ends[0] || !ends[1]) return;
      const long = Math.hypot(ends[0][0] - ends[1][0], ends[0][1] - ends[1][1]),
        step = nice(size / Math.max(1.2, long / (axis ? 62 : 96))),
        digits = Math.max(0, -Math.floor(Math.log10(step) + 1e-9)),
        middle = to(...mid, -foot);
      for (let k = Math.ceil(lo[axis] / step - 1e-6), last = Math.floor(hi[axis] / step + 1e-6); k <= last; k++) {
        const a = place(k * step),
          b = place(k * step, out);
        if (!a || !b) continue;
        c.strokeStyle = 'rgba(235,235,240,.42)';
        c.beginPath();
        c.moveTo(...a);
        c.lineTo(...b);
        c.stroke();
        const [dx, dy] = [b[0] - a[0], b[1] - a[1]],
          r = Math.hypot(dx, dy) || 1;
        c.fillStyle = 'rgba(238,238,243,.82)';
        c.textAlign = dx > 0.5 * r ? 'left' : dx < -0.5 * r ? 'right' : 'center';
        c.textBaseline = Math.abs(dx) > 0.86 * r ? 'middle' : b[1] > (middle?.[1] ?? 0) ? 'top' : 'bottom';
        const text = (k * step).toFixed(digits) + (k === last && (f.unit ?? 'm') ? ' ' + (f.unit ?? 'm') : '');
        c.fillText(text, b[0] + (5 * dx) / r, b[1] + (5 * dy) / r);
      }
    };
    const down = front === lo[1] ? -1 : 1,
      left = side === lo[0] ? -1 : 1;
    run(0, (x, o = 0) => to(x, front + down * o, -foot));
    run(1, (y, o = 0) => to(side + left * o, y, -foot));
    // Heights on a post at the far end of the front.
    const range = this.color.hi - this.color.lo,
      post = [away - left * 0.012 / cam.M[0], front],
      a = to(...post, 0),
      b = to(...post, 1);
    if (a && b && range > 0 && a[1] - b[1] > 40) {
      const { out: marks } = ticks(this.color.lo, this.color.hi, 4, this.zero),
        dense = Math.ceil((24 * marks.length) / (a[1] - b[1]));
      const right = a[0] > (to(...mid, 0)?.[0] ?? 0);
      c.strokeStyle = 'rgba(235,235,240,.5)';
      c.beginPath();
      c.moveTo(...a);
      c.lineTo(...b);
      for (const v of marks.filter((_, k) => k % dense === 0)) {
        const p = to(...post, (v - this.color.lo) / range);
        c.moveTo(...p);
        c.lineTo(p[0] + (right ? 6 : -6), p[1]);
        c.fillStyle = 'rgba(238,238,243,.82)';
        c.textAlign = right ? 'left' : 'right';
        c.textBaseline = 'middle';
        c.fillText(this.say(v), p[0] + (right ? 11 : -11), p[1]);
      }
      c.stroke();
    }
    c.restore();
    const lift = this.lifter();
    for (const [text, at, , shift] of f.reel?.names?.(f.reel.now) || this.notes || []) {
      if (at[0] < lo[0] || at[0] > hi[0] || at[1] < lo[1] || at[1] > hi[1]) continue;
      const p = [at[0], at[1], lift(...at)];
      if (shift) this.pointer(text, to(...p), null, shift);
      else {
        const q = to(...p);
        if (q) this.chip(text, q[0], q[1] - 20, 'center');
      }
    }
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
  paint(w, h, d, bare, { backdrop = '#0b0b0d', cover = null, quiet = false, samples = 32 } = {}) {
    const keep = [this.canvas.width, this.canvas.height];
    this.bare = bare;
    this.cover = cover;
    this.quiet = quiet;
    this.fitted = null;
    this.linesStale = true;
    this.cinema?.restart();
    // Smoke needs its whole map before a picture is taken.
    const smoke = this.mode === 'space' && this.smokeNow();
    if (smoke) while (!this.prepare(smoke));
    this.draw({ w, h, d });
    for (let k = 1; this.lit && k < samples; k++) this.draw({ w, h, d }, 'still');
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
    this.cinema?.restart();
    this.touch();
    return out;
  }
}

// Marks the points of a surface that carry no value.
export const NONE = -1e30;
// A solid whose section is the same at every depth, with a value on it.
export function rod(solids, z0, z1, value) {
  const xyz = [],
    tri = [],
    pressure = [];
  for (const loop of solids) {
    const line = area(loop) < 0 ? [...loop].reverse() : [...loop];
    if (Math.hypot(line[0][0] - line.at(-1)[0], line[0][1] - line.at(-1)[1]) < 1e-12) line.pop();
    const n = line.length,
      first = xyz.length / 3,
      at = new Map(line.map((p, i) => [p, first + 2 * n + i]));
    // The two cut faces carry no value.
    for (const cut of [false, true])
      for (const z of [z0, z1])
        for (const [x, y] of line) {
          xyz.push(x, y, z);
          pressure.push(cut ? NONE : value(x, y));
        }
    for (let i = 0; i < n; i++) {
      const a = first + i,
        b = first + ((i + 1) % n);
      tri.push(a, b, b + n, a, b + n, a + n);
    }
    for (const t of triangulate(line)) {
      const [a, b, c] = t.map((p) => at.get(p));
      tri.push(c, b, a, a + n, b + n, c + n);
    }
  }
  return { xyz: new Float32Array(xyz), tri: new Uint32Array(tri), pressure: new Float32Array(pressure) };
}

// How far upstream of a point the force meets the surface: the last crossing
// of its line with the triangles of a body or with the outlines of a plane one.
function reach(body, at, way) {
  let far = 0;
  if (Array.isArray(body)) {
    for (const line of body)
      line.forEach((p, i) => {
        const q = line[(i + 1) % line.length],
          [ex, ey] = [q[0] - p[0], q[1] - p[1]],
          [ox, oy] = [p[0] - at[0], p[1] - at[1]],
          det = ey * way[0] - ex * way[1];
        if (Math.abs(det) < 1e-18) return;
        const u = (way[1] * ox - way[0] * oy) / det;
        if (u >= -1e-9 && u <= 1 + 1e-9) far = Math.max(far, -(ox * ey - oy * ex) / det);
      });
    return far;
  }
  if (!body) return far;
  const { xyz, tri } = body,
    [lo, hi] = extent(xyz),
    o = [at[0], at[1], at[2] ?? (lo[2] + hi[2]) / 2],
    d = [way[0], way[1], way[2] ?? 0];
  for (let i = 0; i < tri.length; i += 3) {
    const [p, q, r] = [0, 1, 2].map((c) => [0, 1, 2].map((e) => xyz[3 * tri[i + c] + e])),
      e1 = sub(q, p),
      e2 = sub(r, p),
      h = cross(d, e2),
      det = dot(e1, h);
    if (Math.abs(det) < 1e-24) continue;
    const s = sub(o, p),
      u = dot(s, h) / det,
      g = cross(s, e1),
      v = dot(d, g) / det;
    if (u >= -1e-6 && v >= -1e-6 && u + v <= 1 + 1e-6) far = Math.max(far, -dot(e2, g) / det);
  }
  return far;
}

// Smallest and largest corner of a list of points.
function extent(xyz) {
  const a = [Infinity, Infinity, Infinity],
    b = [-Infinity, -Infinity, -Infinity];
  for (let i = 0; i < xyz.length; i++) {
    a[i % 3] = Math.min(a[i % 3], xyz[i]);
    b[i % 3] = Math.max(b[i % 3], xyz[i]);
  }
  return [a, b];
}

// Round values between two ends. `off` is the zero of the shown unit.
function ticks(lo, hi, count, off = 0) {
  const step = nice((hi - lo) / Math.max(1, count)),
    out = [];
  for (let k = Math.ceil((lo - off) / step - 1e-6); k * step + off <= hi + 1e-6 * step; k++) out.push(k * step + off);
  return { step, out };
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
  const [a, b] = extent(body.xyz);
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
