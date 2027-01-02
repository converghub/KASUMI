import { $, el, h, show, setText, setPressed, pressed, clamp, fmt, units, request, option, decode, setIcon, isBody, modelDim } from './util.js';
import { segmented, togglePopover, menu, fillRange, toast, slider, closePopover } from './ui.js';
import { Stage, NONE, seedPoints, rod, loops, cut, area, nice } from './stage.js';
import { Grid, dilate } from './flow.js';
import { Movie } from './movie.js';
import { scales, gradient, rangeOf, lut } from './colors.js';
import { plane as planeForCanvas, drawPlane } from './scene.js';
import { spark } from './charts.js';
import { forceOf, si, fieldName, shown } from './guide.js';
import { syncImpact } from './impact.js';
import { Lane } from './lane.js';
import { Stack } from './stack.js';
import { Reel } from './reel.js';
import { Director, shots } from './director.js';

const say = (value, unit, digits) => {
  const [v, u] = shown(value, unit);
  return fmt(v, digits) + units(u);
};
const modeNames = {
  space: ['立体', 'cube'],
  tank: ['水面', 'water'],
  lane: ['立体', 'cube'],
  stack: ['立体', 'cube'],
  custom: ['断面', 'layers'],
  flat: ['平面', null],
  slice: ['断面', 'layers'],
  relief: ['起伏', null],
  section: ['断面', 'layers'],
};
const layerNames = {
  smoke: ['煙', '左の入口から流した煙。通り道も、濃淡の間隔も、計算した流れのとおりです'],
  dye: ['染料', '入口から等しい間隔で入れた染料。速い所ほど先へ進むので、流れの速さの違いが形で見えます'],
  back: ['背景の色', '奥の壁に、選んだ値を色で映します'],
  lid: ['上の面の色', '選んだ値を、上の面にも色で塗ります。奥行き方向の違いが分かります'],
  silk: ['筋', '流れの向きに沿った細かい筋です。速い所ほど長く伸びます'],
  sheets: ['目印の線', '物と一緒に動く線。波面を通る瞬間にまっすぐになります。波面の後ろで間が狭いほど強く押し縮められ、曲がっているほど横にずれています'],
  ties: ['目印の線', '初めに等しい間隔で引いた線。物と一緒に動くので、間が詰まった所ほど強く押し縮められています'],
  tracers: ['粒子', '流れに乗って動く粒。速い所ほど速く動きます'],
  lines: ['流線', '流れの道すじ。明るい所が流れの向きに走ります'],
  contour: ['等高線', '同じ値の所を結んだ線'],
  mesh: ['格子', '計算に使った分割'],
  slice: ['断面', '立体の中を切って色で見る'],
  haze: ['もや', '値の大きい所を濃い霧で見る'],
  iso: ['等値面', '同じ値になる面'],
  surface: ['表面の圧力', '物体の表面にかかる圧力を色で見る'],
  force: ['力', '計算した力の向き。長さは大きさに比例しません'],
};
const layersFor = {
  flat: ['ties', 'silk', 'tracers', 'lines', 'contour', 'force', 'mesh'],
  slice: ['silk', 'tracers', 'lines', 'contour'],
  relief: ['ties', 'tracers', 'lines', 'contour'],
  space: ['smoke', 'lines', 'tracers', 'slice', 'haze', 'iso', 'surface', 'force'],
  tank: [],
  lane: ['ties', 'lid'],
  stack: ['ties', 'lid'],
  custom: ['lines'],
  section: ['lines'],
};

// The same plane of samples at both ends of a depth.
function twice(a) {
  const out = new Float32Array(2 * a.length);
  out.set(a);
  out.set(a, a.length);
  return out;
}

// Saved arrays of one run, each read once.
class Source {
  constructor(row, data) {
    Object.assign(this, { row, data, volumes: new Map() });
    const p = row.case.parameters;
    this.model = row.case.model;
    this.p = p;
    this.angle = p.case === 'wedge' && this.model === 'shock' ? (p.angle * Math.PI) / 180 : 0;
    if (data.dim === 3 && ['round', 'annular'].includes(p.shape)) {
      const r = p.height / 2;
      this.duct = { y: r, z: r, outer: r, inner: p.shape === 'annular' ? p.bore / 2 : 0 };
    }
  }
  bin(path) {
    return request(this.row.id + path, undefined, true).then(decode);
  }
  async skin() {
    if (!this.data.hasSkin) return null;
    if (!this.body) {
      const [meta, raw] = await this.bin('/skin');
      let start = 0;
      const out = {};
      for (const [k, n] of Object.entries(meta)) {
        out[k] = raw.subarray(start, start + n);
        start += n;
      }
      if (out.border) {
        // The largest loop is the duct itself; the others are bodies.
        const all = loops(out.border).sort((a, b) => Math.abs(area(b)) - Math.abs(area(a)));
        out.solids = all.slice(1);
      }
      this.body = out;
    }
    return this.body;
  }
  // The flow around a body at more points than are saved, for the smoke.
  air() {
    if (this.angle) {
      const { ux, uy, fluid } = this.planes.get('pressure');
      return Promise.resolve({ axes: this.axes, velocity: [twice(ux), twice(uy), new Float32Array(2 * ux.length)], fluid: twice(fluid) });
    }
    return (this.fine ||= this.bin('/air').then(([m, raw]) => {
      let k = 0;
      const take = (n) => raw.subarray(k, (k += n));
      const axes = m.size.map(take),
        count = m.size.reduce((a, b) => a * b),
        velocity = axes.map(() => take(count)),
        fluid = take(count);
      if (axes.length === 3) return { axes, velocity, fluid };
      return { axes: [...axes, this.depth], velocity: [...velocity.map(twice), new Float32Array(2 * count)], fluid: twice(fluid) };
    }));
  }
  // A plane flow is the same at every depth. Along a short depth it looks like
  // the thing it describes: a rod, a plate, a gap.
  get depth() {
    const { p, body } = this;
    return Float32Array.of(0, this.angle ? 0.46 * p.length : body?.solids?.length ? 3.2 * p.size : 1.15 * p.height);
  }
  // The run over a wedge lies along its wall. Here it stands upright: the
  // stream runs from left to right and the wedge lies on the floor. Left of
  // the computed region and above it the stream has the values that the run
  // prescribes at its inlet.
  upright(a) {
    const L = this.p.length,
      [c, s] = [Math.cos(this.angle), Math.sin(this.angle)],
      top = 0.8 * L,
      left = -0.62 * L,
      right = L * c - Math.max(0, top - L * s) * (s / c),
      step = L / 320,
      x = Float32Array.from({ length: Math.round((right - left) / step) + 1 }, (_, i) => left + i * step),
      y = Float32Array.from({ length: Math.round(top / step) + 1 }, (_, j) => j * step),
      n = x.length * y.length,
      grid = new Grid([a.x, a.y], [a.values, ...a.velocity]),
      [x0, x1, y0, y1] = [a.x[0], a.x.at(-1), a.y[0], a.y.at(-1)],
      [values, ux, uy, fluid] = Array.from({ length: 4 }, () => new Float32Array(n).fill(NaN));
    for (let j = 0, k = 0; j < y.length; j++)
      for (let i = 0; i < x.length; i++, k++) {
        const u = x[i] * c + y[j] * s,
          v = -x[i] * s + y[j] * c,
          wall = x[i] > 0 && v < 0;
        fluid[k] = wall ? 0 : 1;
        // One more layer inside the wall, so that values reach the wall.
        if (wall && v < -1.6 * step) continue;
        const f = grid.at(clamp(u, x0, x1), clamp(v, y0, y1));
        if (!f) continue;
        values[k] = f[0];
        ux[k] = f[1] * c - f[2] * s;
        uy[k] = f[1] * s + f[2] * c;
      }
    return { ...a, x, y, w: x.length, h: y.length, values, velocity: [ux, uy], ux, uy, fluid };
  }
  // The shock over the wedge: half of its rise in pressure, from the tip on.
  crest({ x, y, w, h, values }, right) {
    const [c, s] = [Math.cos(this.angle), Math.sin(this.angle)],
      half = (values[0] + values.reduce((m, v) => Math.max(m, v), 0)) / 2,
      out = [[0, 0]];
    for (let j = 3; j < h; j++) {
      let i = 0;
      while (i < w && !(values[j * w + i] > half)) i++;
      if (i < 1 || i >= w) continue;
      const [a, b] = [values[j * w + i - 1], values[j * w + i]],
        u = x[i - 1] + ((half - a) / (b - a)) * (x[i] - x[i - 1]);
      out.push([u * c - y[j] * s, u * s + y[j] * c]);
      if (out.at(-1)[0] > right) break;
    }
    // Every row crosses at a slightly different part of a cell.
    const even = out.map((p, i) => (i ? [0, 1].map((k) => {
      const near = out.slice(Math.max(0, i - 4), i + 5);
      return near.reduce((sum, q) => sum + q[k], 0) / near.length;
    }) : p));
    while (even.length > 2 && even.at(-1)[0] > right) even.pop();
    const [p, q] = [even.at(-6), even.at(-1)];
    even.push([right, q[1] + ((q[1] - p[1]) / (q[0] - p[0])) * (right - q[0])]);
    return even;
  }
  async block(names) {
    this.planes ||= new Map();
    const read = async (field) => {
      if (!this.planes.has(field)) {
        const got = await this.plane({ field: field === 'schlieren' ? 'density' : field, axis: 'z', position: 0.5, frame: -1 }),
          a = field === 'schlieren' ? schlieren(got) : got;
        this.planes.set(field, this.angle ? this.upright(a) : a);
        if (this.angle && field === 'pressure') {
          const right = this.planes.get(field).x.at(-1);
          this.front = this.crest(got, right);
          this.body = { solids: [[[0, 0], [right, 0], [right, right * Math.tan(this.angle)]]] };
        }
      }
      return this.planes.get(field);
    };
    if (this.angle) await read('pressure');
    const a = await read(names[0]),
      { solids } = this.body || (await this.skin()) || {};
    this.axes = [a.x, a.y, this.depth];
    const wall = this.model === 'thermal' ? 'temperature' : 'pressure';
    if (solids?.length && !this.solid) {
      const { values, w, h, x, y } = await read(wall),
        near = new Grid([x, y], [dilate(values, w, h, 4)]);
      this.solid = rod(solids, ...this.depth, (u, v) => near.at(u, v)?.[0] ?? 0);
    }
    const [ux, uy] = a.velocity.map(twice);
    return names.map((k) => ({ ux, uy, uz: new Float32Array(ux.length) })[k] || twice(this.planes.get(k)?.values || a.values));
  }
  async raw(q) {
    return request(this.row.id + '/plane?' + new URLSearchParams(q), undefined, true);
  }
  async plane(q) {
    const [m, raw] = decode(await this.raw(q));
    const [w, h] = m.size;
    let k = 0;
    const take = (n) => raw.subarray(k, (k += n));
    return {
      m,
      w,
      h,
      x: take(w),
      y: take(h),
      values: take(w * h),
      velocity: m.channels.length === 3 ? [take(w * h), take(w * h)] : null,
    };
  }
  async volume(names) {
    const need = names.filter((k) => !this.volumes.has(k));
    if (need.length) {
      const [m, raw] = await this.bin('/volume?fields=' + need.join());
      let k = 0;
      const take = (n) => raw.subarray(k, (k += n));
      this.axes = m.size.map((n) => take(n));
      const count = m.size[0] * m.size[1] * m.size[2];
      for (const name of need) this.volumes.set(name, take(count));
    }
    return names.map((k) => this.volumes.get(k));
  }
  // The recomputed water film. It is prepared on first use.
  // The run in time for waves along one direction, with the named fields.
  async lane(names, wait) {
    const pulse = Boolean(this.data.impact);
    if (!pulse && !this.head) {
      this.head = await this.replay(wait);
      if (!this.head) return null;
    }
    const need = names.filter((k) => !this.waves?.has(k));
    if (!need.length) return this.waves;
    const [m, raw] = await this.bin('/motion?fields=' + need.join());
    if (pulse) {
      this.waves ||= new Lane({ rows: m.rows, inside: m.inside, lines: m.lines, solid: true });
      const one = m.lines * m.inside;
      let k = 0;
      const blocks = need.map(() => []);
      for (const row of m.rows) {
        const count = row.cuts.length - 1;
        need.forEach((_, f) => {
          const out = new Float32Array(count * one);
          for (let r = 0; r < count; r++) out.set(raw.subarray(k + (r * need.length + f) * one, k + (r * need.length + f + 1) * one), r * one);
          blocks[f].push(out);
        });
        k += count * need.length * one;
      }
      need.forEach((name, f) => this.waves.keep(name, blocks[f]));
    } else {
      const [, times, lines, n] = m.size;
      this.waves ||= Lane.tube(this.head.time, n, this.p.length);
      this.waves.speed = this.data.metrics.find((q) => q[0] === 'shock_speed')?.[3];
      need.forEach((name, f) =>
        this.waves.keep(
          name,
          Array.from({ length: times }, (_, t) => raw.subarray((f * times + t) * lines * n, (f * times + t) * lines * n + n)),
        ),
      );
    }
    return this.waves;
  }
  // A shock across layers, with the named fields.
  async layers(names) {
    const need = names.filter((k) => !this.pile?.has(k));
    if (need.length) {
      const [m, raw] = await this.bin('/motion?fields=' + need.join());
      this.pile ||= new Stack(m);
      const one = raw.length / need.length;
      need.forEach((k, i) => this.pile.keep(k, raw.subarray(i * one, (i + 1) * one)));
    }
    return this.pile;
  }
  // The run in time for a plane, with the named fields.
  async reel(names, arr, wait) {
    this.head ||= await this.replay(wait);
    if (!this.head) return null;
    this.film2 ||= new Reel(Float64Array.from(this.head.time), arr.x, arr.y);
    const need = names.filter((k) => !this.film2.has(k));
    if (need.length) {
      const [m, raw] = await this.bin('/motion?fields=' + need.join()),
        one = m.size[1] * m.size[2] * m.size[3];
      need.forEach((k, i) => this.film2.keep(k, raw.subarray(i * one, (i + 1) * one)));
    }
    return this.film2;
  }
  // Wait until the server has repeated the run.
  async replay(wait) {
    for (;;) {
      const head = await request(this.row.id + '/motion');
      if (head.state === 'failed') throw Error('動きを用意できませんでした。' + (head.message || ''));
      if (head.state === 'ready') return head;
      if (!wait(head.share)) return null;
      await new Promise((r) => setTimeout(r, 200));
    }
  }
  async film(wait) {
    while (!this.movie) {
      const head = await request(this.row.id + '/motion');
      if (head.state === 'failed') throw Error('水面の動きを用意できませんでした。断面の表示は使えます。');
      if (head.state !== 'ready') {
        if (!wait(head.share)) return null;
        await new Promise((r) => setTimeout(r, 200));
        continue;
      }
      this.movie = new Movie(this.row.id, head);
      if (this.p.count > 0) {
        const [t, raw] = await this.bin('/tracks');
        this.movie.tracks = { count: t.count, times: raw.subarray(0, t.steps), values: raw.subarray(t.steps) };
      }
    }
    return this.movie;
  }
  // What bounds a plane: bodies cut by it and the wall of a round duct.
  async surrounds(axis, height) {
    const body = await this.skin(),
      out = { solids: [], edges: body?.edges };
    if (this.angle) {
      const L = this.p.length,
        c = Math.cos(this.angle),
        s = Math.sin(this.angle);
      out.angle = this.angle;
      out.solids = [
        [
          [0, 0],
          [L * c * c, -L * c * s],
          [L, 0],
        ],
      ];
    } else if (this.data.dim === 2) out.solids = body?.solids || [];
    else if (body?.xyz) out.solids = loops(cut(body, 'xyz'.indexOf(axis), height));
    if (this.duct) {
      const { y, z, outer, inner } = this.duct;
      if (axis === 'x') out.disc = { x: y, y: z, outer, inner };
      else {
        const d = height - (axis === 'y' ? y : z),
          c = axis === 'y' ? z : y;
        const span = (r) => Math.sqrt(Math.max(0, r * r - d * d));
        out.crop = [c - span(outer), c + span(outer)];
        const q = span(inner),
          L = this.p.length;
        if (q > 0)
          out.solids = [
            [
              [0, c - q],
              [L, c - q],
              [L, c + q],
              [0, c + q],
            ],
          ];
      }
    }
    return out;
  }
}

// Numerical schlieren, as with a knife edge across the light: where the
// density rises towards the lower right the picture is bright, where it
// falls it is dark.
function schlieren(arr) {
  const { w, h, x, y, values } = arr;
  const g = new Float32Array(w * h);
  let top = 0;
  const dx = x[1] - x[0],
    dy = y[1] - y[0];
  for (let j = 0; j < h; j++)
    for (let i = 0; i < w; i++) {
      const a = Math.max(0, i - 1),
        b = Math.min(w - 1, i + 1),
        c = Math.max(0, j - 1),
        d = Math.min(h - 1, j + 1);
      const u = (values[j * w + b] - values[j * w + a]) / ((b - a) * dx),
        v = (values[d * w + i] - values[c * w + i]) / ((d - c) * dy);
      g[j * w + i] = 0.6 * u - 0.8 * v;
      top = Math.max(top, Math.abs(g[j * w + i]));
    }
  return { ...arr, values: g.map((v) => 0.3 + (v > 0 ? 0.7 : 0.3) * Math.sign(v) * (1 - Math.exp((-7 * Math.abs(v)) / (top || 1)))) };
}

export class Viewer {
  constructor(hooks = {}) {
    this.hooks = hooks;
    const page = {
      hover: (x, y) => this.hover(x, y),
      leave: () => this.leave(),
      click: (x, y) => this.click(x, y),
      drawn: () => this.drawn(),
      marks: (c, s) => this.marks(c, s),
      time: (t) => this.tick(t),
      wheel: () => pressed('expand') || $('display').contains(document.activeElement),
      hint: () => this.nudge('⌘ を押しながらスクロールすると拡大します'),
      lost: () => this.error(Error('描画が止まりました。ページを開き直してください。')),
    };
    this.stage = new Stage($('field3d'), $('overlay'), page);
    this.token = 0;
    this.pins = [];
    this.range = {};
    this.wire();
  }
  wire() {
    $('field').onchange = () => {
      this.pins = [];
      this.fetch();
    };
    this.nameAxes();
    $('axis').onchange = () => this.axisChanged();
    $('followLiquid').onclick = () => {
      setPressed('followLiquid', !pressed('followLiquid'));
      if ($('axis').value !== 'x') this.stage.home();
      this.setAxis('x');
      this.fetch();
    };
    $('slice').oninput = () => {
      setPressed('followLiquid', false);
      fillRange($('slice'));
      if (this.view === 'space') return this.moveSlice();
      clearTimeout(this.debounce);
      this.debounce = setTimeout(() => this.fetch(), 45);
    };
    $('frame').oninput = () => {
      this.pause();
      fillRange($('frame'));
      if (this.clock === 'film') {
        const t = this.stage.reel;
        t.now = t.time[0] + ($('frame').value / 1000) * (t.time.at(-1) - t.time[0]);
        this.tick(t.now);
        this.stage.touch();
      } else {
        this.index = +$('frame').value;
        this.fetch();
      }
    };
    $('last').onclick = () => {
      this.pause();
      if (this.clock === 'film') {
        const t = this.stage.reel;
        t.now = t.time.at(-1);
        this.tick(t.now);
        this.stage.touch();
      } else {
        this.index = -1;
        this.fetch();
      }
    };
    $('play').onclick = () => (this.playing ? this.pause() : this.play());
    document.addEventListener('seek', (e) => this.seek(e.detail));
    $('rate').onchange = () => {
      if (this.stage.reel) this.stage.reel.rate = +$('rate').value;
    };
    $('fit').onclick = () => {
      this.stage.stopTour();
      this.stage.home();
    };
    $('expand').onclick = () => {
      const on = !pressed('expand');
      setPressed('expand', on);
      $('display').classList.toggle('full', on);
      document.body.classList.toggle('stageFull', on);
      this.fitHeight();
    };
    $('ruler').onclick = () => {
      const on = !pressed('ruler');
      setPressed('ruler', on);
      this.measure = on ? [] : null;
      $('overlay').classList.toggle('aim', on);
      if (on) this.nudge('測りたい2か所を順に押してください');
      this.stage.touch();
    };
    $('tour').onclick = () => this.tour();
    $('endTour').onclick = () => this.stage.guide?.stop();
    addEventListener(
      'keydown',
      (e) => {
        if (e.key !== 'Escape' || !this.stage.guide) return;
        this.stage.guide.stop();
        e.preventDefault();
        e.stopPropagation();
      },
      true,
    );
    $('views').onclick = () => togglePopover($('views'), () => this.viewMenu());
    $('legend').onclick = () => togglePopover($('legend'), () => this.colorMenu());
    $('camera').onclick = () => togglePopover($('camera'), () => this.pictureMenu());
    $('compare').onclick = () => (this.other ? this.compare(null) : togglePopover($('compare'), () => this.compareMenu()));
    document.addEventListener('keydown', (e) => {
      if (e.defaultPrevented || document.querySelector('dialog[open]')) return;
      if (e.key === 'Escape' && pressed('expand')) $('expand').click();
      if (e.key === ' ' && this.clock && (e.target === document.body || e.target === $('overlay'))) {
        e.preventDefault();
        $('play').click();
      }
    });
    new ResizeObserver(() => this.fitHeight()).observe($('display'));
    // The first figure reaches its height gradually, so compare the scales again then.
    $('viewport').addEventListener('transitionend', (e) => e.propertyName === 'height' && requestAnimationFrame(() => this.scaleNote()));
  }
  clear() {
    this.token++;
    this.pause();
    clearTimeout(this.debounce);
    this.source = this.arr = this.clock = null;
    this.pins = [];
    this.view = null;
    this.compare(null);
    this.stage.clear();
    if (pressed('expand')) $('expand').click();
    if (pressed('ruler')) $('ruler').click();
    show('probe', false);
    show('player', false);
  }
  async show(row, data, spec) {
    this.clear();
    const token = this.token;
    const s = (this.source = new Source(row, data));
    this.row = row;
    this.data = data;
    this.dimensionless = Boolean(data.impact || data.arc);
    this.index = -1;
    this.range = {};
    const model = row.case.model;
    this.nameAxes(Boolean(data.arc));
    this.setAxis(data.arc ? 'x' : 'z');
    setPressed('followLiquid', false);
    $('slice').max = this.dimensionless ? 1000000000 : 1000;
    $('slice').value = $('slice').max * (data.arc ? 0.42 : 0.5);
    fillRange($('slice'));
    $('field').replaceChildren();
    for (const [k, label] of data.fields) option($('field'), fieldName(k, label, data.arc), k);
    if (model === 'shock' && data.dim === 2) option($('field'), '密度の縞（シュリーレン）', 'schlieren');
    // Pressure shows the sound that the vortex sends out.
    const first = model === 'shock' && s.p.case === 'vortex' ? 'pressure' : spec.default_field;
    $('field').value = data.fields.some((a) => a[0] === first) ? first : data.fields[0][0];
    const force = forceOf(row, data);
    this.stage.force = force;
    const flat = !this.stage.cinema?.ok;
    const list = data.arc
      ? flat ? ['section'] : ['stack', 'section']
      : !this.stage.gl || (flat && this.dimensionless) || (flat && data.dim === 1)
      ? ['custom']
      : flat
      ? [data.dim === 3 ? 'slice' : 'flat']
      : data.impact
      ? ['lane', 'custom']
      : data.dim === 1
      ? ['lane']
      : model === 'water'
        ? ['tank', 'slice']
        : data.dim === 3
          ? ['space', 'slice']
          : this.stage.gl && (['aero', 'pipe', 'thermal'].includes(model) || s.angle)
            ? ['space', 'flat', 'relief']
            : ['relief', 'flat'];
    if (flat && !this.told) {
      this.told = true;
      toast('この環境では光のついた立体の図を描けないので、平面の図で表示します。');
    }
    this.modes = list;
    show('modeBox', list.length > 1);
    segmented($('modes'), list.filter((k) => modeNames[k]).map((k) => [k, modeNames[k][0], modeNames[k][1]]), list[0], (k) => this.setView(k));
    for (const b of $('modes').querySelectorAll('button')) b.dataset.mode = b.dataset.key;
    Object.assign(this.stage.layers, {
      tracers: false,
      silk: true,
      ties: true,
      // Heat shows as colour, so a heated pipe starts with its section.
      smoke: list[0] === 'space' && !data.arc && !(model === 'thermal' && data.dim === 3),
      lines: false,
      contour: false,
      mesh: false,
      slice: list[0] === 'space' && (data.dim === 2 || (model === 'thermal' && data.dim === 3)),
      haze: false,
      iso: false,
      // The colours behind a plane flow come first, one scale at a time.
      surface: model === 'aero' && data.dim === 3,
      force: model === 'aero',
    });
    if (this.dimensionless) this.stage.layers.lines = false;
    try {
      await s.skin();
      if (token !== this.token) return;
      await this.setView(list[0]);
      if (!row.preview) setTimeout(() => this.source === s && this.savePreview(row), 900);
    } catch (e) {
      if (this.source === s) this.error(e);
    }
  }
  async setView(key) {
    if (!this.source) return;
    const going = this.playing && this.clock === 'film';
    // Over a landscape of values, particles show where the flow goes.
    if (key !== this.view) this.stage.layers.tracers = key === 'relief' && this.source.model !== 'shock';
    this.view = key;
    this.pause();
    this.pins = [];
    if (pressed('ruler')) $('ruler').click();
    this.setClock();
    this.fitHeight();
    this.controls();
    if (this.other) this.other.stage.clear();
    await this.fetch();
    if (going && this.view === key && this.clock === 'film' && !this.playing) this.play();
  }
  // The vortex run can be played in every field that one state holds.
  get plays() {
    return this.source.model === 'shock' && this.source.p.case === 'vortex' && this.field !== 'interaction' && Boolean(this.stage.gl);
  }
  setClock() {
    const film = ['tank', 'lane', 'stack'].includes(this.view) || this.plays,
      frames = this.data.frames?.length,
      clock = film ? 'film' : frames ? 'frames' : null;
    if (clock === this.clock && clock) return;
    const reel = this.clock === 'film' && this.stage.reel;
    this.clock = clock;
    show('player', Boolean(clock));
    show('rate', film);
    $('rate').replaceChildren();
    $('rate').parentElement.hidden = !film;
    if (clock === 'frames') {
      $('frame').max = frames - 1;
      // Stay at the moment that was on the screen. The last state is the one
      // with the full resolution.
      const near = reel ? this.nearest(reel.now) : -1;
      this.index = near === frames - 1 ? -1 : near;
    }
  }
  // Give wide, flat scenes a shorter frame so no empty band is left.
  fitHeight() {
    const box = $('viewport');
    if (!this.source || pressed('expand')) return void (box.style.height = $('second').style.height = '');
    const w = box.clientWidth,
      deep = ['space', 'tank', 'lane', 'stack', 'relief'].includes(this.view),
      // Two figures share the height of the window.
      limit = this.other && deep ? clamp((innerHeight - 100) / 2, 300, 700) : clamp(innerHeight * (deep ? 0.68 : 0.64), 360, 900);
    let tall = limit;
    const pad = this.stage.pads,
      wide = w - pad.l - pad.r,
      rest = pad.t + pad.b;
    if (['flat', 'slice'].includes(this.view) && this.arr) {
      const f = this.stage.flat;
      const [a, b] = f && f.angle ? [1, 0.9] : [this.arr.x.at(-1) - this.arr.x[0], this.arr.y.at(-1) - this.arr.y[0]];
      tall = clamp((wide * b) / a + rest, 360, limit);
    } else if (this.view === 'custom' || this.view === 'section') {
      const a = this.arr;
      tall = !this.dimensionless || !a ? 460 : clamp((wide * (a.y.at(-1) - a.y[0])) / (a.x.at(-1) - a.x[0]) + rest, 380, limit);
    }
    const plane = ['flat', 'slice'].includes(this.view);
    if (this.other && !plane && !deep) tall = Math.max(320, tall * 0.8);
    box.style.height = Math.round(tall) + 'px';
    // Same drawn size in both figures.
    const thin = this.other && plane ? this.other.stage.pads : pad;
    $('second').style.height = Math.round(tall - rest + thin.t + thin.b) + 'px';
    if (this.clock) this.drawSpark();
  }
  controls() {
    const { view, data } = this;
    const deep = data.dim === 3;
    const slicing = ['slice', 'section'].includes(view) || (view === 'space' && deep && this.stage.layers.slice) || (view === 'custom' && deep);
    show('planeBox', slicing);
    show('followLiquid', Boolean(data.impact) && view === 'custom');
    show('tour', ['space', 'tank', 'lane', 'stack'].includes(view) || (view === 'relief' && this.clock === 'film'));
    show('views', ['space', 'tank', 'relief', 'lane', 'stack'].includes(view));
    show('ruler', ['flat', 'slice'].includes(view));
    show('compare', !['custom', 'section', 'lane'].includes(view) && !data.arc);
    $('field').closest('.sel')?.toggleAttribute('hidden', view === 'tank');
    $('field').closest('.glass').hidden = view === 'tank';
    this.layerChips();
  }
  layerChips() {
    const box = $('layers'),
      { data } = this,
      { layers } = this.stage;
    const body = this.source.body;
    const list = (layersFor[this.view] || []).filter((k) => {
      if (k === 'mesh') return Boolean(body?.edges);
      if (k === 'lid') return this.dimensionless;
      if (k === 'ties' && !['lane', 'stack'].includes(this.view)) return this.plays;
      if (k === 'silk') return Boolean(this.arr?.velocity) && this.field !== 'schlieren';
      if (k === 'iso' || k === 'haze') return data.dim === 3;
      if (k === 'force') return Boolean(this.stage.force);
      if (k === 'surface') return Boolean(body?.xyz || this.source.solid) && this.source.model === 'aero';
      if (k === 'tracers' || k === 'lines') return this.view === 'space' || Boolean(this.arr?.velocity);
      return true;
    });
    box.replaceChildren();
    for (const k of list) {
      const [name, tip] = layerNames[k === 'smoke' && !body ? 'dye' : k === 'slice' && data.dim === 2 ? 'back' : k === 'ties' && this.view === 'stack' ? 'sheets' : k];
      const b = el('button', name);
      if (k === 'lines' || k === 'mesh') b.id = k;
      b.dataset.layer = k;
      b.dataset.tip = tip;
      b.setAttribute('aria-pressed', String(layers[k]));
      b.onclick = () => {
        layers[k] = !layers[k];
        b.setAttribute('aria-pressed', String(layers[k]));
        // White smoke in front of a coloured section would change its colours.
        // Smoke and streamlines tell the same, so one of them is enough.
        if (this.view === 'space' && layers[k]) {
          if (k === 'smoke') layers.haze = layers.iso = layers.lines = false;
          else if (['haze', 'iso', 'lines'].includes(k) || (k === 'slice' && data.dim === 3)) layers.smoke = false;
        }
        // Behind a plane flow the section is a backdrop. Elsewhere it would
        // cut through the smoke.
        if (data.dim === 3 && layers.smoke) layers.slice = false;
        if (this.view === 'space' && layers.slice) this.moveSlice();
        if (this.other) this.other.stage.touch();
        this.controls();
        this.legends();
        this.stage.touch();
      };
      box.append(b);
    }
    // The two layers with an amount bring their slider along.
    for (const [k, key, label] of [
      ['haze', 'haze', '濃さ'],
      ['iso', 'level', '面の値'],
    ]) {
      if (this.view !== 'space' || !layers[k]) continue;
      const s = el('input', null, 'mini');
      Object.assign(s, { type: 'range', min: 2, max: 98, value: this.stage.look[key] * 100 });
      s.setAttribute('aria-label', label);
      s.dataset.tip = label;
      fillRange(s);
      s.oninput = () => {
        this.stage.look[key] = s.value / 100;
        fillRange(s);
        this.legends();
        this.stage.touch();
        this.other?.stage.touch();
      };
      box.querySelector('[data-layer=' + k + ']').after(s);
    }
    box.hidden = !list.length;
  }
  // The three section directions in words. In a pile of layers the shock runs
  // along the line of sight instead of from left to right.
  nameAxes(pile = false) {
    const names = pile ? { x: '正面', z: '上', y: '横' } : { z: '横', y: '上', x: '正面' };
    this.axisSeg = segmented($('axes'), Object.entries(names), $('axis').value, (k) => {
      $('axis').value = k;
      this.axisChanged();
    });
  }
  setAxis(k) {
    $('axis').value = k;
    this.axisSeg.set(k);
  }
  axisChanged() {
    setPressed('followLiquid', false);
    this.axisSeg.set($('axis').value);
    this.pins = [];
    if (this.view === 'space') return this.moveSlice();
    this.stage.home();
    this.fetch();
  }
  moveSlice() {
    const axis = $('axis').value,
      { look } = this.stage;
    // The section of a plane flow stands behind it, as a backdrop.
    const at = this.stage.space?.plane ? 0 : $('slice').value / $('slice').max;
    look.slice = { axis: this.stage.space?.plane ? 'z' : axis, at };
    const s = this.stage.space;
    if (s) {
      const k = 'xyz'.indexOf(axis);
      setText('at', axis + ' ' + fmt(s.lo[k] + at * (s.hi[k] - s.lo[k]), 4) + (this.dimensionless ? '' : ' m'));
    }
    this.stage.touch();
    if (this.other) {
      this.other.stage.look.slice = { ...look.slice };
      this.other.stage.touch();
    }
  }

  // ---- loading -----------------------------------------------------------
  busy(text) {
    setText('notice', text);
    $('notice').className = 'busy';
    show('notice');
  }
  error(err) {
    this.pause();
    setText('notice', err.message);
    $('notice').className = 'bad';
    show('notice');
  }
  async fetch() {
    const token = ++this.token;
    if (!this.source) return;
    const later = setTimeout(() => token === this.token && !this.playing && this.busy('読み込んでいます'), 160);
    try {
      await this.load(this.stage, this.source, () => token === this.token);
      if (token !== this.token) return;
      if (this.other) {
        await this.load(this.other.stage, this.other.source, () => token === this.token);
        if (token !== this.token) return;
        this.share();
      }
      show('notice', false);
      this.legends();
      this.controls();
    } catch (e) {
      if (token === this.token) this.error(e);
    } finally {
      clearTimeout(later);
    }
  }
  get field() {
    return $('field').value;
  }
  meta(field = this.field) {
    if (field === 'schlieren') return ['schlieren', '密度の縞', ''];
    const [k, name, unit] = this.data.fields.find((a) => a[0] === field) || ['', '', ''];
    return [k, fieldName(k, name, this.data.arc), unit];
  }
  // Words on the flat figure, where a shape alone does not say what it is.
  notes({ row, model }) {
    const p = row.case.parameters;
    if (model !== 'shock' || p.case !== 'wedge') return [];
    const beta = this.data.metrics.find((m) => m[0] === 'beta')?.[3],
      L = p.length ?? 1;
    const slope = Math.tan(((beta - p.angle) * Math.PI) / 180);
    return [
      ['くさび', [0.78 * L, -0.085 * L], 'center'],
      ...(slope > 0 ? [['衝撃波 ' + fmt(beta, 3) + '°', [0.55 * L, 0.55 * L * slope + 0.075 * L], 'right']] : []),
    ];
  }
  // Names in the 3D view of the wedge: the shock, and the speed before and
  // behind it.
  signs({ front, angle }, { lo, hi }) {
    const get = (k) => this.data.metrics.find((m) => m[0] === k)?.[3],
      z = hi[2],
      at = front[Math.round(0.72 * (front.length - 1))],
      times = (v) => '音速の ' + fmt(v, 3) + ' 倍';
    return [
      { text: '衝撃波 ' + fmt(get('beta'), 3) + '°', at: [...at, z], shift: [-64, -52] },
      { text: times(this.source.p.mach), at: [lo[0] * 0.62, 0.86 * hi[1], z] },
      { text: times(get('m2')), at: [0.8 * hi[0], 0.8 * hi[0] * Math.tan(angle) + 0.12 * hi[1], z] },
    ].filter((s) => !/undefined|NaN/.test(s.text));
  }
  // Colours for a field: the user's fixed range, or the range of the data.
  tones(field, values) {
    const own = this.range[field] || {};
    const auto = field === 'schlieren' ? { lo: 0, hi: 1, scale: 'gray' } : rangeOf(field, values) || { lo: 0, hi: 1, scale: 'mist' };
    this.auto = auto;
    return { lo: own.lo ?? auto.lo, hi: own.hi ?? auto.hi, scale: own.scale ?? auto.scale };
  }
  async load(stage, source, alive) {
    const { view, field } = this,
      main = stage === this.stage;
    if (view === 'tank') return this.loadTank(stage, source, alive);
    if (view === 'lane') return this.loadLane(stage, source, alive);
    if (view === 'stack') return this.loadStack(stage, source, alive);
    if (view === 'space') {
      const names = [...new Set([field, 'ux', 'uy', 'uz'])],
        plane = this.data.dim === 2;
      const got = plane ? await source.block(names) : await source.volume(names);
      const [values, ux, uy, uz] = [field, 'ux', 'uy', 'uz'].map((k) => got[names.indexOf(k)]);
      const body = plane ? source.solid : await source.skin();
      if (!alive()) return;
      if (stage.mode !== 'space') {
        const { axes, duct } = source;
        const lo = axes.map((a) => a[0]),
          hi = axes.map((a) => a.at(-1));
        stage.setSpace({ axes, velocity: [ux, uy, uz], body, duct, plane, front: source.front, seeds: seedPoints({ lo, hi, body, duct }) });
        if (body && source.model === 'aero') {
          const r = rangeOf('pressure', body.pressure.filter((v) => v !== Math.fround(NONE)));
          stage.space.surfaceRange = stage.space.ownRange = [r.lo, r.hi];
        }
        if (body) stage.setAir(source.air());
        stage.space.wall = plane && source.model === 'thermal' ? 'temperature' : 'pressure';
      }
      if (source.front) stage.space.labels = this.signs(source, stage.space);
      stage.space.skinField = source.model === 'thermal' && stage.space.wall === field;
      stage.color = this.tones(field, values);
      stage.setVolume(values, this.auto);
      if (main) {
        this.arr = null;
        this.moveSlice();
      }
      return;
    }
    const axis = $('axis').value;
    const q = {
      field: field === 'schlieren' ? 'density' : field,
      axis,
      position: $('slice').value / $('slice').max,
      frame: this.index,
    };
    const track = this.data.impact && axis === 'x' && pressed('followLiquid');
    if (track) q.track = 'liquid';
    if (view === 'custom' || view === 'section') return this.loadCustom(stage, source, q, alive);
    this.setClock();
    const film = this.plays && (await this.reelFor(stage, source, q, alive));
    if (!alive()) return;
    let arr = film ? film.arr : await source.plane(q);
    if (!alive()) return;
    if (field === 'schlieren') arr = schlieren(arr);
    const around = await source.surrounds(axis, arr.m.height);
    if (!alive()) return;
    stage.color = this.tones(field, film ? film.reel.film.sample(film.reel.field) : arr.values);
    const mode = view === 'relief' ? 'relief' : 'flat';
    const key = [source.row.id, axis, view === 'slice' ? arr.m.height : ''].join();
    const fresh = stage.flat?.key !== key;
    const camera = stage.mode === mode && { goal: { ...stage.goal }, cam: { ...stage.cam } };
    const was = stage.mode;
    stage.notes = this.notes(source);
    stage.setPlane(arr, { key, mode: was === 'relief' || was === 'flat' ? was : 'flat', reel: film?.reel, ...around });
    // Streaks would read as waves in a picture made of stripes.
    stage.flat.plain = field === 'schlieren';
    if (fresh && camera && view === 'slice') Object.assign(stage, { goal: camera.goal, cam: camera.cam });
    stage.setMode(mode);
    this.unitOf(stage, this.meta()[2]);
    if (stage.gl && fresh && view !== 'slice') stage.linesStale = true;
    if (main) {
      this.arr = arr;
      this.afterPlane(arr.m, axis);
      if (fresh) this.fitHeight();
      if (film && fresh) this.startReel(film.reel.time.at(-1) - film.reel.time[0], 9);
    }
  }
  // How the numbers beside a figure are written: temperatures in ℃.
  unitOf(stage, unit) {
    stage.zero = unit === 'K' ? 273.15 : 0;
    stage.say = (v) => fmt(shown(v, unit)[0], 3);
  }
  // The plane of a run with times: an array that is filled for every picture.
  async reelFor(stage, source, q, alive) {
    const first = await source.plane(q),
      words = '波と渦の動きを用意しています';
    if (!alive()) return null;
    if (!source.film2) this.busy(words);
    const film = await source.reel([...new Set([q.field, 'ux', 'uy'])], first, (share) => {
      if (alive() && share) this.busy(words + ' ' + Math.floor(100 * share) + '%');
      return alive();
    });
    if (!film || !alive()) return null;
    const arr = { ...first, values: first.values.slice(), velocity: first.velocity.map((a) => a.slice()) },
      L = source.p.length;
    film.net();
    return {
      arr,
      reel: {
        film,
        field: q.field,
        time: film.time,
        now: film.time[0],
        loop: true,
        tint: this.field === 'schlieren' ? schlieren : null,
        names: (t) => [
          ['衝撃波', [0.5 * L, 0.21 * L], 'center', [-74, -40]],
          ['渦', film.core(t), 'center', [66, -58]],
        ],
      },
    };
  }
  afterPlane(m, axis) {
    if (this.clock === 'film') return void setText('at', '');
    setText('at', m.height == null ? '' : axis + ' ' + fmt(m.height, 4) + (this.dimensionless ? '' : ' m') + (m.trace ? ' · ' + m.trace : ''));
    if (this.clock !== 'frames') return;
    const list = this.data.frames,
      i = this.index >= 0 ? this.index : list.length - 1;
    $('frame').value = i;
    fillRange($('frame'));
    setText(
      'time',
      (this.dimensionless ? 't = ' : '') +
        fmt(list[i][1], 5) +
        (this.dimensionless ? '' : ' 秒'),
    );
    // The last moment is drawn from every saved point.
    $('time').dataset.full = String(this.index < 0);
    if (this.data.impact) syncImpact(list[i][1]);
    else this.hooks.time?.(list[i][1]);
  }
  // Nondimensional impact sections and the one-dimensional shock tube.
  async loadCustom(stage, source, q, alive) {
    const bytes = await source.raw(q);
    if (!alive()) return;
    const a = planeForCanvas(bytes, (field, values) => this.tones(field, values)),
      { colors } = a;
    this.arr = a;
    stage.color = colors;
    if (this.data.impact && q.track) {
      const [l, r] = a.m.normalRange;
      $('slice').value = clamp((a.m.height - l) / (r - l), 0, 1) * $('slice').max;
      fillRange($('slice'));
    }
    this.afterPlane(a.m, q.axis);
    const tube = this.data.dim === 1;
    this.fitHeight();
    stage.setCustom((env, cam) => {
      if (tube) return this.drawTube(env, a, colors, stage.bare);
      const pick = drawPlane(env, a, {
        ...cam,
        dimensionless: true,
        lines: stage.layers.lines,
        pads: stage.pads,
        cover: stage.bare,
        radius: this.data.arc && source.p.radius,
      });
      return (x, y) => {
        const r = pick(x, y);
        return r && { text: r.position, value: r.value, vector: r.component };
      };
    });
  }
  // A shock tube: coloured bar on top, the same values as a curve below.
  drawTube({ c, w, h }, a, { lo, hi, scale }, bare = false) {
    const table = lut(scale),
      n = a.w;
    const left = bare ? 0 : 92,
      right = bare ? w : w - 34,
      top = bare ? 0 : 102,
      bar = bare ? h * 0.42 : 54,
      base = bare ? h : h - 122,
      peak = top + bar + (bare ? h * 0.1 : 30);
    const span = a.x[n - 1] - a.x[0];
    const X = (x) => left + ((x - a.x[0]) / span) * (right - left);
    const low = Math.min(lo, lo > 0 && lo < 0.5 * hi ? 0 : lo),
      high = hi + 0.04 * (hi - low);
    const Y = (v) => base - ((v - low) / (high - low || 1)) * (base - peak);
    const tone = (v) => {
      const k = 4 * Math.round(255 * clamp((v - lo) / (hi - lo || 1), 0, 1));
      return 'rgb(' + table[k] + ',' + table[k + 1] + ',' + table[k + 2] + ')';
    };
    // One gradient with a stop at every sample serves the bar and the area.
    const fill = c.createLinearGradient(left, 0, right, 0);
    for (let i = 0; i < n; i++) fill.addColorStop(i / (n - 1), tone(a.values[i]));
    c.fillStyle = fill;
    c.beginPath();
    c.roundRect(left, top, right - left, bar, bare ? 0 : 10);
    c.fill();
    c.beginPath();
    for (let i = 0; i < n; i++) c.lineTo(X(a.x[i]), Y(a.values[i]));
    c.strokeStyle = '#fff';
    c.lineWidth = 2.5;
    c.lineJoin = 'round';
    c.stroke();
    c.lineTo(right, base);
    c.lineTo(left, base);
    c.globalAlpha = 0.6;
    c.fillStyle = fill;
    c.fill();
    c.globalAlpha = 1;
    if (bare) return null;
    c.font = '14px -apple-system, "Hiragino Sans", system-ui, sans-serif';
    c.fillStyle = 'rgba(238,238,243,.82)';
    c.textBaseline = 'middle';
    c.textAlign = 'right';
    for (let k = 0; k <= 3; k++) {
      const v = low + ((hi - low) * k) / 3;
      c.fillText(fmt(v, 4), left - 12, Y(v));
    }
    c.textAlign = 'center';
    c.textBaseline = 'top';
    const L = this.source.p.length;
    for (let k = 0; k <= 4; k++) {
      const x = (L * k) / 4;
      c.fillText(fmt(x, 4) + (k === 4 ? ' m' : ''), clamp(X(x), left, right), base + 11);
    }
    // The diaphragm separating the two gases before the start.
    const mid = X(L / 2);
    c.setLineDash([4, 4]);
    c.strokeStyle = 'rgba(255,255,255,.5)';
    c.lineWidth = 1;
    c.beginPath();
    c.moveTo(mid, top - 6);
    c.lineTo(mid, base);
    c.stroke();
    c.setLineDash([]);
    c.textBaseline = 'alphabetic';
    c.fillText('仕切りがあった所', mid, top - 14);
    this.stage.project = ([x]) => [X(x), top + bar / 2];
    return (x) => {
      if (x < left || x > right) return null;
      const i = clamp(Math.round(((x - left) / (right - left)) * (n - 1)), 0, n - 1);
      return { text: 'x ' + fmt(a.x[i], 5) + ' m', value: a.values[i], mark: [X(a.x[i]), Y(a.values[i])] };
    };
  }
  async loadTank(stage, source, alive) {
    const main = stage === this.stage;
    const words = '水面の動きを用意しています';
    if (!source.movie && main) this.busy(words);
    const film = await source.film((share) => {
      if (!alive()) return false;
      if (main && share) this.busy(words + ' ' + Math.floor(100 * share) + '%');
      return true;
    });
    if (!film || !alive()) return;
    await Promise.all([film.want(film.time[0], 6), film.load(film.count - 1)]);
    if (!alive()) return;
    // The water carries more colour where it ends as a thin film.
    const ink = clamp(0.055 / film.depth(film.count - 1), 1, 16);
    if (stage.mode !== 'tank') {
      const L = source.p.length,
        end = film.time.at(-1) - film.time[0];
      stage.setTank({
        movie: film,
        size: film.size,
        time: film.time,
        box: [L, L / 4, L],
        // Lines on the floor every 1, 2 or 5 steps of a round length.
        tiles: L / nice(L / 20),
        ink,
        radii: [source.p.a, source.p.b],
        tracks: film.tracks,
        loop: true,
        rate: 1,
        // A column in the corner is seen best from that corner.
        yaw: source.p.mode === 'cylinder' ? -2.32 : undefined,
        playing: false,
      });
      if (main) this.startReel(end, 6);
    }
  }
  // The waves of a tube or of the three materials.
  async loadLane(stage, source, alive) {
    const { field } = this,
      main = stage === this.stage,
      words = '波の動きを用意しています';
    if (!source.waves && main) this.busy(words);
    const film = await source.lane([...new Set([field, 'density', 'ux'])], (share) => {
      if (!alive()) return false;
      if (main && share) this.busy(words + ' ' + Math.floor(100 * share) + '%');
      return true;
    });
    if (!film || !alive()) return;
    const blocks = film.blocks.get(field),
      ends = blocks.map((b) => rangeOf(field, b)).filter(Boolean),
      all = [Math.min(...ends.map((r) => r.lo)), Math.max(...ends.map((r) => r.hi))];
    stage.color = this.tones(field, all);
    const { lo, hi } = this.auto,
      flat = !(hi > lo),
      unit = this.meta()[2];
    // The graph starts from zero where zero is near.
    const low = lo > 0 && lo < 0.5 * hi ? 0 : lo;
    const first = stage.mode !== 'lane';
    if (film.solid && (first || stage.lane.field !== field)) stage.layers.lid = film.varies(field);
    stage.setLane({
      film,
      field,
      base: lo,
      unit: flat ? 1 : hi - lo,
      low: flat ? lo - 1 : low,
      high: flat ? lo + 1 : hi + 0.04 * (hi - low),
      dense: film.dense(),
      loop: true,
      length: this.dimensionless ? '' : 'm',
    });
    this.unitOf(stage, unit);
    if (first && main) this.startReel(film.time.at(-1) - film.time[0], 8);
  }
  async loadStack(stage, source, alive) {
    const { field } = this,
      film = await source.layers([...new Set([field, 'density', 'ux'])]);
    if (!alive()) return;
    stage.color = this.tones(field, film.blocks.get(field));
    const { lo, hi } = this.auto,
      flat = !(hi > lo),
      low = lo > 0 && lo < 0.5 * hi ? 0 : lo,
      first = stage.mode !== 'stack';
    if (first) stage.layers.lid = false;
    stage.setStack({
      film,
      field,
      base: lo,
      unit: flat ? 1 : hi - lo,
      low: flat ? lo - 1 : low,
      high: flat ? lo + 1 : hi + 0.04 * (hi - low),
      loop: true,
    });
    this.unitOf(stage, this.meta()[2]);
    if (first && stage === this.stage) this.startReel(film.time.at(-1) - film.time[0], 8);
  }
  // Play from the start, at a pace that lasts about `seconds`.
  startReel(length, seconds) {
    const t = this.stage.reel,
      list = $('rate');
    list.replaceChildren();
    if (this.dimensionless) {
      for (const [name, k] of [
        ['とてもゆっくり', 4],
        ['ゆっくり', 2],
        ['ふつうの速さ', 1],
        ['速く', 0.5],
      ])
        option(list, name, length / seconds / k);
      t.rate = length / seconds;
    } else {
      const options = [];
      for (let p = -6; p <= 0; p++) for (const k of [1, 2, 5]) options.push(+(k * 10 ** p).toPrecision(1));
      options.splice(options.indexOf(5));
      const best = options.reduce((a, b) => (Math.abs(Math.log(length / b / seconds)) < Math.abs(Math.log(length / a / seconds)) ? b : a));
      const slow = (n) => (n >= 1e4 ? n / 1e4 + '万分の1' : '1/' + n);
      for (const r of options)
        if (r >= best / 12 && r <= best * 12)
          option(list, r === 1 ? '実際の速さ' : r < 1 ? slow(Math.round(1 / r)) + ' の速さ' : r + ' 倍の速さ', r);
      t.rate = best;
    }
    list.value = String(t.rate);
    $('frame').max = 1000;
    t.now = t.time[0];
    this.tick(t.now);
    this.play();
  }
  tick(t) {
    const reel = this.stage.reel;
    if (this.clock !== 'film' || !reel) return;
    const { time } = reel,
      end = time.at(-1);
    $('frame').value = (1000 * (t - time[0])) / (end - time[0] || 1);
    fillRange($('frame'));
    setText(
      'time',
      this.dimensionless ? 't = ' + t.toFixed(3) : end < 0.02 ? (1000 * t).toFixed(3) + ' ミリ秒' : t.toFixed(end < 1 ? 3 : 2) + ' 秒',
    );
    if (this.data.impact) syncImpact(t);
    else this.hooks.time?.(t);
    const other = this.other?.stage.reel;
    if (other) {
      other.now = Math.min(t, other.time.at(-1));
      this.other.stage.touch();
    }
  }
  // The saved state closest to a time.
  nearest(t) {
    const list = this.data.frames;
    return list.reduce((j, f, i) => (Math.abs(f[1] - t) < Math.abs(list[j][1] - t) ? i : j), 0);
  }
  // Show the time that was chosen in a diagram.
  seek(t) {
    if (!this.source) return;
    this.pause();
    if (this.clock === 'film' && this.stage.reel) {
      this.stage.reel.now = t;
      this.tick(t);
      this.stage.touch();
    } else if (this.clock === 'frames') {
      this.index = this.nearest(t);
      this.fetch();
    }
  }
  pause() {
    this.playing = false;
    clearTimeout(this.ticket);
    if (this.stage?.reel) this.stage.reel.playing = false;
    setIcon($('play').firstElementChild, 'play');
    $('play').setAttribute('aria-label', '再生');
  }
  async play() {
    if (!this.clock) return;
    this.playing = true;
    setIcon($('play').firstElementChild, 'pause');
    $('play').setAttribute('aria-label', '停止');
    if (this.clock === 'film') {
      const t = this.stage.reel;
      if (!t) return;
      if (t.now >= t.time.at(-1) - 1e-9) t.now = t.time[0];
      t.playing = true;
      return this.stage.touch();
    }
    const next = async () => {
      if (!this.playing) return;
      this.index = (this.index + 1) % this.data.frames.length;
      await this.fetch();
      if (this.playing) this.ticket = setTimeout(next, this.dimensionless ? 150 : 260);
    };
    await next();
  }
  // The load history drawn behind the time slider.
  drawSpark() {
    const c = $('spark');
    const load = this.source?.model === 'water' && this.data.curves[0]?.data;
    c.hidden = !load;
    if (load) spark(c, load);
  }

  // ---- reading values ----------------------------------------------------
  hover(x, y) {
    if (this.stage.guide) return;
    const r = this.stage.pick?.(x, y);
    show('probe', Boolean(r));
    show('needle', Boolean(r) && !r?.surface);
    if (!r) return;
    const [, name, unit] = r.surface ? ['', '表面の圧力', 'Pa'] : this.meta();
    const box = $('probe');
    box.replaceChildren(
      el('b', Number.isFinite(r.value) ? say(r.value, unit, 5) : '領域の外'),
      el('span', name),
      el('small', r.text || this.place(r.at)),
    );
    if (r.vector?.every(Number.isFinite))
      box.append(el('small', '流速 ' + (this.dimensionless ? fmt(Math.hypot(...r.vector), 4) : si(Math.hypot(...r.vector), 'm/s'))));
    const w = $('viewport').clientWidth;
    box.style.left = clamp(x + 16, 4, w - box.offsetWidth - 6) + 'px';
    box.style.top = (y > box.offsetHeight + 24 ? y - box.offsetHeight - 14 : y + 18) + 'px';
    const { lo, hi } = this.stage.color;
    $('needle').style.left = 100 * clamp((r.value - lo) / (hi - lo || 1), 0, 1) + '%';
  }
  place(at) {
    const names = at.length === 3 ? 'xyz' : this.arr?.m.axes || 'xy';
    return at.map((v, i) => names[i] + ' ' + fmt(v, 4)).join('  ') + (this.dimensionless ? '' : ' m');
  }
  leave() {
    show('probe', false);
    show('needle', false);
  }
  click(x, y) {
    const { stage } = this;
    if (this.measure) {
      const at = stage.mode === 'flat' && stage.sheet().from(x, y);
      if (!at) return;
      if (this.measure.length === 2) this.measure = [];
      this.measure.push(at);
      return stage.touch();
    }
    const near = this.pins.findIndex((p) => {
      const q = stage.project?.(p.at);
      return q && Math.hypot(q[0] - x, q[1] - y) < 14;
    });
    if (near >= 0) this.pins.splice(near, 1);
    else {
      const r = stage.pick?.(x, y);
      if (!r?.at || !Number.isFinite(r.value)) return;
      const at = [...r.at];
      if (stage.mode === 'relief') at.push(stage.lifter()(at[0], at[1]));
      this.pins.push({ at, value: r.value, unit: r.surface ? 'Pa' : this.meta()[2] });
      if (this.pins.length > 6) this.pins.shift();
    }
    stage.touch();
  }
  marks(c) {
    const { stage } = this;
    for (const p of this.pins) {
      const q = stage.project?.(p.at);
      if (!q) continue;
      c.beginPath();
      c.arc(q[0], q[1], 5, 0, 7);
      c.fillStyle = 'rgba(10,10,12,.7)';
      c.fill();
      c.beginPath();
      c.arc(q[0], q[1], 3.2, 0, 7);
      c.fillStyle = '#fff';
      c.fill();
      stage.chip(say(p.value, p.unit, 4), q[0] + 11, q[1] - 16);
    }
    if (this.measure?.length && stage.mode === 'flat') {
      const pts = this.measure.map((p) => stage.project(p));
      c.strokeStyle = c.fillStyle = '#fff';
      c.lineWidth = 1.6;
      c.beginPath();
      pts.forEach((p, i) => (i ? c.lineTo(...p) : c.moveTo(...p)));
      c.stroke();
      for (const p of pts) {
        c.beginPath();
        c.arc(p[0], p[1], 3.5, 0, 7);
        c.fill();
      }
      if (pts.length === 2) {
        const [a, b] = this.measure;
        stage.chip(fmt(Math.hypot(a[0] - b[0], a[1] - b[1]), 4) + ' m', (pts[0][0] + pts[1][0]) / 2, (pts[0][1] + pts[1][1]) / 2 - 16, 'center');
      }
    }
    if (stage.mode === 'tank' && !stage.bare) this.wallForce();
  }
  // Load on the right wall at the shown time, relative to its peak.
  wallForce() {
    const { stage, source } = this,
      load = this.data.curves[0]?.data;
    if (!load) return;
    const t = stage.tank.now;
    let k = 0;
    while (k < load.length - 1 && load[k + 1][0] <= t) k++;
    const peak = Math.max(...load.map((r) => r[1])),
      value = load[k][1];
    const L = source.p.length,
      at = [L, L * 0.05, L / 2];
    const a = stage.project(at),
      b = stage.project([L * (1 + 0.24 * clamp(value / (peak || 1), 0, 1)), at[1], at[2]]);
    if (!a || !b) return;
    const c = stage.c,
      n = Math.hypot(b[0] - a[0], b[1] - a[1]);
    if (n > 9) {
      const u = (b[0] - a[0]) / n,
        v = (b[1] - a[1]) / n;
      c.save();
      c.strokeStyle = c.fillStyle = '#fff';
      c.lineWidth = 3.5;
      c.lineCap = 'round';
      c.beginPath();
      c.moveTo(...a);
      c.lineTo(b[0] - u * 8, b[1] - v * 8);
      c.stroke();
      c.beginPath();
      c.moveTo(...b);
      c.lineTo(b[0] - u * 13 - v * 6, b[1] - v * 13 + u * 6);
      c.lineTo(b[0] - u * 13 + v * 6, b[1] - v * 13 - u * 6);
      c.fill();
      c.restore();
    }
    stage.chip('壁を押す力 ' + si(value, 'N'), (a[0] + b[0]) / 2, Math.max(a[1], b[1]) + 22, 'center');
  }
  nudge(text) {
    const box = $('nudge');
    box.textContent = text;
    box.hidden = false;
    clearTimeout(this.nudging);
    this.nudging = setTimeout(() => (box.hidden = true), 1700);
  }

  // ---- colour scale ------------------------------------------------------
  legends() {
    const { stage, view } = this,
      list = [];
    let own = null;
    if (view !== 'tank' && this.source) {
      const { layers } = stage;
      const [, name, unit] = this.meta();
      own = { name, unit, ...stage.color };
      const inside = view === 'space' && !(layers.slice || layers.haze || layers.iso);
      if (!inside) list.push(own);
      if (view === 'space') {
        const r = stage.space?.surfaceRange;
        if (r && layers.surface) list.push({ name: '表面の圧力', unit: 'Pa', lo: r[0], hi: r[1], scale: 'press' });
        if ((layers.lines || layers.tracers) && list.length < 2 && stage.space && !(list[0]?.name === '速さ'))
          list.unshift({ name: '流れの速さ', unit: this.dimensionless ? '' : 'm/s', lo: 0, hi: stage.space.grid.top, scale: 'mist' });
      }
    }
    this.scales = list;
    ['', '2'].forEach((k, i) => {
      const r = list[i];
      show('legend' + k, Boolean(r));
      if (!r) return;
      const stripes = this.field === 'schlieren' && r === own;
      setText('unit' + k, stripes ? '右下へ向かって密度が' : r.name + units(shown(0, r.unit)[1]));
      // Rounding residue at an end of the scale reads as about zero.
      const wide = Math.max(Math.abs(r.lo), Math.abs(r.hi));
      const end = (v) => (v && Math.abs(v) < 2e-3 * wide ? (Math.abs(v) < 1e-9 * wide ? '≈0' : '0') : fmt(shown(v, r.unit)[0], 3));
      setText('min' + k, stripes ? '薄くなる' : end(r.lo));
      setText('max' + k, stripes ? '濃くなる' : end(r.hi));
      $('scale' + k).style.background = gradient(r.scale);
    });
  }
  drawn() {
    const { stage } = this,
      { guide, c, width: w, height: hgt } = stage;
    guide?.subtitle(c, w, hgt);
    this.recorder?.();
    guide?.bars(c, w, hgt);
    const twin = this.other?.stage;
    if (!twin || twin.mode !== stage.mode) return;
    Object.assign(twin.goal, stage.goal);
    Object.assign(twin.cam, stage.cam);
    // While something plays, the clock moves the second figure.
    if (!stage.reel?.playing) twin.touch();
  }
  colorMenu() {
    const box = el('div', null, 'sheetMenu'),
      field = this.field,
      now = () => this.stage.color;
    const [, name, unit] = this.meta();
    box.append(el('p', '配色', 'optionTitle'));
    const row = el('div', null, 'swatches');
    for (const [key, s] of Object.entries(scales)) {
      const b = h('button', el('i'), el('span', s.name));
      b.firstChild.style.background = gradient(key);
      b.dataset.tip = s.note;
      b.setAttribute('aria-pressed', String(now().scale === key));
      b.onclick = () => {
        (this.range[field] ||= {}).scale = key;
        for (const o of row.children) o.setAttribute('aria-pressed', String(o === b));
        this.recolor();
      };
      row.append(b);
    }
    const zero = shown(0, unit)[0];
    box.append(row, el('p', '色の範囲 · ' + name + units(shown(0, unit)[1]), 'optionTitle'));
    const edit = (key) => {
      const i = el('input');
      Object.assign(i, { type: 'number', step: 'any', value: Number((now()[key] + zero).toPrecision(5)) });
      i.setAttribute('aria-label', key === 'lo' ? '下の端' : '上の端');
      i.onchange = () => {
        const v = i.valueAsNumber - zero;
        if (!Number.isFinite(v)) return;
        (this.range[field] ||= {})[key] = v;
        if (now().lo >= now().hi) return;
        this.recolor();
      };
      return i;
    };
    const lo = edit('lo'),
      hi = edit('hi');
    const auto = el('button', 'データに合わせる', 'soft');
    auto.onclick = () => {
      delete this.range[field];
      this.recolor();
      closePopover();
    };
    const line = h('div', lo, el('span', '〜'), hi);
    line.className = 'rangeRow';
    box.append(line, auto);
    return box;
  }
  recolor() {
    const own = this.range[this.field] || {};
    const next = { lo: own.lo ?? this.auto.lo, hi: own.hi ?? this.auto.hi, scale: own.scale ?? this.auto.scale };
    if (!(next.hi > next.lo)) return toast('上の端は下の端より大きくしてください。');
    this.stage.color = next;
    if (this.other) this.other.stage.color = next;
    if (['custom', 'section'].includes(this.view)) return void this.fetch();
    this.stage.lineList = this.view === 'relief' ? null : this.stage.lineList;
    this.stage.touch();
    this.other?.stage.touch();
    this.legends();
  }

  // A guided look at the result: slow moves with a sentence each.
  async tour(ended) {
    const { stage } = this;
    if (stage.guide || !this.source) return null;
    const list = shots(this);
    if (list.length < 2) return null;
    closePopover();
    if (this.other) await this.compare(null);
    stage.stopTour();
    this.leave();
    this.pause();
    // The distance fits the usual angle, whatever was chosen before.
    stage.home();
    stage.camera();
    const { reel } = stage;
    await reel?.movie?.want(reel.time[0], 12);
    stage.guide = new Director(this, list, () => {
      stage.guide = null;
      $('viewport').classList.remove('guided');
      ended?.();
      if (this.clock === 'film' && this.view) this.play();
      stage.touch();
    });
    $('viewport').classList.add('guided');
    $('viewport').scrollIntoView({ block: 'nearest', behavior: 'smooth' });
    stage.touch();
    return stage.guide;
  }

  // ---- menus -------------------------------------------------------------
  viewMenu() {
    const s = this.stage;
    const turn = (k) => () => {
      s.stopTour();
      s.turn(k);
    };
    const rows = [
      { label: '斜めから', icon: 'cube', act: () => (s.stopTour(), s.home()) },
      { label: this.data.arc ? '正面から' : '横から', act: turn('front') },
      { label: '上から', act: turn('top') },
    ];
    if (this.view !== 'relief' && !this.data.arc) rows.push({ label: '正面から', act: turn('side') });
    rows.push({ label: 'ゆっくり回す', icon: 'turn', on: Boolean(s.touring), act: () => s.tour() });
    return menu(rows);
  }
  pictureMenu() {
    const tour = !$('tour').hidden && shots(this);
    return menu([
      ...(tour.length ? [{ label: '見どころを動画で保存', note: Math.round(tour.reduce((sum, s) => sum + (s.hold || 5), 0)) + ' 秒 · 説明の文つき', icon: 'play', act: () => this.saveFilm(true) }] : []),
      { label: '画像で保存', note: 'PNG · 表示の2倍の細かさ', icon: 'camera', act: () => this.savePicture() },
      { label: '動画で保存', note: this.clock === 'film' ? '最初から最後まで' : '8秒間', icon: 'film', act: () => this.saveFilm() },
    ]);
  }
  fileName(ext) {
    return ($('title').textContent + '-' + (this.view === 'tank' ? '水面' : this.meta()[1])).replace(/[\\/:*?"<>|\s]+/g, '_') + '.' + ext;
  }
  // Compose the picture with its title and colour scale.
  compose(w, hgt, d) {
    const { stage } = this;
    const picture = stage.paint(w, hgt, d, false);
    const c = picture.getContext('2d');
    c.setTransform(d, 0, 0, d, 0, 0);
    this.caption(c, w, hgt);
    return picture;
  }
  caption(c, w, hgt) {
    const font = '-apple-system, "Hiragino Sans", system-ui, sans-serif';
    c.fillStyle = 'rgba(255,255,255,.92)';
    c.font = '600 18px ' + font;
    c.textAlign = 'left';
    c.textBaseline = 'alphabetic';
    c.fillText($('title').textContent, 20, 34);
    c.font = '14px ' + font;
    c.fillStyle = 'rgba(255,255,255,.72)';
    c.textAlign = 'right';
    c.fillText('KASUMI CAE', w - 20, 34);
    if (this.clock) {
      const rate = this.clock === 'film' && !this.dimensionless && $('rate').selectedOptions[0]?.textContent;
      c.fillText([$('time').textContent, rate].filter(Boolean).join(' · '), w - 20, hgt - 20);
      if (this.view === 'tank') return;
    }
    let x = 20;
    for (const k of ['', '2']) {
      if ($('legend' + k).hidden) continue;
      const g = c.createLinearGradient(x, 0, x + 220, 0),
        table = lut(this.scales[k ? 1 : 0].scale);
      for (let i = 0; i <= 16; i++) {
        const q = 4 * Math.round((i * 255) / 16);
        g.addColorStop(i / 16, 'rgb(' + table[q] + ',' + table[q + 1] + ',' + table[q + 2] + ')');
      }
      c.fillStyle = g;
      c.fillRect(x, hgt - 26, 220, 9);
      c.fillStyle = 'rgba(255,255,255,.88)';
      c.textAlign = 'left';
      c.fillText($('unit' + k).textContent + '   ' + $('min' + k).textContent + ' 〜 ' + $('max' + k).textContent, x, hgt - 36);
      x += 280;
    }
  }
  savePicture() {
    const box = $('viewport');
    this.compose(box.clientWidth, box.clientHeight, 2 * Math.min(2, devicePixelRatio || 1)).toBlob((b) => {
      download(b, this.fileName('png'));
      toast('画像を保存しました。');
    }, 'image/png');
  }
  async saveFilm(guided = false) {
    const kind = ['video/mp4;codecs=avc1.640028', 'video/mp4', 'video/webm;codecs=vp9', 'video/webm'].find((k) =>
      window.MediaRecorder?.isTypeSupported(k),
    );
    if (!kind) return toast('この環境では動画を作れません。');
    const { stage } = this,
      film = this.clock === 'film';
    const out = el('canvas');
    out.width = 2 * Math.round($('viewport').clientWidth * 0.75);
    out.height = 2 * Math.round($('viewport').clientHeight * 0.75);
    const c = out.getContext('2d'),
      d = out.width / $('viewport').clientWidth;
    this.recorder = () => {
      c.setTransform(1, 0, 0, 1, 0, 0);
      c.fillStyle = '#0b0b0d';
      c.fillRect(0, 0, out.width, out.height);
      c.drawImage(stage.canvas, 0, 0, out.width, out.height);
      c.drawImage(stage.over, 0, 0, out.width, out.height);
      c.setTransform(d, 0, 0, d, 0, 0);
      this.caption(c, $('viewport').clientWidth, $('viewport').clientHeight);
    };
    const rec = new MediaRecorder(out.captureStream(60), { mimeType: kind, videoBitsPerSecond: 14e6 });
    const parts = [];
    rec.ondataavailable = (e) => parts.push(e.data);
    rec.onstop = () => {
      this.recorder = null;
      if (stage.reel) stage.reel.loop = true;
      setPressedState(false);
      download(new Blob(parts, { type: kind.split(';')[0] }), this.fileName(kind.includes('mp4') ? 'mp4' : 'webm'));
      toast('動画を保存しました。');
    };
    const setPressedState = (on) => $('viewport').classList.toggle('recording', on);
    setPressedState(true);
    let span = 8000;
    if (guided) {
      const guide = await this.tour(() => rec.state === 'recording' && rec.stop());
      if (!guide) return setPressedState(false);
      rec.start();
      return toast(Math.round(guide.length) + ' 秒間、動画を作っています。図に触れると、そこで終わります。');
    }
    if (film) {
      const t = stage.reel;
      this.pause();
      t.now = t.time[0];
      t.loop = false;
      await t.movie?.want(t.now, 12);
      span = (1000 * (t.time.at(-1) - t.time[0])) / t.rate + 700;
      this.play();
    } else if (this.view === 'space' && !stage.touring) {
      stage.tour();
      setTimeout(() => stage.stopTour(), span);
    } else if (this.clock === 'frames') this.play();
    rec.start();
    stage.touch();
    toast(Math.round(span / 1000) + ' 秒間、動画を作っています。');
    setTimeout(() => rec.stop(), Math.min(span, 60000));
  }
  // A small picture for the history list.
  async savePreview(row) {
    if (!this.stage.gl) return;
    try {
      const data = await this.thumbnail(480, 300);
      if (!data) return;
      const blob = await new Promise((r) => data.toBlob(r, 'image/jpeg', 0.86));
      if (blob && blob.size < 400000) {
        await request(row.id + '/preview', blob);
        this.hooks.preview?.(row.id);
      }
    } catch {
      // The preview is only decoration; the result itself is unaffected.
    }
  }
  // A picture without words that fills its frame. The scene may ask for a
  // zoom and, where something plays, for a time between 0 and 1.
  async thumbnail(w, hgt, scene = {}) {
    const { stage, source } = this,
      { mode, reel } = stage,
      p = source.p,
      at = reel && reel.time[0] + (scene.time ?? 0.42) * (reel.time.at(-1) - reel.time[0]);
    await reel?.movie?.want(at);
    await stage.space?.waiting;
    if (this.source !== source || stage.mode !== mode) return null;
    let cover = null;
    if (stage.mode === 'flat') {
      cover = { zoom: 1 };
      if (isBody(p)) cover = { zoom: 1.12, at: [p.cx + p.size * 0.5, p.cy] };
      if (source.angle) cover = { zoom: 1.3 };
      if (scene.zoom) cover.zoom *= scene.zoom;
    }
    const keep = stage.cam.zoom,
      now = reel?.now;
    if (reel) reel.now = at;
    if (stage.lit) stage.cam.zoom = scene.zoom ?? { tank: 1.16, space: 1.25 }[mode] ?? 1.1;
    try {
      return stage.paint(w, hgt, scene.fine ?? 2, true, { cover, quiet: true, samples: scene.samples });
    } finally {
      stage.cam.zoom = keep;
      if (reel) reel.now = now;
    }
  }

  // ---- side by side ------------------------------------------------------
  compareMenu() {
    // Only figures of the same kind can share one camera and one scale.
    const kind = ({ case: { model, parameters: p } }) =>
      [modelDim(model, p), p.case, Boolean(p.shape && isBody(p))].join();
    const rows = (this.hooks.rows?.() || []).filter(
      (r) =>
        r.state === 'done' &&
        r.id !== this.row.id &&
        r.case.model === this.row.case.model &&
        kind(r) === kind(this.row),
    );
    if (!rows.length) {
      const p = el('p', '並べられる結果がまだありません。条件を変えて計算すると選べます。', 'emptyMenu');
      return p;
    }
    return menu([
      '並べる結果',
      ...rows.slice(0, 12).map((r) => ({ label: r.name, note: this.hooks.stamp?.(r), act: () => this.compare(r) })),
    ]);
  }
  async compare(row) {
    const box = $('second');
    if (!row) {
      if (!this.other) return;
      this.other.stage.watch.disconnect();
      this.other.stage.clear();
      this.other.stage.gl?.getExtension('WEBGL_lose_context')?.loseContext();
      this.other = this.stage.twin = this.stage.fitted = null;
      const { space } = this.stage;
      if (space?.ownRange) space.surfaceRange = space.ownRange;
      box.replaceChildren();
      show('second', false);
      setPressed('compare', false);
      this.fitHeight();
      return this.fetch();
    }
    const data = await request(row.id + '/result');
    if (data.dim !== this.data.dim) return toast('平面と立体の結果は並べられません。');
    const gl = el('canvas'),
      over = el('canvas'),
      title = h('div', el('b', row.name), el('small', ''), el('button', '並べるのをやめる', 'soft'));
    title.className = 'secondTitle';
    title.lastChild.onclick = () => this.compare(null);
    box.replaceChildren(gl, over, title);
    show('second');
    setPressed('compare', true);
    const stage = new Stage(gl, over, {});
    stage.slim = true;
    stage.layers = this.stage.layers;
    stage.look = this.stage.look;
    stage.force = forceOf(row, data);
    this.other = { stage, source: new Source(row, data) };
    stage.twin = this.stage;
    this.stage.twin = stage;
    this.fitHeight();
    // Both figures fit below the bar once the text above has moved away. The
    // height of the first one is animated.
    setTimeout(() => this.other && $('viewport').scrollIntoView({ block: 'start', behavior: 'smooth' }), 420);
    await this.fetch();
  }
  scaleNote() {
    if (!this.other) return;
    $('second').querySelector('small').textContent =
      this.view === 'custom' ? '' : this.stage.alike ? '上と同じ縮尺' : '縮尺は上と別';
  }
  // One scale of colours and one scale of lengths for both figures.
  share() {
    if (!this.other) return;
    this.stage.fitted = this.other.stage.fitted = null;
    this.scaleNote();
    if (this.view === 'tank') return;
    const a = this.stage.color,
      b = this.other.stage.color,
      skins = [this.stage.space, this.other.stage.space].filter((s) => s?.surfaceRange);
    if (skins.length === 2) {
      const top = Math.max(...skins.map((s) => s.ownRange[1]));
      for (const s of skins) s.surfaceRange = [-top, top];
    }
    if (a === b) return;
    const both = { scale: a.scale, lo: Math.min(a.lo, b.lo), hi: Math.max(a.hi, b.hi) };
    this.stage.color = this.other.stage.color = both;
  }
}

export function download(blob, name) {
  const a = el('a');
  a.href = URL.createObjectURL(blob);
  a.download = name;
  document.body.append(a);
  a.click();
  a.remove();
  setTimeout(() => URL.revokeObjectURL(a.href), 20000);
}
