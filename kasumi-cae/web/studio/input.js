import {
  $,
  el,
  h,
  option,
  show,
  setText,
  fmt,
  clamp,
  ctx2d,
  modelDim,
  isBody,
  icon,
  settings,
  keep,
} from './util.js';
import { segmented, pretty, slider, term, toast } from './ui.js';
import { fluids, fluidOf, reynolds, regime, length, pace, kindTexts, celsius, titleOf, topics } from './guide.js';

const gridLevels = [32, 48, 64, 96, 128, 192];

export function choice(k, v, options, unit) {
  if (k === 'mesh') {
    const n = gridLevels[v - 1];
    return n + ' × ' + n;
  }
  return typeof options === 'object' ? options[v] : String(v) + (unit && unit !== '1' ? ' ' + unit : '');
}

export function visible(key, k, p) {
  const d = modelDim(key, p);
  const body = isBody(p);
  if (key === 'arc') return true;
  if (key === 'impact') {
    if (k === 'jump') return p.drive === 'jump';
    if (k === 'shock_mach') return p.drive === 'mach';
    if (k === 'ratio') return p.receiver === 'ratio';
    if (k === 'density') return p.receiver === 'density';
    if (k === 'alternative') return p.receiver === 'blind';
    if (['solid_ratio', 'margin'].includes(k)) return p.plate === 'ratio';
    if (['solid_density', 'solid_speed'].includes(k)) return p.plate === 'fixed';
    if (['gauge1', 'gauge2'].includes(k)) return p.observation === 'manual';
  } else if (key === 'shock') {
    if (k === 'angle') return p.case === 'wedge';
    if (k === 'sigma') return p.case === 'vortex';
    if (k === 'mach') return p.case !== 'tube';
    if (k === 'end_time') return p.case !== 'wedge';
    if (['ratio_p', 'ratio_rho', 'probe', 'probe_gap'].includes(k)) return p.case === 'tube';
  } else if (key === 'water') {
    if (['x0', 'z0'].includes(k)) return p.mode === 'column';
    if (k === 'width') return ['gate', 'column', 'cylinder'].includes(p.mode);
    if (k === 'rise') return p.mode !== 'still';
    if (k === 'gap') return p.count > 1;
    if (['bx', 'by', 'bz', 'a', 'b', 'sg'].includes(k)) return p.count > 0;
  } else {
    if (k === 'width') return d === 3 && !['annular', 'round'].includes(p.shape);
    if (k === 'bore') return p.shape === 'annular';
    if (k === 'thickness') return ['plate', 'cuboid'].includes(p.shape);
    if (k === 'span') return p.shape === 'cuboid';
    if (k === 'cz' || k === 'edge_refine') return body && d === 3;
    if (k === 'pitch') return ['cuboid', 'solid'].includes(p.shape);
    if (k === 'angle') return body && !['sphere', 'circle'].includes(p.shape);
    if (['size', 'cx', 'cy', 'surface_refine'].includes(k)) return body;
    if (k === 'heat_flux') return p.heating === 'flux';
    if (k === 'Tw') return ['body', 'wall'].includes(p.heating);
  }
  return true;
}

export function labelFor(k, defaultLabel, p) {
  if (k === 'height' && p.shape) return ['round', 'annular'].includes(p.shape) ? '管内径' : '流路高さ';
  if (k === 'size')
    return ['circle', 'sphere'].includes(p.shape)
      ? '直径'
      : ['solid', 'profile'].includes(p.shape)
        ? '回転前の最大幅'
        : '流れ方向の辺';
  if (p.heating === 'developed' && k === 'Tin') return '両壁温度';
  if (k === 'mesh') return '水平分割数';
  return defaultLabel;
}

// The examples of the water run one step finer than in the shared list, so
// that waves and thin sheets show. The fluid around the sphere is ten times
// less viscous, so that an eddy stands behind it. The vortex meets the shock
// on a grid fine enough for the sound that it sends out. All checks pass.
// Keep the introductory heated cylinder small without changing the solver preset.
const examples = {
  thermal: { 0: { resolution: 5, levels: 1 } },
  aero: { 2: { nu: 0.0001 } },
  shock: { 2: { nx: 224 } },
  water: { 0: { mesh: 5 }, 2: { mesh: 5 }, 3: { mesh: 5 } },
};
export function presetValues(model, j) {
  const obj = Object.fromEntries(model.parameters.map(([k, , , v]) => [k, v]));
  return Object.assign(obj, model.presets[j].values, examples[model.id]?.[j]);
}

function selectFile(shape) {
  const ext = shape === 'solid' ? '.step,.stp,.stl,.obj' : '.csv,.txt,.dat';
  const help = shape === 'solid' ? 'すき間なく閉じた1つの立体（24 MiB 以下）' : '輪郭をたどる順に x,y を並べた2列（3〜500点）';
  return { ext, help: help + '。大きさと位置は、下の「大きさ」と図で決めます。' };
}

// ---- pictures for the shape buttons ---------------------------------------
const glyphs = {
  circle: ['棒', 'M12 5 A7 7 0 1 0 12 19 A7 7 0 1 0 12 5'],
  plate: ['板', 'M4 15.5 L19 7 L20 9 L5 17.5 Z'],
  sphere: ['球', 'M12 4.5 A7.5 7.5 0 1 0 12 19.5 A7.5 7.5 0 1 0 12 4.5 M4.6 12 C7 15 17 15 19.4 12'],
  cuboid: ['箱', 'M4 9 L13 6 L20 9 V16 L11 19 L4 16 Z M4 9 L11 12 L20 9 M11 12 V19'],
  profile: ['輪郭', 'M3 13 C7 6 14 7 21 13 C14 15 8 17 3 13'],
  solid: ['立体', 'M12 3 L20 8 V16 L12 21 L4 16 V8 Z M12 3 V12 M4 16 L12 12 L20 16'],
  round: ['丸い管', 'M6 6 A3 6 0 1 0 6 18 A3 6 0 1 0 6 6 M6 6 H18 A3 6 0 0 1 18 18 H6'],
  duct: ['四角', 'M3 8 L6 5 H21 V16 L18 19 H3 Z M3 8 H18 V19 M18 8 L21 5'],
  annular: ['二重管', 'M12 4 A8 8 0 1 0 12 20 A8 8 0 1 0 12 4 M12 9 A3 3 0 1 0 12 15 A3 3 0 1 0 12 9'],
  channel: ['2枚の板', 'M3 7 H21 M3 17 H21 M6 12 H16 M13 9.5 L16 12 L13 14.5'],
  column: ['水の柱', 'M3 5 V19 H21 V5 M3 16 H21 M8 16 V8 H13 V16'],
  gate: ['ダム', 'M3 5 V19 H21 V5 M3 9 H9 V19'],
  cylinder: ['丸い柱', 'M3 5 V19 H21 V5 M3 10 C8 10 9 14 9 19'],
  still: ['静かな水', 'M3 5 V19 H21 V5 M3 11 H21'],
  wave: ['ゆれる水', 'M3 5 V19 H21 V5 M3 9 C8 9 12 14 21 14'],
  wedge: ['くさび', 'M3 18 L20 11 V18 Z M3 18 L14 4'],
  tube: ['管と仕切り', 'M3 8 H21 V16 H3 Z M11 8 V16 M14 12 H18 M16.4 10.3 L18 12 L16.4 13.7'],
  vortex: ['渦', 'M17 4 V20 M9 12 A1.4 1.4 0 1 0 7 13.2 C9 16 13 13.4 12 10 C11 6.4 5.6 6.4 4 10.6'],
};
function glyph(path) {
  const svg = icon('aero');
  svg.firstChild.setAttribute('d', path);
  svg.setAttribute('width', 30);
  svg.setAttribute('height', 30);
  svg.setAttribute('stroke-width', 1.5);
  return svg;
}
// Settings known to work for each shape, used when a shape button is pressed.
const shapeStart = {
  circle: {},
  plate: { angle: 15, size: 0.16, cx: 0.52, cy: 0.205, speed: 0.09 },
  sphere: { length: 1, speed: 0.04, cx: 0.35, cy: 0.205, resolution: 4, surface_refine: 2 },
  cuboid: {
    length: 1,
    speed: 0.04,
    cx: 0.33,
    cy: 0.205,
    angle: 20,
    thickness: 0.055,
    resolution: 4,
    surface_refine: 1.5,
    edge_refine: 2,
  },
  profile: { cx: 0.4, speed: 0.1 },
  solid: { cx: 0.35, cy: 0.205, length: 1, speed: 0.03, resolution: 4 },
};
const ductStart = {
  round: { height: 0.1, length: 0.2, speed: 0.02, nu: 1e-4, rho: 1000, cp: 200, conductivity: 25, resolution: 5 },
};
ductStart.annular = { ...ductStart.round, resolution: 4 };
ductStart.duct = { ...ductStart.round, width: 0.1 };
ductStart.channel = { speed: 0.03 };

// Largest wedge half angle with an attached shock at this Mach number.
function attached(M, g) {
  let best = 0;
  for (let b = Math.asin(1 / M); b < Math.PI / 2; b += 0.002) {
    const s = (M * Math.sin(b)) ** 2;
    const t = Math.atan((2 * (s - 1)) / Math.tan(b) / (M * M * (g + Math.cos(2 * b)) + 2));
    if (t > best) best = t;
  }
  return (best * 180) / Math.PI;
}

export class Inspector {
  constructor(models, onchange) {
    this.models = models;
    this.changed = onchange;
    this.level = settings.depth === 'full' ? 'full' : 'easy';
    this.depth = segmented(
      $('depth'),
      [
        ['easy', 'かんたん'],
        ['full', 'くわしい'],
      ],
      this.level,
      (key) => this.setDepth(key),
    );
    this.setDepth(this.level);
    $('preset').onchange = () => this.select(this.id, Number($('preset').value));
    $('label').oninput = () => {
      this.custom = true;
      this.changed();
    };
    $('study').onchange = () => {
      this.steps();
      this.changed();
    };
    $('suite').oninput = () => this.changed();
    this.observe = new ResizeObserver(() => this.sketch());
  }
  setDepth(key) {
    if (key !== this.level) keep('depth', key);
    this.level = key;
    this.depth.set(key);
    $('setup').dataset.depth = key;
    if (this.p) this.sync();
  }
  select(id, index = 0, saved = null) {
    this.observe.disconnect();
    this.id = id;
    const m = (this.m = this.models[id]);
    const p = (this.p = saved ? { ...saved.case.parameters } : presetValues(m, index));
    this.start = { ...p };
    this.custom = false;
    this.points = null;
    this.file = null;
    this.reuse = saved?.case.geometry ? saved : null;
    setText('modelTitle', topics[id][0]);
    const bare = ['impact', 'arc'].includes(id);
    setText('inputUnits', bare ? '無次元' : 'SI');
    show('inputUnits', bare);
    setText('studyLabel', { arc: '図の細かさを3段階で比較', impact: '時間刻みを3段階で比較' }[id] || '格子を3段階で比較');
    setText('description', kindTexts[id]);
    $('preset').replaceChildren();
    // A saved run of an unchanged example keeps the name of that example.
    if (saved && !saved.case.geometry)
      index = m.presets.findIndex((_, j) =>
        Object.entries(presetValues(m, j)).every(([k, v]) => p[k] === v),
      );
    else if (saved) index = -1;
    if (index < 0) option($('preset'), '履歴の条件', -1);
    m.presets.forEach((s, j) => option($('preset'), titleOf(id, j) || s.name, j));
    $('preset').value = String(index);
    if (index < 0) $('preset').options[0].disabled = true;
    $('label').value = saved ? saved.name : titleOf(id, index) || m.presets[index].name;
    this.buildForm();
    this.buildEasy();
    $('study').checked = false;
    $('setup').scrollTop = 0;
    show('error', false);
    this.update();
    this.steps();
    this.changed();
  }

  // ---- every parameter ---------------------------------------------------
  buildForm() {
    const { m, p } = this;
    $('form').replaceChildren();
    this.groups = new Map();
    this.fields = new Map();
    for (const [k, label, unit, , lo, hi, , group] of m.parameters) {
      if (!this.groups.has(group)) {
        const detail = el('details');
        detail.open = !['気液', '気体', '計測点', '漂流体', 'せん断と散逸', '観測範囲', '数値誤差'].includes(group);
        const list = el('div', null, 'group');
        detail.append(h('summary', group, el('span')), list);
        this.groups.set(group, { detail, list });
        $('form').append(detail);
      }
      const sel = typeof lo === 'object' || k === 'mesh';
      const lab = el('label', null, 'param');
      const ctrl = el(sel ? 'select' : 'input');
      ctrl.name = k;
      if (k === 'mesh') gridLevels.forEach((n, i) => option(ctrl, n + ' × ' + n, i + 1));
      else if (sel) {
        for (const [value, title] of Object.entries(lo)) option(ctrl, title, value);
        if (k === 'shape' || Object.values(lo).some((v) => v.length > 10)) lab.classList.add('wide');
      } else {
        Object.assign(ctrl, {
          type: 'number',
          min: lo,
          max: hi,
          step: m.integers.includes(k) ? '1' : 'any',
          required: true,
        });
        ctrl.title = lo + ' 〜 ' + hi + ' ' + unit;
      }
      ctrl.value = p[k];
      ctrl.oninput = () => {
        p[k] = sel && k !== 'mesh' ? ctrl.value : ctrl.value === '' ? NaN : Number(ctrl.value);
        if (k === 'heating' && p[k] === 'developed') this.put({ generation: 0, viscous: 'on' }, true);
        if (k === 'shape') {
          this.file = this.points = this.reuse = null;
          this.fileSection();
          this.buildKnobs();
        }
        if (['mode', 'case', 'heating', 'drive'].includes(k)) this.buildKnobs();
        if (k === m.refine || k === 'case') this.steps();
        this.update();
        this.changed();
      };
      lab.append(el('span', label), ctrl);
      if (!sel) lab.append(el('small', unit === '1' ? '' : unit));
      this.fields.set(k, { lab, ctrl, label, group });
      this.groups.get(group).list.append(lab);
      if (sel) pretty(ctrl);
    }
  }
  // Write values and show them in the full form.
  put(values, quiet = false) {
    for (const [k, v] of Object.entries(values)) {
      this.p[k] = v;
      const f = this.fields.get(k);
      if (f) f.ctrl.value = v;
    }
    if (quiet) return;
    this.update();
    this.changed();
  }

  // ---- the short form ----------------------------------------------------
  buildEasy() {
    const box = $('easy');
    const sketch = el('canvas');
    sketch.id = 'sketch';
    this.figure = h('div', sketch, el('p', null, 'fine'));
    this.figure.className = 'figure';
    this.tiles = el('div', null, 'tiles');
    this.fileBox = el('div', null, 'fileBox');
    this.knobs = el('div', null, 'knobs');
    box.replaceChildren(this.figure, this.tiles, this.fileBox, this.knobs);
    this.observe.observe(sketch);
    this.drag(sketch);
    const key = { aero: 'shape', pipe: 'shape', thermal: 'shape', water: 'mode', shock: 'case' }[this.id];
    if (key) {
      const row = this.m.parameters.find((r) => r[0] === key);
      for (const value of Object.keys(row[4])) {
        const b = h('button', glyph(glyphs[value][1]), h('span', glyphs[value][0]));
        b.type = 'button';
        b.dataset.value = value;
        b.title = row[4][value];
        b.onclick = () => this.pick(key, value);
        this.tiles.append(b);
      }
      this.tiles.dataset.key = key;
      this.tiles.style.setProperty('--n', this.tiles.children.length);
    }
    this.fileSection();
    this.buildKnobs();
  }
  pick(key, value) {
    if (this.p[key] === value) return;
    const m = this.models[this.id];
    if (key !== 'shape') {
      const j = m.presets.findIndex((s) => (s.values[key] ?? m.parameters.find((r) => r[0] === key)[3]) === value);
      return this.select(this.id, Math.max(0, j));
    }
    const base = presetValues(m, 0);
    const duct = !isBody({ shape: value });
    Object.assign(base, { shape: value }, shapeStart[value]);
    if (duct && this.id === 'pipe') Object.assign(base, presetValues(m, m.presets.findIndex((s) => (s.values.shape || 'round') === value)));
    if (duct && this.id === 'thermal') Object.assign(base, ductStart[value], { heating: 'wall', Tin: this.p.Tin, Tw: this.p.Tw });
    if (this.id === 'thermal' && !duct) Object.assign(base, { heating: 'body', Tin: this.p.Tin, Tw: this.p.Tw });
    this.file = this.points = this.reuse = null;
    this.start = { ...base };
    this.put(base, true);
    this.fileSection();
    this.buildKnobs();
    this.steps();
    this.update();
    this.changed();
  }
  buildKnobs() {
    const { id, p, knobs } = this;
    knobs.replaceChildren();
    this.syncs = [];
    const knob = (opts, k, range) => {
      const s = slider({
        ...opts,
        min: 1,
        max: 2,
        value: 1,
        name: k,
        onchange: (v) => this.put({ [k]: opts.store ? opts.store(v) : v }),
      });
      knobs.append(s.box);
      this.syncs.push(() => {
        s.box.hidden = !visible(id, k, this.p);
        if (s.box.hidden) return;
        const v = opts.read ? opts.read(this.p[k]) : this.p[k];
        if (!Number.isFinite(v)) return;
        let [a, b] = range(this.p);
        // A typed value outside the usual span widens the track.
        a = Math.min(a, v);
        b = Math.max(b, v, a * 1.001 + 1e-12);
        if (document.activeElement !== s.range) s.set(v, a, b);
      });
    };
    const seg = (label, options, value, onpick, tip) => {
      const bar = el('div', null, 'seg');
      const head = h('div', h('span', label));
      head.className = 'knobHead';
      if (tip) head.firstChild.append(term(tip));
      const box = h('div', head, bar);
      box.className = 'knob';
      knobs.append(box);
      const s = segmented(bar, options, value(this.p), onpick);
      this.syncs.push(() => s.set(value(this.p)));
      return box;
    };
    const flowing = ['aero', 'pipe', 'thermal'].includes(id);
    if (flowing) {
      const list = id === 'thermal' ? fluids.slice(0, 2) : fluids;
      const own = { rho: this.start.rho, nu: this.start.nu, cp: this.start.cp, conductivity: this.start.conductivity };
      const same = !fluidOf(own, id);
      seg(
        '流れるもの',
        [...(same ? [['own', '例の値']] : []), ...list.map((f) => [f.id, f.name])],
        (q) => fluidOf(q, id)?.id ?? (q.rho === own.rho && q.nu === own.nu ? 'own' : ''),
        (key) => {
          const f = key === 'own' ? own : fluids.find((x) => x.id === key);
          const next = { rho: f.rho, nu: f.nu };
          if (id === 'thermal') Object.assign(next, { cp: f.cp, conductivity: f.conductivity });
          Object.assign(this.p, next);
          if (key === 'own') next.speed = this.start.speed;
          else {
            const r = regime(id, this.p);
            if (!r.inside || r.re < 1) {
              next.speed = Number(r.speed.toPrecision(2));
              toast(f.name + 'でなめらかに流れる速さ ' + pace(next.speed) + ' に合わせました。');
            }
          }
          this.put(next);
        },
        '「例の値」は、答え合わせによく使われる仮の流体です。密度や粘りは「くわしい」で自由に変えられます。',
      );
      knob({ label: '速さ', log: true, format: pace, tip: '流路の断面で平均した速さです。' }, 'speed', (q) => {
        const { d } = reynolds(q),
          r = regime(id, q);
        return [(0.2 * q.nu) / d, (r.limit * q.nu) / d];
      });
      const meter = (this.meter = h('div', h('div', el('i'), el('b')), el('p')));
      meter.className = 'meter';
      knobs.append(meter);
      if (isBody(p))
        knob({ label: '大きさ', format: length }, 'size', (q) => [q.height * 0.05, q.height * 0.55]);
      else {
        knob(
          { label: p.shape === 'channel' ? 'すき間' : p.shape === 'duct' ? '高さ' : '太さ', log: true, format: length },
          'height',
          (q) => [Math.max((q.bore || 0) * (q.shape === 'annular' ? 1.4 : 0), this.start.height / 5), this.start.height * 5],
        );
        knob({ label: '内側の管', format: length }, 'bore', (q) => [q.height * 0.1, q.height * 0.7]);
        knob({ label: '長さ', log: true, format: length }, 'length', (q) => [q.height, q.height * 12]);
      }
      knob({ label: '傾き', format: (v) => v + '°', step: 1 }, 'angle', () => [-90, 90]);
      if (id === 'thermal') {
        const warm = { read: celsius, store: (v) => Number((v + 273.15).toFixed(2)), format: (v) => fmt(v, 4) + ' ℃', step: 0.5 };
        if (!isBody(p))
          seg(
            '温め方',
            [
              ['wall', '壁の温度'],
              ['flux', '熱を加える'],
            ],
            (q) => q.heating,
            (key) => {
              this.put({ heating: key }, true);
              this.update();
              this.changed();
            },
          );
        knob({ ...warm, label: p.heating === 'developed' ? '壁の温度' : '入ってくる温度' }, 'Tin', () => [0, 100]);
        knob({ ...warm, label: isBody(p) ? '物体の温度' : '壁の温度' }, 'Tw', () => [0, 100]);
        knob({ label: '加える熱', format: (v) => fmt(v, 3) + ' W/m²', step: 10 }, 'heat_flux', () => [-2000, 2000]);
      }
    } else if (id === 'water') {
      const room = (q) => q.length / 4;
      knob({ label: '水槽の一辺', log: true, format: length, tip: '高さは一辺の 1/4 です。' }, 'length', () => [0.2, 20]);
      knob({ label: p.mode === 'wave' ? '平均の深さ' : '床の水の深さ', format: length }, 'depth', (q) => [0, room(q) * 0.8]);
      knob(
        { label: p.mode === 'wave' ? '波の高さ' : '水の柱の高さ', format: length, tip: '床の水面からの高さです。' },
        'rise',
        (q) => [0, Math.max(0, p.mode === 'wave' ? q.depth * 0.3 : room(q) * 0.95 - q.depth)],
      );
      knob({ label: '水の柱の幅', format: length }, 'width', (q) => [q.length * 0.06, q.length * 0.5]);
      seg(
        '浮かべる物',
        [0, 1, 2, 4].map((n) => [n, n ? n + '個' : 'なし']),
        (q) => q.count,
        (n) => this.floats(+n),
      );
      knob({ label: '見る時間', log: true, format: (v) => fmt(v, 3) + ' 秒' }, 'duration', (q) => {
        const t = Math.sqrt(q.length / 9.80665);
        return [t * 0.5, t * 8];
      });
    } else if (id === 'shock') {
      knob({ label: '速さ', format: (v) => '音速の ' + v + ' 倍', step: 0.05 }, 'mach', () => [1.2, 5]);
      knob({ label: 'くさびの角度', format: (v) => v + '°', step: 0.5, tip: '大きすぎると衝撃波が先端から離れ、この計算の対象から外れます。' }, 'angle', (q) => [
        1,
        Math.max(2, Math.floor(attached(q.mach, q.gamma) * 0.94)),
      ]);
      knob({ label: '渦の強さ', format: (v) => fmt(v, 2), step: 0.01 }, 'sigma', () => [0.02, 0.45]);
      knob({ label: '右側の圧力', format: (v) => '左の ' + fmt(v * 100, 3) + '%' }, 'ratio_p', () => [0.02, 0.9]);
    } else if (id === 'arc') {
      knob({ label: '衝撃波の速さ', log: true, format: (v) => '音速の ' + fmt(v, 3) + ' 倍' }, 'shock_mach', () => [1.05, 10]);
      knob({ label: '気体の渦', step: 0.1, format: (v) => fmt(v, 3), tip: '回る強さです。負の値は逆回りです。' }, 'curl', () => [-6, 6]);
      knob({ label: '境目の丸みの半径', log: true, format: (v) => fmt(v, 3), tip: '小さいほど強く曲がります。' }, 'radius', () => [0.3, 5]);
      knob({ label: '表面張力', log: true, format: (v) => fmt(v, 3), tip: '強いほど、気体と液体の圧力の差が大きくなります。' }, 'tension', () => [0.01, 1]);
      knob({ label: '二成分の速さのずれ', log: true, format: (v) => fmt(v, 3), tip: '液体と固体は二つの成分が混ざったものとして扱います。ずれが大きいほど、こすれて熱くなります。' }, 'drift', () => [0.05, 3]);
      knob({ label: '見る時間', log: true, format: (v) => fmt(v, 3), tip: '固体の粘りがなくなる時刻までです。' }, 'duration', (q) => [
        (0.01 * q.nu) / q.stiffness,
        q.nu / q.stiffness,
      ]);
      knob(
        {
          label: '固体の発熱の仮定',
          step: 0.01,
          format: (v) => '上限の ' + fmt(v * 100, 3) + '%',
          tip: '同じ測定結果を出す材料のうち、どれを使うかを決めます。圧力や温度には表れません。',
        },
        'fraction',
        () => [0.01, 0.99],
      );
    } else {
      knob({ label: 'ぶつかる圧力', log: true, format: (v) => fmt(v, 3) }, 'jump', () => [0.1, 40]);
      knob({ label: 'ぶつかる波の速さ', log: true, format: (v) => '音速の ' + fmt(v, 3) + ' 倍' }, 'shock_mach', () => [1.05, 10]);
      knob({ label: '液の層の厚さ', log: true, format: (v) => fmt(v, 3) }, 'depth', () => [0.2, 5]);
      knob({ label: '液体の硬さ', log: true, format: (v) => '気体の ' + fmt(v, 3) + ' 倍', tip: '波動抵抗の比です。1 で跳ね返りません。' }, 'ratio', () => [0.1, 10]);
      knob({ label: '固体の硬さ', log: true, format: (v) => '液体の ' + fmt(v, 3) + ' 倍', tip: '波動抵抗の比です。1 で跳ね返りません。' }, 'solid_ratio', () => [0.1, 10]);
    }
    const key = this.m.refine,
      base = this.start[key],
      [, , , , lo, hi] = this.m.parameters.find((r) => r[0] === key);
    const top = key === 'mesh' ? 6 : hi,
      low = key === 'mesh' ? 1 : lo;
    const steps = (key === 'mesh' ? [base - 1, base, base + 1] : [base * 0.65, base, base * 1.45]).map((v) =>
      clamp(Math.round(v), low, top),
    );
    seg(
      '細かさ',
      [
        ['0', '速い'],
        ['1', '標準'],
        ['2', '精密'],
      ],
      (q) => String(steps.indexOf(q[key])),
      (i) => this.put({ [key]: steps[+i] }),
      '細かいほど正確ですが、時間がかかります。',
    );
  }
  // Place floats in a row that stays inside the tank.
  floats(n) {
    const p = this.p,
      next = { count: n };
    if (n) {
      const a = p.length * 0.012;
      if (!(p.a > 0 && p.a < p.length * 0.05)) Object.assign(next, { a, b: a * 0.83 });
      const gap = Math.min(p.gap || Infinity, (p.length * 0.6) / Math.max(1, n));
      next.gap = Number(gap.toPrecision(3));
      next.bz = Number((p.length / 2 - (gap * (n - 1)) / 2).toPrecision(4));
      const inside = p.bx > p.a * 2 && p.bx < p.length - p.a * 2;
      if (!inside) next.bx = Number((p.length * 0.34).toPrecision(3));
      if (!(p.by > (next.b || p.b) && p.by < p.length / 4 - (next.b || p.b)))
        next.by = Number(Math.max(p.depth, (next.b || p.b) * 1.2).toPrecision(3));
    }
    this.put(next);
  }
  sync() {
    for (const f of this.syncs || []) f();
    for (const b of this.tiles?.children || [])
      b.setAttribute('aria-pressed', String(b.dataset.value === this.p[this.tiles.dataset.key]));
    if (this.meter?.isConnected) {
      const r = regime(this.id, this.p);
      this.meter.classList.toggle('over', !r.inside);
      const x = clamp((Math.log10(Math.max(r.re, 1e-9)) + 1) / (Math.log10(r.limit) + 1.8), 0, 1);
      const [bar, text] = this.meter.children;
      bar.firstChild.style.width = (100 * (Math.log10(r.limit) + 1)) / (Math.log10(r.limit) + 1.8) + '%';
      bar.lastChild.style.left = x * 100 + '%';
      text.replaceChildren('レイノルズ数 ' + fmt(r.re, 3) + '。' + r.text);
      if (!r.inside && Number.isFinite(r.speed)) {
        const fix = el('button', '速さを合わせる', 'soft');
        fix.type = 'button';
        fix.onclick = () => this.put({ speed: Number(r.speed.toPrecision(2)) });
        text.append(fix);
      }
    }
  }

  fileSection() {
    this.fileBox.replaceChildren();
    if (!['profile', 'solid'].includes(this.p.shape)) return;
    const { ext, help } = selectFile(this.p.shape),
      ctrl = el('input');
    const text = el('span', this.reuse ? '保存した ' + this.reuse.case.geometry + ' を再使用' : help);
    ctrl.type = 'file';
    ctrl.accept = ext;
    const title = el('b', 'ファイルを選ぶか、ここへ置く');
    const label = h('label', icon('file'), h('div', title, el('small', ext.replaceAll(',', ' '))), ctrl, text);
    label.className = 'file';
    const choose = async (f) => {
      if (!f) return;
      this.file = f;
      this.reuse = this.points = null;
      title.textContent = f.name;
      text.textContent = help;
      label.classList.add('has');
      this.changed();
      this.sketch();
      if (this.p.shape === 'profile' && f.size <= 131072) {
        const raw = await f.text();
        if (this.file !== f) return;
        const xy = raw
          .split(/\r?\n/)
          .map((s) => s.split('#')[0].trim())
          .filter(Boolean)
          .map((s) => s.toLowerCase().split(/[,\s]+/));
        if (xy[0]?.join() === 'x,y') xy.shift();
        const a = xy.map((r) => r.map(Number));
        if (a.length > 2 && a.length <= 501 && a.every((r) => r.length === 2 && r.every(Number.isFinite))) {
          const xs = a.map((r) => r[0]),
            ys = a.map((r) => r[1]);
          const w = Math.max(...xs) - Math.min(...xs),
            t = Math.max(...ys) - Math.min(...ys);
          if (w > 0 && t > 0)
            this.points = a.map(([x, y]) => [
              (x - Math.min(...xs) - w / 2) / Math.max(w, t),
              (y - Math.min(...ys) - t / 2) / Math.max(w, t),
            ]);
          this.sketch();
        }
      }
    };
    ctrl.onchange = () => choose(ctrl.files[0]);
    label.ondragover = (e) => {
      e.preventDefault();
      label.classList.add('hover');
    };
    label.ondragleave = () => label.classList.remove('hover');
    label.ondrop = (e) => {
      e.preventDefault();
      label.classList.remove('hover');
      ctrl.value = '';
      choose(e.dataTransfer.files[0]);
    };
    this.fileBox.append(label);
  }
  update() {
    const p = this.p;
    for (const [k, { lab, ctrl, label }] of this.fields) {
      lab.hidden = !visible(this.id, k, p);
      ctrl.disabled = lab.hidden || (p.heating === 'developed' && ['generation', 'viscous'].includes(k));
      lab.firstChild.textContent = labelFor(k, label, p);
      lab.classList.toggle('edited', p[k] !== this.start[k]);
    }
    for (const { detail, list } of this.groups.values()) {
      detail.hidden = !list.querySelector('.param:not([hidden])');
      const choices = [...list.querySelectorAll('select:not(:disabled)')];
      detail.querySelector('summary span').textContent = choices
        .map((c) => c.selectedOptions[0]?.text)
        .join(' · ');
    }
    if (this.id === 'impact') {
      const a = p.gamma * (p.pressure + p.offset);
      const dp = p.drive === 'jump' ? p.jump : (2 * a * (p.shock_mach ** 2 - 1)) / (p.gamma + 1);
      const top = (a + (p.gamma * dp) / 2) / (p.pressure + dp / 2);
      setText(
        'description',
        p.receiver === 'blind'
          ? '同じ圧力になる二物性を比較します。比熱比の上限は約 ' +
              fmt(top, 6) +
              (p.pressure === 0 ? '（端点を除く）。' : '。')
          : kindTexts.impact,
      );
    }
    if (this.id === 'arc') {
      const limit = p.nu / p.stiffness;
      const over = p.duration > limit * (1 + 1e-12);
      setText(
        'description',
        over ? '見る時間が、固体の粘りがなくなる時刻 ' + fmt(limit) + ' を超えています。短くしてください。' : kindTexts.arc,
      );
    }
    if (this.id === 'thermal')
      setText(
        'description',
        p.heating === 'developed'
          ? '解析解の条件は平行平板・体積発熱ゼロ・粘性発熱ありです。両壁を同温とし、入口に発達した温度分布を与えます。'
          : kindTexts.thermal,
      );
    if (!this.custom && Object.keys(this.start).some((k) => p[k] !== this.start[k])) {
      const base = this.fields.get('shape') || this.fields.get('case') || this.fields.get('mode');
      $('label').value = (base?.ctrl.selectedOptions[0]?.text || this.m.title) + ' · 条件を変更';
    }
    this.sync();
    this.sketch();
  }
  steps() {
    show('sizes', $('study').checked);
    if (!$('study').checked) return;
    const key = this.m.refine,
      base = this.p[key];
    const [, label, , , lo, bound] = this.m.parameters.find((row) => row[0] === key);
    const hi = key === 'nx' && this.p.case === 'vortex' ? 320 : bound;
    const step = Math.max(1, Math.round(base * 0.25));
    const mid = clamp(base, lo + 1, hi - 1);
    const values = [Math.max(lo, mid - step), mid, Math.min(hi, mid + step)];
    $('sizes').firstChild.nextSibling.textContent =
      label + 'を小さい順に指定します。ほかの条件を固定し、各結果を保存します。';
    const suite = $('suite');
    suite.replaceChildren();
    for (const [i, v] of values.entries()) {
      const ctrl = el('input');
      Object.assign(ctrl, { type: 'number', min: lo, max: hi, step: 1, value: v, required: true });
      ctrl.setAttribute('aria-label', '分割の設定 ' + (i + 1));
      suite.append(ctrl);
    }
  }

  // ---- drawing of the arrangement ----------------------------------------
  sketch() {
    const canvas = $('sketch'),
      p = this.p;
    if (!canvas) return;
    const body = isBody(p) && this.id !== 'pipe';
    this.figure.hidden = !(body || ['water', 'arc'].includes(this.id));
    this.mapping = null;
    if (this.figure.hidden || !canvas.clientWidth) return;
    // Just tall enough for the channel or the tank at the full width.
    const ratio = body ? p.height / p.length : this.id === 'arc' ? p.radius / (4 + p.radius) : 0.25;
    if (ratio > 0 && Number.isFinite(ratio))
      canvas.style.height = clamp((canvas.clientWidth - 40) * ratio + 34, 70, 176) + 'px';
    const env = ctx2d(canvas);
    if (body) this.sketchFlow(env);
    else if (this.id === 'arc') this.sketchArc(env);
    else this.sketchTank(env);
  }
  // Gas between a curved liquid surface and a liquid layer on a solid.
  sketchArc({ c, w, h: H0 }) {
    const { radius: R } = this.p;
    if (!(R > 0)) return;
    const ink = getComputedStyle(document.documentElement);
    const color = (k) => ink.getPropertyValue(k).trim();
    const scale = Math.min((w - 4) / (4 + R), (H0 - 28) / R);
    const W = (4 + R) * scale,
      H = R * scale,
      x = (w - W) / 2,
      y = (H0 - 22 - H) / 2;
    const X = (v) => x + (v + 2 + R) * scale;
    c.save();
    c.beginPath();
    c.roundRect(x, y, W, H, 6);
    c.fillStyle = color('--raise');
    c.fill();
    c.clip();
    const liquid = '#3a9fc4',
      solid = color('--faint');
    c.fillStyle = liquid;
    c.beginPath();
    c.moveTo(X(-2 - R), y);
    for (let i = 0; i <= 40; i++) {
      const z = (i / 40 - 0.5) * R;
      c.lineTo(X(-1 - Math.sqrt(R * R - z * z)), y + H / 2 + z * scale);
    }
    c.lineTo(X(-2 - R), y + H);
    c.fill();
    c.fillRect(X(0), y, scale, H);
    c.fillStyle = solid;
    c.fillRect(X(1), y, scale + 1, H);
    c.restore();
    c.fillStyle = color('--mute');
    c.font = '14px ' + color('--sans');
    c.textAlign = 'center';
    const edge = -1 - R * Math.sqrt(0.75);
    for (const [name, at] of [
      ['液体', (-2 - R + edge) / 2],
      ['気体', edge / 2],
      ['液体', 0.5],
      ['固体', 1.5],
    ])
      c.fillText(name, X(at), y + H + 18);
    this.figure.lastChild.textContent = '衝撃波が進む向きに沿って見た断面';
  }
  sketchFlow({ c, w, h: H0 }) {
    const p = this.p;
    const scale = Math.min((w - 40) / p.length, (H0 - 34) / p.height);
    if (!(scale > 0) || !Number.isFinite(scale)) return;
    const ink = getComputedStyle(document.documentElement);
    const color = (k) => ink.getPropertyValue(k).trim();
    const W = p.length * scale,
      H = p.height * scale,
      x = (w - W) / 2 + 10,
      y = (H0 - 20 + H) / 2;
    this.mapping = { x, y, scale };
    const d = modelDim(this.id, p);
    const proxy = p.shape === 'solid' || (p.shape === 'profile' && !this.points);
    this.figure.lastChild.textContent = (proxy ? '外側の寸法の目安。' : d === 3 ? '横から見た配置。' : '') + 'ドラッグで物体を動かせます';
    c.fillStyle = color('--raise');
    c.beginPath();
    c.roundRect(x, y - H, W, H, 3);
    c.fill();
    c.strokeStyle = color('--faint');
    c.lineWidth = 1.7;
    c.lineCap = 'round';
    for (let i = 1; i <= 3; i++) {
      const cy = y - (i * H) / 4;
      c.beginPath();
      c.moveTo(x - 19, cy);
      c.lineTo(x - 5, cy);
      c.moveTo(x - 9, cy - 4);
      c.lineTo(x - 5, cy);
      c.lineTo(x - 9, cy + 4);
      c.stroke();
    }
    if (!Number.isFinite(p.size) || p.size <= 0) return;
    c.save();
    c.translate(x + p.cx * scale, y - p.cy * scale);
    c.rotate((-(['circle', 'sphere'].includes(p.shape) ? 0 : p.angle) * Math.PI) / 180);
    c.fillStyle = color('--text');
    c.beginPath();
    const r = (p.size * scale) / 2;
    if (['circle', 'sphere'].includes(p.shape)) c.arc(0, 0, r, 0, 2 * Math.PI);
    else if (this.points) {
      this.points.forEach(([a, b], i) =>
        i ? c.lineTo(a * 2 * r, -b * 2 * r) : c.moveTo(a * 2 * r, -b * 2 * r),
      );
      c.closePath();
    } else if (proxy) {
      c.globalAlpha = 0.35;
      c.roundRect(-r, -r, 2 * r, 2 * r, 2);
    } else {
      const t = (p.thickness * scale) / 2;
      const a = (p.pitch * Math.PI) / 180;
      const s = d === 2 ? r : Math.abs(Math.cos(a)) * r + (Math.abs(Math.sin(a)) * p.span * scale) / 2;
      c.rect(-s, -t, 2 * s, 2 * t);
    }
    c.fill();
    c.restore();
    c.fillStyle = color('--mute');
    c.font = '14px ' + color('--sans');
    c.textAlign = 'right';
    c.fillText(length(p.length), x + W, Math.min(H0 - 3, y + 17));
  }
  sketchTank({ c, w, h: H0 }) {
    const p = this.p,
      L = p.length,
      T = L / 4;
    const scale = Math.min((w - 4) / L, (H0 - 26) / T);
    if (!(scale > 0) || !Number.isFinite(scale)) return;
    const ink = getComputedStyle(document.documentElement);
    const color = (k) => ink.getPropertyValue(k).trim();
    const x = (w - L * scale) / 2,
      y = (H0 - 20 + T * scale) / 2;
    const X = (v) => x + v * scale,
      Y = (v) => y - v * scale;
    c.save();
    c.beginPath();
    c.roundRect(x, y - T * scale, L * scale, T * scale, 3);
    c.fillStyle = color('--raise');
    c.fill();
    c.clip();
    c.fillStyle = '#3a9fc4';
    c.beginPath();
    if (p.mode === 'wave') {
      c.moveTo(X(0), Y(0));
      for (let i = 0; i <= 40; i++) c.lineTo(X((i * L) / 40), Y(p.depth + p.rise * Math.cos((Math.PI * i) / 40)));
      c.lineTo(X(L), Y(0));
    } else c.rect(X(0), Y(p.depth), L * scale, p.depth * scale + 1);
    c.fill();
    if (['column', 'gate', 'cylinder'].includes(p.mode)) {
      const from = p.mode === 'column' ? p.x0 : 0;
      c.fillRect(X(from), Y(p.depth + p.rise), p.width * scale, (p.depth + p.rise) * scale + 1);
    }
    if (p.count > 0) {
      c.fillStyle = '#ee6a35';
      c.beginPath();
      c.ellipse(X(p.bx), Y(p.by), Math.max(2.5, p.a * scale), Math.max(2, p.b * scale), 0, 0, 7);
      c.fill();
    }
    c.restore();
    c.fillStyle = color('--mute');
    c.font = '14px ' + color('--sans');
    c.textAlign = 'right';
    c.fillText(length(L), X(L), Math.min(H0 - 3, y + 17));
    this.figure.lastChild.textContent = '始まりの形を横から見た図';
  }
  drag(canvas) {
    const move = (e) => {
      if (!canvas.hasPointerCapture(e.pointerId) || !this.mapping) return;
      const { x, y, scale } = this.mapping,
        p = this.p;
      this.put({
        cx: Number(clamp((e.offsetX - x) / scale, 0, p.length).toPrecision(4)),
        cy: Number(clamp((y - e.offsetY) / scale, 0, p.height).toPrecision(4)),
      });
    };
    canvas.onpointerdown = (e) => {
      canvas.setPointerCapture(e.pointerId);
      move(e);
    };
    canvas.onpointermove = move;
  }
  payload() {
    const series = $('study').checked ? [...$('suite').children].map((n) => n.valueAsNumber) : null;
    for (const [k, { ctrl, lab, label }] of this.fields) {
      // Disabled controls skip native validation. Only reset a dormant
      // numeric field if its value would invalidate an unrelated solve.
      const x = this.p[k];
      if (
        lab.hidden &&
        ctrl.type === 'number' &&
        (!Number.isFinite(x) ||
          x < Number(ctrl.min) ||
          x > Number(ctrl.max) ||
          (this.m.integers.includes(k) && !Number.isInteger(x)))
      ) {
        this.p[k] = this.start[k];
        ctrl.value = this.p[k];
      }
      if (!ctrl.checkValidity()) {
        this.setDepth('full');
        lab.closest('details').open = true;
        ctrl.focus();
        throw Error(label + ' の範囲または数値形式を確認してください。');
      }
    }
    if (['profile', 'solid'].includes(this.p.shape) && !this.file && !this.reuse)
      throw Error('形のファイルを選んでください。');
    if (this.file && this.file.size > 24 * 1024 * 1024)
      throw Error('ファイルは24 MiB以下にしてください。');
    const suffix = this.file ? this.file.name.slice(this.file.name.lastIndexOf('.')) : '';
    const req = {
      parameters: this.p,
      model: this.id,
      label: $('label').value,
      suffix,
      reuse: this.reuse?.id,
      series,
    };
    return new Blob([JSON.stringify(req), '\n', this.file || '']);
  }
}
