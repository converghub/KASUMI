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
  modelNames,
  modelDim,
  isBody,
  icon,
} from './util.js';

const gridLevels = [32, 48, 64, 96, 128, 192];

export function choice(k, v, options, unit) {
  if (k === 'mesh') {
    const n = gridLevels[v - 1];
    return n + ' × ' + n;
  }
  return typeof options === 'object'
    ? options[v]
    : String(v) + (unit && unit !== '1' ? ' ' + unit : '');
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
  if (k === 'height' && p.shape)
    return ['round', 'annular'].includes(p.shape) ? '管内径' : '流路高さ';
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

function presetValues(model, j) {
  const obj = Object.fromEntries(model.parameters.map(([k, , , v]) => [k, v]));
  return Object.assign(obj, model.presets[j].values);
}

function selectFile(shape) {
  const ext = shape === 'solid' ? '.step,.stp,.stl,.obj' : '.csv,.txt,.dat';
  const help =
    shape === 'solid' ? '単一の閉じた立体 · 24 MiB 以下' : '外周順に x,y の2列 · 3〜500点';
  return { ext, help: help + '。中心を外接箱の中央に移し、最大幅に合わせます。' };
}

// Input geometry before voxel sampling, seen from the front.
function tank(c, x, y, scale, p) {
  const n = p.grid;
  if (!Number.isInteger(n) || n < 6 || n > 24) return;
  const width = 2 * scale,
    level = y - (scale * Math.round(p.fill * n)) / n;
  c.save();
  c.beginPath();
  c.rect(x, y - scale, width, scale);
  c.clip();
  c.fillStyle = '#f0f6f7';
  c.fillRect(x, y - scale, width, scale);
  c.fillStyle = '#c1e8f2';
  c.fillRect(x, level, width, y - level);
  c.beginPath();
  for (let i = 1; i < 2 * n; i++) {
    c.moveTo(x + (i * scale) / n, y);
    c.lineTo(x + (i * scale) / n, y - scale);
    if (i >= n) continue;
    c.moveTo(x, y - (i * scale) / n);
    c.lineTo(x + width, y - (i * scale) / n);
  }
  c.strokeStyle = '#116c8419';
  c.stroke();
  c.strokeStyle = '#2a9dc1';
  c.beginPath();
  c.moveTo(x, level);
  c.lineTo(x + width, level);
  c.stroke();
  const X = x + scale * 1.55,
    Y = y - scale * 0.75;
  if (p.swirl) {
    c.beginPath();
    for (let i = 0; i < 64; i++) {
      const angle = Math.sign(p.swirl) * i * 0.17,
        r = (i * scale * 0.17) / 64;
      c.lineTo(X + r * Math.cos(angle), Y - r * Math.sin(angle));
    }
    c.strokeStyle = '#138579';
    c.lineWidth = 1.5;
    c.stroke();
  }
  c.beginPath();
  for (let i = 0; i <= 32; i++) {
    const a = i / 32;
    if (y - scale * a > level) continue;
    c.lineTo(x + scale * (1.875 - p.bend * (a - 0.75) ** 2), y - scale * a);
  }
  for (const i of [0.12, 0.26]) {
    const a = y - (1 - i) * scale;
    c.moveTo(x + width, a);
    c.lineTo(x + scale * 1.78, a);
    c.lineTo(x + scale * 1.78 + 4, a - 3);
    c.moveTo(x + scale * 1.78, a);
    c.lineTo(x + scale * 1.78 + 4, a + 3);
  }
  c.strokeStyle = '#bb6e1b';
  c.lineWidth = 1.6;
  c.stroke();
  c.restore();
}

function dragLimit(p, k) {
  // Leave a row of fluid cell centres between the body and the wall.
  const a = (p.angle * Math.PI) / 180,
    b = (p.pitch * Math.PI) / 180;
  const u = Math.abs(Math.cos(b)) * p.size + Math.abs(Math.sin(b)) * p.span;
  const size =
    p.shape !== 'cuboid'
      ? p.size
      : k === 'cx'
        ? Math.abs(Math.cos(a)) * u + Math.abs(Math.sin(a)) * p.thickness
        : Math.abs(Math.sin(a)) * u + Math.abs(Math.cos(a)) * p.thickness;
  const limit = (size + 1 / p.grid) / 2 + 0.0001;
  return Number.isFinite(limit) ? Math.max(limit, 0.05) : 0.05;
}

export class Inspector {
  constructor(models, onchange) {
    this.models = models;
    this.changed = onchange;
    for (const [id, title] of Object.entries(modelNames)) {
      const b = h('button', h('span', icon(id)), title);
      b.dataset.type = id;
      b.onclick = () => this.select(id);
      $('models').append(b);
      option($('filter'), title, id);
    }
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
    document.querySelectorAll('#models button').forEach((b) => {
      const active = b.dataset.type === id;
      b.classList.toggle('on', active);
      b.setAttribute('aria-pressed', String(active));
    });
    setText('modelTitle', m.title);
    setText('inputUnits', ['impact', 'arc', 'coupled'].includes(id) ? '無次元' : 'SI');
    setText(
      'studyLabel',
      id === 'arc'
        ? '表示の分割数を3段階で比較'
        : id === 'impact'
          ? '時間刻みを3段階で比較'
          : '格子を3段階で比較',
    );
    setText('description', m.description);
    $('preset').replaceChildren();
    if (saved) option($('preset'), '履歴の条件', -1);
    m.presets.forEach((s, j) => option($('preset'), s.name, j));
    $('preset').value = String(saved ? -1 : index);
    if (saved) $('preset').options[0].disabled = true;
    $('label').value = saved ? saved.case.label : m.presets[index].name;
    $('form').replaceChildren();
    this.groups = new Map();
    this.fields = new Map();
    for (const [k, label, unit, , lo, hi, , group] of m.parameters) {
      if (!this.groups.has(group)) {
        const detail = el('details');
        detail.open = [
          '形状',
          '配置',
          '流体',
          '熱条件',
          '計算',
          '水槽',
          '解析対象',
          'くさび・渦',
          '衝撃波管',
          '衝撃波管・渦',
          '数値計算',
          '入射と渦',
          '物性の識別',
          '気体の入射波と渦',
        ].includes(group);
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
        if (k === 'shape' || Object.values(lo).some((v) => v.length > 10))
          lab.classList.add('wide');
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
        if (k === 'heating' && p[k] === 'developed') {
          p.generation = 0;
          p.viscous = 'on';
          this.fields.get('generation').ctrl.value = 0;
          this.fields.get('viscous').ctrl.value = 'on';
        }
        if (k === 'shape') {
          this.file = this.points = this.reuse = null;
          this.fileSection();
        }
        if (k === m.refine || k === 'case') this.steps();
        this.update();
        this.changed();
      };
      lab.append(el('span', label), ctrl);
      if (!sel) lab.append(el('small', unit));
      this.fields.set(k, { lab, ctrl, label, group });
      this.groups.get(group).list.append(lab);
    }
    if (this.groups.has('形状')) {
      const sketch = el('canvas');
      sketch.id = 'sketch';
      this.figure = h('div', sketch, el('p', null, 'fine'));
      const geometry = this.groups.get('形状').list;
      this.fileBox = el('div');
      geometry.append(this.fileBox, this.figure);
      this.observe.observe(sketch);
      this.drag(sketch);
      this.fileSection();
    }
    $('study').checked = false;
    $('setup').scrollTop = 0;
    show('error', false);
    this.update();
    this.steps();
    this.changed();
  }

  fileSection() {
    this.fileBox.replaceChildren();
    if (!['profile', 'solid'].includes(this.p.shape)) return;
    const { ext, help } = selectFile(this.p.shape),
      ctrl = el('input');
    const text = el(
      'span',
      this.reuse ? '保存した ' + this.reuse.case.geometry + ' を再使用' : help,
    );
    ctrl.type = 'file';
    ctrl.accept = ext;
    const label = h('label', ext.replaceAll(',', ' · '), ctrl, text);
    label.className = 'file';
    const choose = async (f) => {
      if (!f) return;
      this.file = f;
      this.reuse = this.points = null;
      text.textContent = f.name + '　' + help;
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
        if (
          a.length > 2 &&
          a.length <= 501 &&
          a.every((r) => r.length === 2 && r.every(Number.isFinite))
        ) {
          const xs = a.map((r) => r[0]),
            ys = a.map((r) => r[1]);
          const w = Math.max(...xs) - Math.min(...xs),
            h = Math.max(...ys) - Math.min(...ys);
          if (w > 0 && h > 0)
            this.points = a.map(([x, y]) => [
              (x - Math.min(...xs) - w / 2) / Math.max(w, h),
              (y - Math.min(...ys) - h / 2) / Math.max(w, h),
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
      ctrl.disabled =
        lab.hidden || (p.heating === 'developed' && ['generation', 'viscous'].includes(k));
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
      const G = (a + (p.gamma * dp) / 2) / (p.pressure + dp / 2);
      const hint =
        p.receiver === 'blind'
          ? '同じ圧力になる二物性を比較します。比熱比の上限は約 ' +
            fmt(G, 6) +
            (p.pressure === 0 ? '（端点を除く）。' : '。')
          : this.m.description;
      setText('description', hint);
    }
    if (this.id === 'arc') {
      const { nu, stiffness, duration } = p;
      const T = nu / stiffness;
      setText(
        'description',
        this.m.description +
          (duration > T * (1 + 1e-12)
            ? ' 観測時間が粘性の限界 ν/k ≈ ' + fmt(T) + ' を超えています。'
            : ''),
      );
    }
    if (this.id === 'thermal') {
      const inlet = p.heating === 'developed';
      setText(
        'description',
        inlet
          ? '解析解の条件は平行平板・体積発熱ゼロ・粘性発熱ありです。両壁を同温とし、入口に発達した温度分布を与えます。'
          : this.m.description,
      );
    }
    if (!this.custom && Object.keys(this.start).some((k) => p[k] !== this.start[k])) {
      const base = this.fields.get('shape') || this.fields.get('case') || this.fields.get('mode');
      $('label').value = (base?.ctrl.selectedOptions[0]?.text || this.m.title) + ' · 変更条件';
    }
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
    $('sizes').firstChild.textContent =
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
  sketch() {
    const canvas = $('sketch'),
      p = this.p;
    if (!canvas) return;
    this.figure.hidden = !isBody(p);
    if (this.figure.hidden || !canvas.clientWidth) return;
    const { c, w, h } = ctx2d(canvas);
    const coupled = this.id === 'coupled';
    const length = coupled ? 2 : p.length,
      height = coupled ? 1 : p.height;
    const scale = Math.min((w - 28) / length, (h - 20) / height);
    if (!(scale > 0) || !Number.isFinite(scale)) return;
    const W = length * scale,
      H = height * scale,
      x = (w - W) / 2,
      y = (h + H) / 2;
    this.mapping = { x, y, scale, length, height, coupled };
    const d = modelDim(this.id, p);
    const proxy = p.shape === 'solid' || (p.shape === 'profile' && !this.points);
    this.figure.lastChild.textContent =
      (proxy ? '外接寸法の目安' : d === 3 ? 'XY 配置の目安' : 'XY 配置') + ' · ドラッグで移動';
    c.fillStyle = '#e0f1f0';
    c.fillRect(x, y - H, W, H);
    c.strokeStyle = '#46908e';
    c.strokeRect(x, y - H, W, H);
    c.strokeStyle = '#589c9d';
    c.lineWidth = 1;
    if (coupled) tank(c, x, y, scale, p);
    else
      for (let i = 1; i <= 3; i++) {
        const cy = y - (i * H) / 4;
        c.beginPath();
        c.moveTo(2, cy);
        c.lineTo(x - 1, cy);
        c.lineTo(x - 5, cy - 3);
        c.moveTo(x - 1, cy);
        c.lineTo(x - 5, cy + 3);
        c.stroke();
      }
    if (!Number.isFinite(p.size) || p.size <= 0) return;
    c.save();
    c.translate(x + p.cx * scale, y - p.cy * scale);
    c.rotate((-p.angle * Math.PI) / 180);
    c.fillStyle = '#de8042';
    c.strokeStyle = '#bd5f2a';
    c.beginPath();
    const r = (p.size * scale) / 2;
    if (['circle', 'sphere'].includes(p.shape)) c.arc(0, 0, r, 0, 2 * Math.PI);
    else if (this.points) {
      this.points.forEach(([a, b], i) =>
        i ? c.lineTo(a * 2 * r, -b * 2 * r) : c.moveTo(a * 2 * r, -b * 2 * r),
      );
      c.closePath();
    } else if (proxy) {
      c.setLineDash([3, 2]);
      c.fillStyle = '#e6884735';
      c.rect(-r, -r, 2 * r, 2 * r);
    } else {
      const t = (p.thickness * scale) / 2;
      const a = (p.pitch * Math.PI) / 180;
      const s =
        d === 2 ? r : Math.abs(Math.cos(a)) * r + (Math.abs(Math.sin(a)) * p.span * scale) / 2;
      c.rect(-s, -t, 2 * s, 2 * t);
    }
    c.fill();
    c.stroke();
    c.restore();
    c.fillStyle = '#144451';
    c.font = '10px system-ui';
    const caption = coupled
      ? 'x →  2   水位  ' + fmt(Math.round(p.fill * p.grid) / p.grid, 4)
      : 'x →   ' + fmt(p.length, 4) + ' m';
    c.fillText(caption, x, Math.min(h - 2, y + 12));
  }
  drag(canvas) {
    const move = (e) => {
      if (!canvas.hasPointerCapture(e.pointerId) || !this.mapping) return;
      const { x, y, scale, length, height, coupled } = this.mapping,
        p = this.p;
      const a = coupled ? Math.min(length / 2, dragLimit(p, 'cx')) : 0;
      const b = coupled ? Math.min(height / 2, dragLimit(p, 'cy')) : 0;
      for (const [k, v] of [
        ['cx', clamp((e.offsetX - x) / scale, a, length - a)],
        ['cy', clamp((y - e.offsetY) / scale, b, height - b)],
      ]) {
        p[k] = Number(v.toPrecision(6));
        this.fields.get(k).ctrl.value = p[k];
      }
      this.update();
      this.changed();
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
        lab.closest('details').open = true;
        ctrl.focus();
        throw Error(label + ' の範囲または数値形式を確認してください。');
      }
    }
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
