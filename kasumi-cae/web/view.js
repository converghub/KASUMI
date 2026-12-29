import {
  $,
  show,
  setText,
  setPressed,
  pressed,
  ctx2d,
  clamp,
  fmt,
  units,
  request,
  option,
} from './util.js';
import { plane, skin, drawPlane, drawOrbit, backdrop } from './scene.js';

import { syncImpact } from './impact.js';

const camera = () => ({ zoom: 1, dx: 0, dy: 0, yaw: -0.63, pitch: 0.36 });

export class Viewer {
  constructor() {
    this.canvas = $('viewport');
    this.camera = camera();
    this.read = 0;
    this.dim = new ResizeObserver(() => this.render());
    this.dim.observe(this.canvas);
    $('field').onchange = () => this.fetch();
    $('followLiquid').onclick = () => {
      clearTimeout(this.debounce);
      setPressed('followLiquid', !pressed('followLiquid'));
      if ($('axis').value !== 'x') this.camera = camera();
      $('axis').value = 'x';
      this.fetch();
    };
    $('axis').onchange = () => {
      setPressed('followLiquid', false);
      this.camera = camera();
      this.fetch();
    };
    $('slice').oninput = () => {
      setPressed('followLiquid', false);
      clearTimeout(this.debounce);
      this.debounce = setTimeout(() => this.fetch(), 65);
    };
    $('frame').oninput = () => {
      this.pause();
      this.index = +$('frame').value;
      this.fetch();
    };
    $('last').onclick = () => {
      this.pause();
      this.index = -1;
      this.fetch();
    };
    $('play').onclick = () => (this.playing ? this.pause() : this.play());
    $('fit').onclick = () => this.reset();
    for (const id of ['mesh', 'lines', 'expand']) {
      $(id).onclick = () => {
        setPressed(id, !pressed(id));
        if (id === 'expand') $('display').classList.toggle('full', pressed(id));
        this.render();
      };
    }
    $('orbit').onclick = () => {
      this.pause();
      setPressed('orbit', !pressed('orbit'));
      this.reset();
      this.controls();
    };
    document.addEventListener('keydown', (e) => {
      if (e.key === 'Escape' && pressed('expand')) $('expand').click();
    });
    this.pointers();
  }
  pointers() {
    const c = this.canvas;
    let prev;
    c.ondblclick = () => this.reset();
    c.onpointerdown = (e) => {
      c.setPointerCapture(e.pointerId);
      prev = [e.clientX, e.clientY];
      show('probe', false);
    };
    c.onpointerleave = () => show('probe', false);
    c.onpointermove = (e) => {
      if (!this.arr) return;
      if (c.hasPointerCapture(e.pointerId) && prev) {
        const dx = e.clientX - prev[0],
          dy = e.clientY - prev[1];
        prev = [e.clientX, e.clientY];
        const v = this.camera;
        if (this.orbit) {
          v.yaw += dx * 0.011;
          v.pitch = clamp(v.pitch + dy * 0.01, -1.5, 1.5);
        } else {
          v.dx += dx;
          v.dy += dy;
        }
        this.render();
      } else this.probe(e.offsetX, e.offsetY);
    };
    c.onwheel = (e) => {
      if (!this.arr) return;
      e.preventDefault();
      const v = this.camera,
        zoom = clamp(v.zoom * Math.exp(-e.deltaY * 0.004), 0.65, this.orbit ? 4 : 12);
      const ratio = zoom / v.zoom;
      v.dx = (e.offsetX - c.clientWidth / 2 - 12.5) * (1 - ratio) + ratio * v.dx;
      v.dy = (e.offsetY - c.clientHeight / 2 + 6.5) * (1 - ratio) + ratio * v.dy;
      v.zoom = zoom;
      this.render();
    };
  }
  get orbit() {
    return Boolean(this.body?.xyz) && pressed('orbit');
  }
  reset() {
    this.camera = camera();
    this.render();
  }
  clear() {
    this.read++;
    this.data = null;
    this.row = null;
    this.arr = null;
    this.body = null;
    this.pick = null;
    this.pause();
    clearTimeout(this.debounce);
    setPressed('orbit', false);
    if (pressed('expand')) $('expand').click();
    show('probe', false);
    this.render();
  }
  async show(row, data, spec) {
    this.clear();
    this.row = row;
    this.data = data;
    this.dimensionless = Boolean(data.impact || data.arc);
    this.index = -1;
    this.camera = camera();
    $('axis').value = 'z';
    setPressed('followLiquid', false);
    $('slice').max = this.dimensionless ? 1000000000 : 1000;
    $('slice').value = $('slice').max / 2;
    $('field').replaceChildren();
    for (const [k, label] of data.fields) option($('field'), label, k);
    $('field').value = data.fields.some((a) => a[0] === spec.default_field)
      ? spec.default_field
      : data.fields[0][0];
    const m = data.frames?.length;
    show('player', Boolean(m));
    if (m) $('frame').max = m - 1;
    setPressed('lines', !['water', 'impact', 'arc'].includes(row.case.model));
    setPressed('mesh', false);
    this.controls();
    if (data.hasSkin) {
      try {
        const bytes = await request(row.id + '/skin', undefined, true);
        if (this.row !== row) return;
        this.body = skin(bytes);
      } catch (error) {
        if (this.row === row) this.error(error);
        return;
      }
    }
    await this.fetch();
  }
  controls() {
    const orbit = this.orbit;
    show('field', !orbit);
    show('followLiquid', Boolean(this.data?.impact) && !orbit);
    show('planeBox', this.data?.dim === 3 && !orbit);
    show('lines', this.arr?.velocity != null && !orbit);
    show('mesh', Boolean(this.body?.edges) || orbit);
    show('orbit', Boolean(this.body?.xyz));
    setText('orbit', orbit ? '断面へ戻る' : '物体表面');
    $('display').classList.toggle(
      'tall',
      orbit ||
        (this.arr?.m.dim !== 1 &&
          this.arr &&
          (this.arr.y.at(-1) - this.arr.y[0]) / (this.arr.x.at(-1) - this.arr.x[0]) > 0.53),
    );
  }
  pause() {
    this.playing = false;
    clearTimeout(this.ticket);
    setText('play', '再生');
  }
  async play() {
    if (!this.data?.frames?.length) return;
    this.playing = true;
    setText('play', '停止');
    const next = async () => {
      if (!this.playing) return;
      this.index = (this.index + 1) % this.data.frames.length;
      await this.fetch();
      if (this.playing) this.ticket = setTimeout(next, 150);
    };
    await next();
  }
  error(err) {
    this.pause();
    setText('notice', err.message);
    show('notice');
  }
  async fetch() {
    const token = ++this.read;
    if (!this.row) return;
    if (!this.playing) {
      setText('notice', '断面を読込み中');
      show('notice');
    }
    const field = $('field').value,
      axis = $('axis').value;
    const q = new URLSearchParams({
      field,
      axis,
      position: $('slice').value / $('slice').max,
      frame: this.index,
    });
    const track = this.data.impact && axis === 'x' && pressed('followLiquid');
    if (track) q.set('track', 'liquid');
    try {
      const bytes = await request(this.row.id + '/plane?' + q, undefined, true);
      if (token !== this.read) return;
      this.arr = plane(bytes);
      this.meta = this.data.fields.find((a) => a[0] === field);
      this.axis = axis;
      const m = this.arr.m;
      if (track) {
        const [a, b] = m.normalRange;
        $('slice').value = clamp((m.height - a) / (b - a), 0, 1) * $('slice').max;
      }
      this.controls();
      setText(
        'at',
        m.height == null
          ? ''
          : axis +
              ' ' +
              fmt(m.height, 4) +
              (this.dimensionless ? '' : ' m') +
              (m.trace ? ' · ' + m.trace : ''),
      );
      if (this.data.frames?.length) {
        const i = this.index >= 0 ? this.index : this.data.frames.length - 1;
        $('frame').value = i;
        setText(
          'time',
          (this.dimensionless ? 't = ' : '') +
            fmt(this.data.frames[i][1], 5) +
            (this.dimensionless ? '' : ' s') +
            (this.index < 0 ? ' · 全解像度' : ''),
        );
        if (this.data.impact) syncImpact(i);
      }
      show('notice', false);
      this.render();
    } catch (error) {
      if (token === this.read) this.error(error);
    }
  }

  probe(x, y) {
    const r = this.pick?.(x, y);
    show('probe', Boolean(r));
    if (!r) return;
    const [, name, unit] = this.orbit ? ['', '表面静圧', 'Pa'] : this.meta;
    let text =
      r.position +
      '\n' +
      (Number.isFinite(r.value) ? name + '   ' + fmt(r.value) + units(unit) : '領域外・未補間');
    if (r.component?.every(Number.isFinite))
      text +=
        '\n' +
        r.component.map((a, i) => 'u' + this.arr.m.axes[i] + ' ' + fmt(a, 4)).join('   ') +
        (this.dimensionless ? '' : ' m/s');
    setText('probe', text);
    const pop = $('probe');
    pop.style.left = clamp(x + 14, 4, this.canvas.clientWidth - pop.offsetWidth - 5) + 'px';
    pop.style.top = (y > pop.offsetHeight + 20 ? y - pop.offsetHeight - 10 : y + 12) + 'px';
  }
  render() {
    if (!this.canvas.clientWidth) return;
    const env = ctx2d(this.canvas);
    backdrop(env.c, env.w, env.h);
    show('probe', false);
    if (!this.arr) return;
    const o = this.orbit;
    const palette = o ? this.body.palette : this.arr.palette;
    const v = {
      ...this.camera,
      dimensionless: this.dimensionless,
      mesh: pressed('mesh'),
      lines: pressed('lines'),
    };
    if (palette.empty) {
      setText('notice', 'この断面には補間できる点がありません');
      show('notice');
      this.pick = null;
    } else {
      show('notice', false);
      this.pick = o
        ? drawOrbit(env, this.body, v)
        : drawPlane(env, this.arr, v, this.body, this.row.case.parameters.case === 'wedge');
    }
    $('scale').style.background = palette.gradient;
    setText('unit', o ? '表面静圧 Pa' : this.meta[1] + units(this.meta[2]));
    setText('min', fmt(palette.lo, 4));
    setText('max', fmt(palette.hi, 4));
    setText(
      'tip',
      o
        ? 'ドラッグで回転 · スクロールで拡大'
        : (this.arr.m.dim === 3 && v.lines ? '面内流線  ·  ' : '') + '数値は表示点  ·  スクロールで拡大',
    );
  }
}
