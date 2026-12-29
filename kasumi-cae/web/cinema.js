// Lit pictures of the solution: high dynamic range, light that bends and
// casts shadows, and a picture that keeps refining while nothing moves.
import { program, texture } from './gl.js';
import * as glsl from './cinema-glsl.js';
import { halton } from './flow.js';

const SAMPLES = 72;

export class Cinema {
  constructor(gl) {
    this.gl = gl;
    this.ok = Boolean(gl.getExtension('EXT_color_buffer_float'));
    gl.getExtension('OES_texture_float_linear');
    this.made = {};
    this.targets = {};
    this.volumes = {};
    this.count = 0;
    this.blank = gl.createVertexArray();
  }
  shader(name) {
    return (this.made[name] ||= program(this.gl, ...glsl[name], name));
  }
  // More samples would still improve the picture.
  get refining() {
    return this.count > 0 && this.count < SAMPLES;
  }
  restart() {
    this.count = 0;
  }
  free() {
    const { gl } = this;
    for (const t of Object.values(this.targets)) {
      t.maps.forEach((m) => m.free());
      gl.deleteFramebuffer(t.frame);
    }
    for (const v of Object.values(this.volumes)) v.free();
    this.targets = {};
    this.volumes = {};
    this.count = 0;
  }
  // A picture to draw into. It is kept until its size changes.
  target(name, size, format = 'rgba16f', { count = 1, linear = true } = {}) {
    const { gl } = this,
      old = this.targets[name];
    if (old && old.size[0] === size[0] && old.size[1] === size[1]) return old;
    if (old) {
      old.maps.forEach((m) => m.free());
      gl.deleteFramebuffer(old.frame);
    }
    const maps = Array.from({ length: count }, () => texture(gl, { size, format, linear })),
      frame = gl.createFramebuffer();
    gl.bindFramebuffer(gl.FRAMEBUFFER, frame);
    maps.forEach((m, i) => gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0 + i, gl.TEXTURE_2D, m.texture, 0));
    gl.drawBuffers(maps.map((_, i) => gl.COLOR_ATTACHMENT0 + i));
    return (this.targets[name] = { size, maps, map: maps[0], frame });
  }
  volume(name, size, format, options = {}) {
    const old = this.volumes[name];
    if (old && old.size.every((n, i) => n === size[i])) return old;
    old?.free();
    return (this.volumes[name] = texture(this.gl, { size, format, linear: true, ...options }));
  }
  into(target) {
    const { gl } = this;
    gl.bindFramebuffer(gl.FRAMEBUFFER, target.frame);
    gl.viewport(0, 0, ...target.size);
  }
  // One triangle over the whole target.
  fill(name, values) {
    const { gl } = this;
    this.shader(name).use(values);
    gl.bindVertexArray(this.blank);
    gl.drawArrays(gl.TRIANGLES, 0, 3);
  }
  // Every layer of a volume, one triangle each.
  layers(name, volume, values) {
    const { gl } = this,
      [w, h, d] = volume.size,
      shader = this.shader(name);
    this.layerFrame ||= gl.createFramebuffer();
    gl.bindFramebuffer(gl.FRAMEBUFFER, this.layerFrame);
    gl.viewport(0, 0, w, h);
    shader.use(values);
    gl.bindVertexArray(this.blank);
    const at = gl.getUniformLocation(shader.id, 'layer');
    for (let k = 0; k < d; k++) {
      gl.framebufferTextureLayer(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0, volume.texture, 0, k);
      gl.uniform1i(at, k);
      gl.drawArrays(gl.TRIANGLES, 0, 3);
    }
  }
  mipmap(map, filter) {
    const { gl } = this;
    gl.bindTexture(map.target, map.texture);
    gl.texParameteri(map.target, gl.TEXTURE_MIN_FILTER, filter);
    gl.generateMipmap(map.target);
  }
  // Offsets of this sample. The first one sits in the middle of the pixel,
  // on the axis of the lens and at the centre of the lamp.
  sample(size, still) {
    const k = still ? this.count : 0;
    if (!k) return { pixel: [0, 0], disc: [0, 0], lens: [0, 0], turn: 0 };
    const round = (a, b) => {
      const r = Math.sqrt(halton(k, a)),
        t = 2 * Math.PI * halton(k, b);
      return [r * Math.cos(t), r * Math.sin(t)];
    };
    // A soft pixel, a little wider than one.
    const tent = (u) => (u < 0.5 ? Math.sqrt(2 * u) - 1 : 1 - Math.sqrt(2 - 2 * u));
    return {
      pixel: [(1.5 * tent(halton(k, 2))) / size[0], (1.5 * tent(halton(k, 3))) / size[1]],
      disc: round(5, 7),
      lens: round(11, 13),
      turn: halton(k, 17),
    };
  }
  // Take one more sample drawn by `paint(size, sample)` and show the mean.
  show(size, still, paint, { bloom = 0.5, corner = 0.28 } = {}) {
    const { gl } = this;
    if (!still) this.count = 0;
    gl.disable(gl.BLEND);
    gl.disable(gl.DEPTH_TEST);
    gl.depthMask(false);
    const fresh = this.target('fresh', size, 'rgba16f', { linear: false });
    paint(size, this.sample(size, still), fresh);
    const pair = [this.target('sumA', size), this.target('sumB', size)],
      to = pair[this.count % 2],
      kept = pair[1 - (this.count % 2)];
    this.into(to);
    this.fill('gather', { fresh: fresh.map, kept: kept.map, share: 1 / (this.count + 1) });
    this.count++;
    const glow = bloom ? this.glow(to) : to;
    gl.bindFramebuffer(gl.FRAMEBUFFER, null);
    gl.viewport(0, 0, ...size);
    this.fill('finish', { map: to.map, glow: glow.map, bloom, corner, seed: 7.3 * (this.count % 8) });
    gl.enable(gl.BLEND);
    gl.depthMask(true);
  }
  // Light that spreads in the lens, from values above 1 only.
  glow(from) {
    const { gl } = this,
      chain = [];
    let last = from;
    for (let k = 0; k < 6; k++) {
      const size = last.size.map((n) => Math.max(2, n >> 1)),
        t = this.target('glow' + k, size);
      this.into(t);
      this.fill('shrink', { map: last.map, bright: k === 0 });
      chain.push((last = t));
    }
    gl.enable(gl.BLEND);
    gl.blendFunc(gl.ONE, gl.ONE);
    for (let k = chain.length - 1; k > 0; k--) {
      this.into(chain[k - 1]);
      this.fill('grow', { map: chain[k].map, amount: 0.75 });
    }
    gl.disable(gl.BLEND);
    gl.blendFunc(gl.ONE, gl.ONE_MINUS_SRC_ALPHA);
    return chain[0];
  }

  // ---- water ---------------------------------------------------------------
  // The stored times on the graphics card, prepared once each.
  stored(t, k) {
    const { gl } = this;
    this.kept ||= new Map();
    if (this.film !== t.movie) {
      this.film = t.movie;
      for (const v of this.kept.values()) v.free();
      this.kept.clear();
      for (const v of this.spare || []) v.free();
      this.spare = [];
    }
    if (this.kept.has(k)) return this.kept.get(k);
    const [, nz, ny, nx] = t.size,
      frame = t.movie.frame(k);
    // Four times stay; the oldest gives its memory to the new one.
    let slot;
    if (this.kept.size >= 4) {
      const [old] = this.kept.keys();
      slot = this.kept.get(old);
      this.kept.delete(old);
    } else {
      const full = texture(gl, { size: [nx + 2, nz + 2, ny + 1], format: 'rg8', linear: true }),
        drift = texture(gl, { size: [nx / 2, ny / 2, nz / 2], format: 'rgb8s', linear: true });
      slot = { full, drift, free: () => (full.free(), drift.free()) };
    }
    const raw = this.volume('raw', [nx, ny, nz], 'r8');
    raw.write(frame.liquid);
    slot.drift.write(frame.drift);
    this.layers('ripen', slot.full, { raw });
    this.kept.set(k, slot);
    return slot;
  }
  // The water at the shown time, as one smooth volume.
  sea(t, { a, b, blend }) {
    const [, nz, ny, nx] = t.size,
      [L, H, W] = t.box,
      cell = L / nx,
      fine = Math.max(1, Math.min(256, 2 * nx) / nx);
    const sea = this.volume('sea', [nx + 2, nz + 2, ny + 1].map((n) => Math.round(n * fine)), 'rg16f'),
      from = this.stored(t, a),
      to = this.stored(t, b),
      gap = t.time[b] - t.time[a];
    this.layers('sea', sea, {
      before: from.full,
      after: to.full,
      driftA: from.drift,
      driftB: to.drift,
      size: [L, H, W],
      reach: [blend * gap, (1 - blend) * gap, 0],
      speed: [t.movie.speed[a], t.movie.speed[b]],
      blend,
      cell,
      count: sea.size[2],
    });
    this.mipmap(sea, this.gl.LINEAR_MIPMAP_NEAREST);
    return { sea, from, to, edge: cell, speed: [t.movie.speed[a], t.movie.speed[b]], blend };
  }
  tank(size, t, view) {
    const { gl } = this,
      { still, cam, moment, radii } = view,
      [L, H, W] = t.box;
    this.show(
      size,
      still,
      (_, sample, fresh) => {
        const now = [moment.a, moment.b, moment.blend, t.movie.id].join();
        if (this.count === 0 && this.at !== now) {
          this.wave = this.sea(t, moment);
          this.at = now;
        }
        // A lamp of some width: its shadow and its caustics are soft.
        const wide = 0.035,
          k = [0.24 + wide * sample.disc[0], 0.93, 0.2 + wide * sample.disc[1]],
          n = Math.hypot(...k),
          key = k.map((v) => v / n);
        const shared = {
          sea: this.wave.sea,
          size: t.box,
          edge: this.wave.edge,
          top: Math.min(H, moment.top),
          absorb: [6.4, 1.5, 0.78].map((v) => (v * t.ink) / L),
          key,
          place: moment.place,
          pole: moment.pole,
          radii,
          count: moment.count,
        };
        const side = view.light ? 256 : 448,
          texels = view.light ? 512 : 1024;
        const beams = this.target('beams', [side, side], 'rgba32f', { count: 3, linear: false }),
          pool = this.target('pool', [texels, texels]);
        this.into(beams);
        this.fill('beams', { ...shared, bend: [1.329, 1.333, 1.338] });
        this.into(pool);
        gl.clearColor(0, 0, 0, 1);
        gl.clear(gl.COLOR_BUFFER_BIT);
        gl.enable(gl.BLEND);
        gl.blendFunc(gl.ONE, gl.ONE);
        beams.maps.forEach((map, c) => {
          gl.colorMask(c === 0, c === 1, c === 2, false);
          this.shader('pool').use({ beams: map, side, texels });
          gl.bindVertexArray(this.blank);
          gl.drawArrays(gl.TRIANGLES, 0, 6 * (side - 1) ** 2);
        });
        gl.colorMask(true, true, true, true);
        gl.disable(gl.BLEND);
        gl.blendFunc(gl.ONE, gl.ONE_MINUS_SRC_ALPHA);
        this.mipmap(pool.map, gl.LINEAR_MIPMAP_LINEAR);
        const flat = Math.hypot(L / 2 - cam.eye[0], W / 2 - cam.eye[2]) || 1,
          far = Math.hypot(L / 2 - cam.eye[0], H / 2 - cam.eye[1], W / 2 - cam.eye[2]),
          wideLens = 0.0014 * far;
        this.into(fresh);
        this.fill('tank', {
          ...shared,
          pool: pool.map,
          // Light that the coloured water sends back. Dense colour looks
          // bright, not black.
          dye: [0.02, 0.118, 0.142].map((v) => (v * t.ink ** 1.12) / L),
          eye: cam.eye,
          back: cam.back,
          right: cam.right,
          over: cam.over,
          shift: sample.pixel.map((v) => 2 * v),
          lens: sample.lens.map((v) => v * wideLens),
          focus: still && this.count ? far * 0.97 : 0,
          aim: [(L / 2 - cam.eye[0]) / flat, (W / 2 - cam.eye[2]) / flat],
          lamp: [1.62, 1.56, 1.46],
          base: 0.022 * L,
          tiles: view.tiles,
          paint: view.paint || 0,
          lut: view.lut,
          range: view.range || [0, 1],
          driftA: this.wave.from.drift,
          driftB: this.wave.to.drift,
          speed: this.wave.speed,
          blend: this.wave.blend,
        });
      },
      { bloom: 0.45, corner: 0.22 },
    );
  }
}
