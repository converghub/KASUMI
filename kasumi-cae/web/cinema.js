// Lit pictures of the solution: high dynamic range, light that bends and
// casts shadows, and a picture that keeps refining while nothing moves.
import { program, texture, mat, dot } from './gl.js';
import * as glsl from './cinema-glsl.js';
import { halton } from './flow.js';

const SAMPLES = 72;
const LAMP = [1.62, 1.56, 1.46];
const unit = (v) => v.map((x) => x / Math.hypot(...v));

export class Cinema {
  constructor(gl) {
    this.gl = gl;
    this.ok = Boolean(gl.getExtension('EXT_color_buffer_float'));
    gl.getExtension('OES_texture_float_linear');
    this.made = {};
    this.targets = {};
    this.volumes = {};
    this.count = 0;
    this.burst = 1; // samples in one picture while something moves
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
    for (const t of Object.values(this.targets)) this.drop(t);
    for (const v of Object.values(this.volumes)) v.free();
    for (const v of this.kept?.values() || []) v.free();
    this.kept = this.film = this.at = null;
    this.targets = {};
    this.volumes = {};
    this.count = 0;
  }
  // A picture to draw into. It is kept until its size changes.
  target(name, size, format = 'rgba16f', { count = 1, linear = true, deep = false } = {}) {
    const { gl } = this,
      old = this.targets[name];
    if (old && old.size[0] === size[0] && old.size[1] === size[1]) return old;
    if (old) this.drop(old);
    const maps = Array.from({ length: count }, () => texture(gl, { size, format, linear })),
      frame = gl.createFramebuffer();
    gl.bindFramebuffer(gl.FRAMEBUFFER, frame);
    maps.forEach((m, i) => gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0 + i, gl.TEXTURE_2D, m.texture, 0));
    gl.drawBuffers(maps.map((_, i) => gl.COLOR_ATTACHMENT0 + i));
    const made = (this.targets[name] = { size, maps, map: maps[0], frame });
    if (deep) this.deepen(made, texture(gl, { size, format: 'depth' })).owns = true;
    return made;
  }
  // A second frame on the same picture, with a depth. Reading that depth
  // while drawing into the first frame is allowed.
  deepen(target, depth) {
    const { gl } = this;
    if (target.depth === depth) return target;
    target.deepFrame ||= gl.createFramebuffer();
    gl.bindFramebuffer(gl.FRAMEBUFFER, target.deepFrame);
    gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0, gl.TEXTURE_2D, target.map.texture, 0);
    gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.DEPTH_ATTACHMENT, gl.TEXTURE_2D, depth.texture, 0);
    target.depth = depth;
    return target;
  }
  drop(t) {
    const { gl } = this;
    t.maps.forEach((m) => m.free());
    gl.deleteFramebuffer(t.frame);
    if (t.deepFrame) gl.deleteFramebuffer(t.deepFrame);
    if (t.owns) t.depth.free();
  }
  volume(name, size, format, options = {}) {
    const old = this.volumes[name];
    if (old && old.size.every((n, i) => n === size[i])) return old;
    old?.free();
    return (this.volumes[name] = texture(this.gl, { size, format, linear: true, ...options }));
  }
  into(target, deep = false) {
    const { gl } = this;
    gl.bindFramebuffer(gl.FRAMEBUFFER, deep ? target.deepFrame : target.frame);
    gl.viewport(0, 0, ...target.size);
  }
  // One triangle over the whole target.
  fill(name, values) {
    const { gl } = this;
    this.shader(name).use(values);
    gl.bindVertexArray(this.blank);
    gl.drawArrays(gl.TRIANGLES, 0, 3);
  }
  // Layers of a volume, one triangle each.
  layers(name, volume, values, from = 0, to = volume.size[2]) {
    const { gl } = this,
      [w, h] = volume.size,
      shader = this.shader(name);
    this.layerFrame ||= gl.createFramebuffer();
    gl.bindFramebuffer(gl.FRAMEBUFFER, this.layerFrame);
    gl.viewport(0, 0, w, h);
    shader.use(values);
    gl.bindVertexArray(this.blank);
    const at = gl.getUniformLocation(shader.id, 'layer');
    for (let k = from; k < Math.min(to, volume.size[2]); k++) {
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
  sample(size) {
    const k = this.count % 1024;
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
  // how: 'still' keeps the mean of all samples, 'calm' a mean that forgets
  // while only the smoke moves, 'moving' the newest sample alone.
  show(size, how, paint, { bloom = 0.5, corner = 0.28, knee = 0.8 } = {}) {
    const { gl } = this;
    if (how === 'moving') this.count = 0;
    else if (how === 'still' && this.how === 'calm') this.count = Math.min(this.count, 8);
    this.how = how;
    gl.disable(gl.BLEND);
    gl.disable(gl.DEPTH_TEST);
    gl.depthMask(false);
    const fresh = this.target('fresh', size, 'rgba16f', { linear: false }),
      pair = [this.target('sumA', size), this.target('sumB', size)],
      // A finished picture stays while only marks on it move.
      rounds = how === 'moving' ? this.burst : how === 'still' && this.count >= SAMPLES && this.last?.size === size.join() ? 0 : 1;
    for (let k = 0; k < rounds; k++) {
      const from = paint(size, this.sample(size), fresh) || fresh;
      this.into(pair[this.count % 2]);
      this.fill('gather', { fresh: from.map, kept: pair[1 - (this.count % 2)].map, share: Math.max(1 / (this.count + 1), how === 'calm' ? 0.11 : 0) });
      this.last = { size: size.join(), from, to: pair[this.count % 2] };
      this.count++;
    }
    const { from, to } = this.last;
    const glow = bloom ? this.glow(to) : to;
    gl.bindFramebuffer(gl.FRAMEBUFFER, null);
    gl.viewport(0, 0, ...size);
    gl.enable(gl.DEPTH_TEST);
    gl.depthFunc(gl.ALWAYS);
    gl.depthMask(true);
    const deep = from.depth;
    this.fill('finish', { map: to.map, glow: glow.map, depth: deep || to.map, deep: Boolean(deep), bloom, corner, knee, seed: 7.3 * (this.count % 8) });
    gl.depthFunc(gl.LEQUAL);
    gl.enable(gl.BLEND);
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
      { how, cam, moment, radii } = view,
      [L, H, W] = t.box;
    this.show(
      size,
      how,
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
          focus: this.count ? far * 0.97 : 0,
          aim: [(L / 2 - cam.eye[0]) / flat, (W / 2 - cam.eye[2]) / flat],
          lamp: LAMP,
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

  // ---- waves along one direction -------------------------------------------
  // The same table, light and lens for both kinds of block.
  lane(size, view, name = 'lane', deep = 0.2) {
    const { how, cam, key, ...rest } = view;
    this.show(
      size,
      how,
      (_, sample, fresh) => {
        const flat = Math.hypot(0.5 - cam.eye[0], deep - cam.eye[2]) || 1;
        this.into(fresh);
        this.fill(name, {
          ...rest,
          eye: cam.eye,
          back: cam.back,
          shift: sample.pixel.map((v) => 2 * v),
          turn: this.count ? sample.turn : 0.5,
          key: unit([key[0] + 0.045 * sample.disc[0], key[1], key[2] + 0.045 * sample.disc[1]]),
          lamp: LAMP,
          aim: [(0.5 - cam.eye[0]) / flat, (deep - cam.eye[2]) / flat],
        });
      },
      { bloom: 0.42, corner: 0.2, knee: 0.92 },
    );
  }

  // ---- values over a plane as a solid model --------------------------------
  // `f` is the plane of the stage. Its heights are prepared when its values
  // or the range of the colours change.
  relief(size, f, view) {
    const { gl } = this,
      { how, cam, key, sheet, scale, size: block } = view;
    this.show(
      size,
      how,
      (_, sample, fresh) => {
        const { lo, hi } = f,
          wide = hi[0] - lo[0],
          tall = hi[1] - lo[1],
          fine = Math.min(4, Math.max(1, 1500 / Math.max(f.w, f.h))),
          count = [f.w, f.h].map((n) => Math.max(8, Math.round(n * fine))),
          rough = this.target('rough', count),
          weft = this.target('weft', [f.w, f.h]),
          bed = this.target('bed', count),
          stamp = [f.version, ...sheet.range, scale].join();
        if (bed.stamp !== stamp) {
          this.into(rough);
          this.fill('bed', { ...sheet, scale });
          this.into(weft);
          this.fill('weft', { bed: rough.map, cell: [1 / f.w, 1 / f.h] });
          this.into(bed);
          this.fill('comb', { bed: rough.map, weft: weft.map, plane: [wide * scale, tall * scale], cell: scale * Math.min(f.dx, f.dy) });
          bed.stamp = stamp;
        }
        const edges = f.solids.flatMap((loop) => loop.flatMap((p, i) => [...p, ...loop[(i + 1) % loop.length]]));
        let edge = bed;
        if (edges.length) {
          const across = 1400 / Math.max(wide, tall);
          edge = this.target('edge', [wide, tall].map((v) => Math.max(8, Math.round(v * across))), 'rg16f');
          if (edge.stamp !== f.key) {
            const n = edges.length / 4,
              rows = Math.ceil(n / 512),
              data = new Float32Array(4 * 512 * rows);
            data.set(edges);
            const rim = texture(gl, { size: [512, rows], format: 'rgba32f', data });
            this.into(edge);
            this.fill('edge', { rim, edges: n, box: sheet.box, scale });
            rim.free();
            edge.stamp = f.key;
          }
        }
        const solid = this.target('solid', size, 'rgba16f', { linear: false, deep: true }),
          flat = Math.hypot(block[0] / 2 - cam.eye[0], block[2] / 2 - cam.eye[2]) || 1;
        this.into(solid, true);
        gl.enable(gl.DEPTH_TEST);
        gl.depthFunc(gl.ALWAYS);
        gl.depthMask(true);
        this.fill('relief', {
          ...sheet,
          ...view.more,
          back: cam.back,
          view: cam.view,
          eye: cam.eye,
          size: block,
          bed: bed.map,
          edge: edge.map,
          solids: edges.length > 0,
          shift: sample.pixel.map((v) => 2 * v),
          turn: this.count ? sample.turn : 0.5,
          key: unit([key[0] + 0.05 * sample.disc[0], key[1], key[2] + 0.05 * sample.disc[1]]),
          lamp: LAMP,
          aim: [(block[0] / 2 - cam.eye[0]) / flat, (block[2] / 2 - cam.eye[2]) / flat],
        });
        gl.disable(gl.DEPTH_TEST);
        gl.depthFunc(gl.LEQUAL);
        gl.depthMask(false);
        return solid;
      },
      { bloom: 0.32, corner: 0.2, knee: 0.94 },
    );
  }

  // ---- flow around and through things --------------------------------------
  // Where the air at every point came in and how long ago. The map takes a
  // few frames; `share` tells how much of it is ready.
  origins(s) {
    if (s.air) return s.air;
    const { gl } = this,
      { lo, hi, n, grid, fluid } = s.flow,
      [a, b, c] = grid.channels,
      flow = new Float32Array(4 * a.length);
    for (let i = 0; i < a.length; i++)
      if (a[i] === a[i]) flow.set([a[i], b[i], c[i], fluid ? fluid[i] : 1], 4 * i);
    const span = hi.map((v, i) => v - lo[i]),
      // A plane flow needs few layers, so its own plane gets more points.
      voxel = s.plane ? Math.sqrt((span[0] * span[1]) / 4.2e5) : Math.cbrt((span[0] * span[1] * span[2]) / 3.4e6),
      room = s.hi.map((v, i) => v - s.lo[i]),
      size = span.map((v, i) => (s.plane && i === 2 ? 6 : Math.max(8, Math.min(1400, Math.round(v / voxel))))),
      fine = gl.getExtension('OES_texture_float_linear') ? 'rgba32f' : 'rgba16f';
    s.air = {
      flow: texture(gl, { size: n, format: 'rgba16f', data: flow, linear: true }),
      map: texture(gl, { size, format: fine, linear: true }),
      ease: texture(gl, { size, format: 'rgba16f', linear: true }),
      veil: texture(gl, { size: room.map((v) => Math.max(8, Math.round((v / Math.max(...room)) * 128))), format: 'rgba16f', linear: true }),
      size,
      voxel: Math.max(...span.map((v, i) => v / size[i])),
      box: this.warp(s),
      done: 0,
      free() {
        for (const k of ['flow', 'map', 'ease', 'veil']) this[k].free();
      },
    };
    return s.air;
  }
  // Finer cells of the map around the body and its wake.
  warp({ flow: { lo, hi }, bend }) {
    const box = { airLow: lo, airHigh: hi, bent: Boolean(bend), bendAt: lo, bendBy: [1, 1, 1], bendLow: lo, bendHigh: hi };
    if (!bend) return box;
    const end = (v) => v.map((x, i) => Math.asinh((x - bend.at[i]) / bend.by[i]));
    return { ...box, bendAt: bend.at, bendBy: bend.by, bendLow: end(lo), bendHigh: end(hi) };
  }
  // One more part of the map. True when it is complete.
  trace(s, rake) {
    const { air } = s,
      depth = air.size[2],
      { box } = air;
    if (air.done >= depth + 1) return true;
    const part = Math.max(1, Math.ceil(depth / 14));
    this.gl.disable(this.gl.BLEND);
    this.gl.disable(this.gl.DEPTH_TEST);
    if (air.done < depth) {
      this.layers('origin', air.map, { flow: air.flow, ...box, pace: s.grid.typical, size: s.bend?.size ?? 1e9, count: depth }, air.done, air.done + part);
      air.done = Math.min(depth, air.done + part);
    } else {
      this.layers('ease', air.ease, { map: air.map, ...box, thick: rake[3] });
      air.done = depth + 1;
    }
    return air.done > depth;
  }
  space(size, s, view) {
    const { gl } = this,
      { how, cam, smoke } = view,
      { lo, hi } = s,
      M = cam.M,
      k = Math.hypot(M[0], M[1], M[2]),
      pose = [0, 1, 2, 4, 5, 6, 8, 9, 10].map((i) => M[i] / k),
      // A direction in the room, in the axes of the data.
      home = (v) => [0, 1, 2].map((i) => dot(pose.slice(3 * i, 3 * i + 3), v)),
      up = home([0, 1, 0]),
      ground = dot(up, lo),
      flat = Math.hypot(cam.far[0], cam.far[2]) || 1,
      duct = s.duct ? [s.duct.y, s.duct.z, s.duct.outer, s.duct.inner || -1] : [0, 0, 0, 0];
    // The scene mirrored in the table.
    const mirror = new Float32Array(16);
    for (let c = 0; c < 3; c++) for (let r = 0; r < 3; r++) mirror[4 * c + r] = (r === c ? 1 : 0) - 2 * up[r] * up[c];
    for (let r = 0; r < 3; r++) mirror[12 + r] = 2 * ground * up[r];
    mirror[15] = 1;
    this.show(
      size,
      how,
      (_, sample, fresh) => {
        const wide = 0.045,
          key = unit([view.key[0] + wide * sample.disc[0], view.key[1], view.key[2] + wide * sample.disc[1]]),
          toKey = home(key),
          jitter = sample.pixel.map((v) => 2 * v),
          nudge = (m) => {
            const o = Float32Array.from(m);
            for (let c = 0; c < 4; c++) for (let r = 0; r < 2; r++) o[4 * c + r] += jitter[r] * m[4 * c + 3];
            return o;
          };
        const world = {
          pose,
          low: lo,
          high: hi,
          key,
          lamp: LAMP,
          aim: [-cam.far[0] / flat, -cam.far[2] / flat],
          veiled: Boolean(smoke),
          veil: smoke ? s.air.veil : (this.clear3 ||= texture(gl, { size: [1, 1, 1], data: new Uint8Array(4).fill(255) })),
        };
        const air = smoke && {
          map: s.air.map,
          ease: s.air.ease,
          flow: s.air.flow,
          low: lo,
          high: hi,
          ...s.air.box,
          dye: view.dye,
          duct,
          rake: smoke.rake,
          rows: smoke.rows,
          behind: smoke.behind || [0, 0],
          mix2: smoke.mix || [1, 0],
          now: smoke.now,
          age: smoke.age,
          beat: smoke.beat,
          cross: smoke.cross,
          thick: smoke.thick,
          milk: smoke.milk,
          style: smoke.style,
          toKey,
          boxLow: smoke.box ? smoke.box[0] : s.flow.lo,
          boxHigh: smoke.box ? smoke.box[1] : s.flow.hi,
          cloud: s.cloud || s.air.flow,
          lut: view.lut,
          window: view.window || [0, 1],
          tint: view.tint && s.cloud ? 0.75 : 0,
        };
        gl.depthMask(true);
        if (air) {
          // Shadows are gathered from threads as wide as the steps, with the
          // same amount of smoke in each.
          const step = Math.max(s.air.voxel, (hi[1] - lo[1]) / 60),
            w = smoke.rake[3],
            broad = Math.max(w, step);
          this.layers('veil', s.air.veil, {
            ...air,
            rake: [...smoke.rake.slice(0, 3), broad],
            milk: smoke.milk * (smoke.style === 1 ? 1 : (w / broad) ** 2),
            count: s.air.veil.size[2],
          });
        }
        const solids = (m, eye) => {
          const see = { ...world, view: nudge(m), eye };
          gl.enable(gl.DEPTH_TEST);
          if (s.mesh) {
            this.shader('skin').use({ ...see, tone: view.tone, rise: view.rise, gloss: view.gloss, ...view.surface });
            s.mesh.draw();
          }
          if (s.core) {
            this.shader('skin').use({ ...see, tone: [0.5, 0.51, 0.53], tinted: false, range: [0, 1], rise: [lo[1], hi[1]], gloss: 0.6, lut: view.lut });
            s.core.draw();
          }
          for (const cords of view.cords) {
            this.shader('cord').use({ ...see, plain: false, tone: [0, 0, 0], ...cords });
            cords.mesh.draw();
          }
          if (view.sheets.length && s.cloud) {
            // Pushed back a little so boundary lines on a face stay visible.
            gl.enable(gl.POLYGON_OFFSET_FILL);
            gl.polygonOffset(4, 64);
            for (const [corner, right, over, shade] of view.sheets) {
              this.shader('plate').use({ ...see, cloud: s.cloud, lut: view.lut, corner, right, up: over, window: view.window, duct, bands: view.bands, shade });
              gl.bindVertexArray(this.blank);
              gl.drawArrays(gl.TRIANGLE_STRIP, 0, 4);
            }
            gl.disable(gl.POLYGON_OFFSET_FILL);
          }
        };
        const image = this.target('mirror', size.map((n) => Math.max(2, n >> 1)), 'rgba16f', { deep: true });
        this.into(image, true);
        gl.clearColor(0, 0, 0, 0);
        gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT);
        solids(mat.mul(cam.view, mirror), mat.apply(mirror, cam.eye).slice(0, 3));
        const solid = this.target('solid', size, 'rgba16f', { linear: false, deep: true });
        this.into(solid, true);
        gl.clear(gl.DEPTH_BUFFER_BIT);
        gl.disable(gl.DEPTH_TEST);
        gl.depthMask(false);
        const shift = jitter.map((v) => -v),
          rays = { back: cam.back, eye: cam.eye, shift };
        this.fill('stand', { ...world, ...rays, mirror: image.map, tiles: view.tiles, block: view.block });
        gl.depthMask(true);
        solids(cam.view, cam.eye);
        gl.depthMask(false);
        const glass = (side) => {
          gl.enable(gl.BLEND);
          this.shader('shell').use({ ...world, view: nudge(cam.view), eye: cam.eye, side });
          s.shell.draw();
          gl.disable(gl.BLEND);
        };
        if (s.shell) glass(-1);
        gl.disable(gl.DEPTH_TEST);
        let last = solid;
        // Dye fills a pipe; behind a body only the circling air is dyed.
        if (air && (smoke.style === 1 || smoke.box)) {
          this.into(fresh);
          this.fill('drift', {
            ...world,
            ...rays,
            ...air,
            solid: solid.map,
            depth: solid.depth,
            turn: sample.turn,
            steps: smoke.style === 0 ? 70 : view.light ? 110 : 190,
          });
          last = this.deepen(fresh, solid.depth);
        }
        if (view.fog && s.cloud) {
          gl.enable(gl.BLEND);
          this.into(last);
          this.fill('fog', { ...world, ...rays, cloud: s.cloud, lut: view.lut, depth: solid.depth, duct, window: view.window, turn: sample.turn, ...view.fog });
          gl.disable(gl.BLEND);
        }
        if (smoke?.threads.length) {
          const mist = this.deepen(this.target('mist', size, 'rgba16f', { linear: false }), solid.depth);
          this.into(mist, true);
          gl.clear(gl.COLOR_BUFFER_BIT);
          gl.enable(gl.DEPTH_TEST);
          gl.enable(gl.BLEND);
          gl.blendFunc(gl.ONE, gl.ONE);
          gl.bindVertexArray(this.blank);
          for (const { paths, count, strength, rings, around, shells, shift } of smoke.threads) {
            this.shader('thread').use({ ...world, ...air, paths, strength, shift, rings, around, shells, thin: (2.1 * smoke.rake[3]) / shells, inner: (0.5 + 0.754877 * this.count) % 1, view: nudge(cam.view), eye: cam.eye });
            gl.bindVertexArray(this.blank);
            gl.drawArraysInstanced(gl.TRIANGLE_STRIP, 0, 2 * rings, count * shells * around);
          }
          gl.disable(gl.DEPTH_TEST);
          gl.blendFunc(gl.ONE, gl.ONE_MINUS_SRC_ALPHA);
          this.into(last);
          this.fill('mist', { map: mist.map });
          gl.disable(gl.BLEND);
        }
        if (s.wave) {
          // A shock as a thin bright sheet.
          this.into(last, true);
          gl.enable(gl.DEPTH_TEST);
          gl.enable(gl.BLEND);
          this.shader('wave').use({ ...world, view: nudge(cam.view), eye: cam.eye });
          s.wave.draw();
          gl.disable(gl.BLEND);
          gl.disable(gl.DEPTH_TEST);
        }
        if (s.shell) {
          this.into(last, true);
          gl.enable(gl.DEPTH_TEST);
          glass(1);
          gl.disable(gl.DEPTH_TEST);
        }
        return last;
      },
      { bloom: 0.4, corner: 0.2, knee: 0.9 },
    );
  }
}
