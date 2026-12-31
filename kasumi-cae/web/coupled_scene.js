// Orthographic view of the displaced reference mesh. A pick always
// identifies a stored cell. In scalar mode the strongest |reading| on
// each ray wins, carrying its original sign and its exact cell index.
import { clamp, fmt, decode } from './util.js';
import { colors } from './scene.js';

export function volume(bytes) {
  const [m, data] = decode(bytes);
  const { n, field, time } = m;
  const cells = 2 * n ** 3,
    vertices = (n + 1) ** 2 * (2 * n + 1);
  if (
    !Number.isInteger(n) ||
    m.dtype !== 'float64' ||
    data.length !== 5 * cells + 3 * vertices + n * n
  )
    throw Error('三相格子の形状と表示データが一致しません。');
  let i = 0;
  const next = (count) => data.subarray(i, (i += count));
  const s = {
    n,
    field,
    time,
    volume: true,
    material: next(cells),
    ux: next(cells),
    uy: next(cells),
    uz: next(cells),
    dx: next(vertices),
    dy: next(vertices),
    dz: next(vertices),
    front: next(n * n),
    values: next(cells),
    m: { dim: 3, axes: 'xyz' },
  };
  s.palette = colors(field, s.values);
  return s;
}

const labels = ['', '気体', '水', '固体'];
const lerp = (a, b, t) => a + t * (b - a);

function camera(w, h, v) {
  const a = Math.cos(v.yaw),
    b = Math.sin(v.yaw);
  const p = Math.cos(v.pitch),
    q = Math.sin(v.pitch);
  const breadth = 2 * Math.abs(a) + Math.abs(b);
  const height = Math.abs(p) + Math.abs(q) * (2 * Math.abs(b) + Math.abs(a));
  const scale = 0.9 * Math.min(w / breadth, h / height) * v.zoom;
  function point(x, y, z) {
    x -= 1;
    y -= 0.5;
    z -= 0.5;
    const back = a * z - b * x;
    return [
      w / 2 + scale * (a * x + b * z),
      h / 2 + scale * (q * back - p * y),
      scale * (p * back + q * y),
    ];
  }
  return { point, normal: [-p * b, q, p * a], scale, p, q };
}

function buffer(width, height, lighting = false, values = null) {
  return {
    width,
    height,
    values,
    depth: new Float32Array(width * height).fill(-Infinity),
    index: new Int32Array(width * height).fill(-1),
    shade: lighting ? new Float32Array(width * height) : null,
  };
}

function triangle(layer, id, shade, a, b, c) {
  const { width, height, index, depth, values } = layer;
  const x1 = b[0] - a[0],
    y1 = b[1] - a[1],
    z1 = b[2] - a[2];
  const x2 = c[0] - a[0],
    y2 = c[1] - a[1],
    z2 = c[2] - a[2];
  const den = x1 * y2 - x2 * y1;
  if (Math.abs(den) < 1e-8) return;
  const lo = Math.max(0, Math.ceil(Math.min(a[0], b[0], c[0]) - 0.5));
  const hi = Math.min(width - 1, Math.floor(Math.max(a[0], b[0], c[0]) - 0.5));
  const top = Math.max(0, Math.ceil(Math.min(a[1], b[1], c[1]) - 0.5));
  const end = Math.min(height - 1, Math.floor(Math.max(a[1], b[1], c[1]) - 0.5));
  const du = y2 / den,
    dv = -y1 / den;
  const score = values ? Math.abs(values[id]) : 0;
  for (let y = top; y <= end; y++) {
    let u = (lo + 0.5 - a[0]) * du - ((y + 0.5 - a[1]) * x2) / den;
    let v = (lo + 0.5 - a[0]) * dv + ((y + 0.5 - a[1]) * x1) / den;
    let i = y * width + lo;
    for (let x = lo; x <= hi; x++, i++, u += du, v += dv) {
      if (u < -1e-7 || v < -1e-7 || u + v > 1.0000001) continue;
      const z = a[2] + u * z1 + v * z2;
      const before = values && index[i] >= 0 ? Math.abs(values[index[i]]) : 0;
      if (score < before || (score === before && z <= depth[i])) continue;
      index[i] = id;
      depth[i] = z;
      if (layer.shade) layer.shade[i] = shade;
    }
  }
}

// Directional lighting on the actual warped facets.
function face(layer, id, a, b, c, d, waterline = false) {
  let shade = 0;
  if (layer.shade) {
    const x = c[0] - a[0],
      y = c[1] - a[1],
      z = c[2] - a[2];
    const u = d[0] - b[0],
      v = d[1] - b[1],
      w = d[2] - b[2];
    const nx = y * w - z * v,
      ny = z * u - x * w,
      nz = x * v - y * u;
    const mag = Math.hypot(nx, ny, nz) || 1;
    const light = ((0.39 * nz - 0.4 * nx - 0.83 * ny) * Math.sign(nz)) / mag;
    shade = (waterline ? 2 : 0) + 0.12 + 0.85 * clamp(light, 0, 1);
  }
  triangle(layer, id, shade, a, b, c);
  triangle(layer, id, shade, a, c, d);
}

// The supplied point may be the correctly rounded k/n. Multiplication
// by n can put it one ulp inside the adjacent solid (e.g. 15/11).
export function frontCoordinate(point, n) {
  const t = point * n;
  const j = Math.round(t);
  return point === j / n ? j : t;
}

// The load is specified once per (y,z) column. The fan passes through
// every supplied sample. Bound its perimeter by the contiguous gas span
// so that a displacement cannot connect a front across another phase.
function drawFront(s, frame, ribbon) {
  const { front, material, n } = s,
    nx = 2 * n;
  const { vertex, sx, slab, wave } = frame;
  const sum = new Float64Array((n + 1) ** 2),
    count = new Uint8Array(sum.length);
  const patches = [];
  for (let col = 0; col < n * n; col++) {
    const t = frontCoordinate(front[col], n);
    if (!(t >= 0 && t <= nx)) continue;
    const x = Math.min(nx - 1, Math.floor(t)),
      id = col * nx + x;
    if (material[id] !== 1) continue;
    const y = col % n,
      z = Math.floor(col / n),
      base = y * sx + z * slab;
    const j = (n + 1) * z + y;
    const corners = [j, j + 1, j + n + 2, j + n + 1];
    for (const k of corners) {
      sum[k] += t;
      count[k]++;
    }
    patches.push({ t, x, id, base, corners });
  }
  for (const { t, x, id, base, corners } of patches) {
    let left = x,
      right = x + 1;
    while (left > 0 && material[id - x + left - 1] === 1) left--;
    while (right < nx && material[id - x + right] === 1) right++;
    const nodes = [base, base + sx, base + sx + slab, base + slab];
    const quad = nodes.map((j, i) => {
      const k = corners[i],
        u = Math.max(left, Math.min(right, sum[k] / count[k]));
      const x0 = Math.min(nx - 1, Math.floor(u));
      const a = vertex[j + x0],
        b = vertex[j + x0 + 1];
      return a.map((p, k) => lerp(p, b[k], u - x0));
    });
    const center = [0, 1, 2].map(
      (k) => nodes.reduce((a, j) => a + lerp(vertex[j + x][k], vertex[j + x + 1][k], t - x), 0) / 4,
    );
    for (let k = 0; k < 4; k++) {
      const a = quad[k],
        b = quad[(k + 1) % 4];
      triangle(wave, id, 0, center, a, b);
      // Retain the silhouette when the panel is parallel to a viewing ray.
      if (ribbon) {
        const steps = Math.max(1, Math.ceil(Math.hypot(a[0] - b[0], a[1] - b[1])));
        for (let i = 0; i <= steps; i++) {
          const u = i / steps,
            px = Math.floor(lerp(a[0], b[0], u)),
            py = Math.floor(lerp(a[1], b[1], u));
          if (px < 0 || px >= wave.width || py < 0 || py >= wave.height) continue;
          const q = py * wave.width + px,
            depth = lerp(a[2], b[2], u);
          if (depth > wave.depth[q]) {
            wave.depth[q] = depth;
            wave.index[q] = id;
          }
        }
      }
    }
  }
}

function mesh(s, v, view, width, height) {
  const { n, material, dx, dy, dz } = s;
  const nx = 2 * n;
  const sx = nx + 1,
    slab = sx * (n + 1);
  const vertex = new Array(slab * (n + 1));
  const shift = v.amplify ?? 1;
  for (let z = 0, j = 0; z <= n; z++)
    for (let y = 0; y <= n; y++)
      for (let x = 0; x <= nx; x++, j++)
        vertex[j] = view.point(x / n + shift * dx[j], y / n + shift * dy[j], z / n + shift * dz[j]);

  const field = s.field === 'overview' ? null : buffer(width, height, false, s.values);
  const solid = buffer(width, height, !field),
    water = buffer(width, height, !field);
  const wave = buffer(width, height);
  const strength = (i) => (i < 0 || !Number.isFinite(s.values[i]) ? -1 : Math.abs(s.values[i]));

  // A ray through a shared face intersects both incident cells.
  function boundary(j, du, dv, left, right) {
    const l = left < 0 ? 0 : material[left];
    const r = right < 0 ? 0 : material[right];
    if (l === r && !field) return;
    const a = vertex[j],
      b = vertex[j + du],
      c = vertex[j + du + dv],
      d = vertex[j + dv];
    if (l !== r) {
      if (l === 3 || r === 3) face(solid, l === 3 ? left : right, a, b, c, d);
      else if (l === 2 || r === 2) face(water, l === 2 ? left : right, a, b, c, d, l + r === 3);
    }
    if (!field) return;
    const ls = strength(left),
      rs = strength(right);
    // A run of equal magnitudes is represented by its two outer faces.
    // The nearer one supplies both the sign and the picked cell index.
    if (ls !== rs) face(field, ls > rs ? left : right, a, b, c, d);
  }

  for (let z = 0; z <= n; z++) {
    for (let y = 0; y <= n; y++) {
      const base = z * slab + y * sx;
      for (let x = 0; x <= nx; x++) {
        const i = x + nx * (y + n * z),
          j = base + x;
        if (y < n && z < n) boundary(j, sx, slab, x ? i - 1 : -1, x === nx ? -1 : i);
        if (x < nx && z < n) boundary(j, slab, 1, y ? i - nx : -1, y === n ? -1 : i);
        if (x < nx && y < n) boundary(j, 1, sx, z ? i - nx * n : -1, z === n ? -1 : i);
      }
    }
  }
  const frame = { solid, water, wave, field, vertex, sx, slab };
  drawFront(s, frame, Math.abs(view.normal[0]) < 0.1);
  return frame;
}

function differs(layer, i, step, grid) {
  const a = layer.index;
  if (a[i] < 0) return false;
  return grid
    ? a[i] !== a[i - step] || a[i] !== a[i - step * layer.width]
    : a[i - step] < 0 ||
        a[i + step] < 0 ||
        a[i - step * layer.width] < 0 ||
        a[i + step * layer.width] < 0;
}

function materialImage(c, view, s, v, layers, scale) {
  const { solid, water, wave, field } = layers;
  const { width, height } = solid;
  const pixels = c.createImageData(width, height);
  const raw = pixels.data,
    picks = field ? field.index : new Int32Array(width * height).fill(-1);
  const edge = Math.max(1, Math.round(scale * 0.85));
  const swatches = field
    ? Uint16Array.from(s.values, (x) => (Number.isFinite(x) ? 4 * s.palette.map(x) : 0))
    : null;
  const glow = new Path2D();
  for (let i = 0; i < picks.length; i++) {
    const object = solid.index[i] >= 0;
    const wet = water.depth[i] > solid.depth[i];
    const lit = wave.depth[i] > solid.depth[i];
    let r = 0,
      g = 0,
      b = 0,
      alpha = 0;
    if (field) {
      const id = field.index[i];
      if (id < 0) continue;
      const j = swatches[id],
        { lut } = s.palette;
      const rim = differs(field, i, edge, false);
      const grid = v.mesh && differs(field, i, 1, true);
      const outline =
        differs(solid, i, edge, false) ||
        differs(wave, i, edge, false) ||
        differs(water, i, edge, false);
      const tint = (grid ? -35 : 0) + (outline || rim ? 58 : 0);
      r = lut[j] + tint;
      g = lut[j + 1] + tint;
      b = lut[j + 2] + tint;
      alpha = 1;
    } else {
      if (object) {
        const light = solid.shade[i],
          rim = differs(solid, i, edge, false);
        r = 151 + 109 * light;
        g = 110 + 156 * light;
        b = 93 + 153 * light;
        if (rim) {
          r = 255;
          g = 233;
          b = 193;
        }
        if (v.mesh && differs(solid, i, 1, true)) {
          r *= 0.57;
          g *= 0.57;
          b *= 0.57;
        }
        alpha = 1;
        picks[i] = solid.index[i];
      }
      if (wet) {
        const y =
          0.5 +
          (water.depth[i] * view.q - (Math.floor(i / width) - height / 2) * view.p) / view.scale;
        const free = water.shade[i] > 1,
          light = water.shade[i] % 1;
        const transition =
          free &&
          (water.shade[i - edge] < 1 ||
            water.shade[i + edge] < 1 ||
            water.shade[i - edge * width] < 1 ||
            water.shade[i + edge * width] < 1);
        const edgeOn = transition || differs(water, i, edge, false);
        const gloss = free ? 1.05 * light ** 5 : 0.05 * light;
        const t = edgeOn ? 0.95 : object ? 0.3 : 1;
        const curve = clamp(y * 1.3, 0, 1);
        r = lerp(r, edgeOn ? 102 : 2 + 9 * curve + gloss * 92, t);
        g = lerp(g, edgeOn ? 251 : 45 + 114 * curve + gloss * 90, t);
        b = lerp(b, edgeOn ? 255 : 94 + 86 * curve + gloss * 48, t);
        if (v.mesh && differs(water, i, 1, true)) {
          r += 17;
          g += 28;
          b += 28;
        }
        if (!object) {
          alpha = edgeOn ? 0.95 : free ? 0.87 : 0.75;
          picks[i] = water.index[i];
        }
      }
      if (lit) {
        const rim = differs(wave, i, edge, false);
        const weight = wet && water.depth[i] > wave.depth[i] ? 0.4 : 1;
        const fraction = alpha ? (rim ? 1 : 0.53) * weight : 1;
        r = lerp(r, 255, fraction);
        g = lerp(g, rim ? 213 : 112, fraction);
        b = lerp(b, rim ? 117 : 32, fraction);
        if (v.mesh && differs(wave, i, 1, true)) {
          g += 50;
          b += 55;
        }
        alpha = Math.max(alpha, (rim ? 1 : 0.67) * weight);
        if (weight === 1) {
          picks[i] = wave.index[i];
          if (rim) glow.rect(i % width, Math.floor(i / width), 1, 1);
        }
      }
    }
    if (alpha) {
      raw[4 * i] = r;
      raw[4 * i + 1] = g;
      raw[4 * i + 2] = b;
      raw[4 * i + 3] = alpha * 255;
    }
  }
  c.putImageData(pixels, 0, 0);
  if (!field) {
    c.save();
    c.fillStyle = '#ffe49f';
    c.shadowColor = '#ff7900';
    c.shadowBlur = 6 * scale;
    c.fill(glow);
    c.restore();
  }
  return picks;
}

// Sample a single phase. Near a material interface renormalize the
// trilinear weights within this phase and end the curve at the interface.
function velocity(s, x, y, z, phase) {
  const { n, ux, uy, uz, material } = s;
  const nx = n * 2;
  if (x < 0 || x >= nx || y < 0 || y >= n || z < 0 || z >= n) return null;
  const id = Math.floor(x) + nx * (Math.floor(y) + n * Math.floor(z));
  if (material[id] !== phase) return null;
  const l = Math.floor(x - 0.5),
    m = Math.floor(y - 0.5),
    r = Math.floor(z - 0.5);
  const u = x - 0.5 - l,
    v = y - 0.5 - m,
    w = z - 0.5 - r;
  let a = 0,
    b = 0,
    c = 0,
    sum = 0;
  for (let dz = 0; dz < 2; dz++)
    for (let dy = 0; dy < 2; dy++)
      for (let dx = 0; dx < 2; dx++) {
        const i = l + dx,
          j = m + dy,
          k = r + dz;
        if (i < 0 || i >= nx || j < 0 || j >= n || k < 0 || k >= n) continue;
        const cell = i + nx * (j + n * k);
        if (material[cell] !== phase) continue;
        const f = (dx ? u : 1 - u) * (dy ? v : 1 - v) * (dz ? w : 1 - w);
        a += f * ux[cell];
        b += f * uy[cell];
        c += f * uz[cell];
        sum += f;
      }
  const length = Math.hypot(a, b, c);
  if (!(length > 0)) return null;
  return [a / length, b / length, c / length, length / sum, id];
}

function projectSample(layers, x, y, z) {
  const { sx, slab, vertex } = layers;
  const j = Math.floor(x) + sx * Math.floor(y) + slab * Math.floor(z);
  const u = x % 1,
    v = y % 1,
    w = z % 1;
  const p = [];
  for (let axis = 0; axis < 3; axis++) {
    const a = (d) => lerp(vertex[j + d][axis], vertex[j + d + 1][axis], u);
    p.push(lerp(lerp(a(0), a(sx), v), lerp(a(slab), a(slab + sx), v), w));
  }
  return p;
}

function drawLines(c, s, layers, scale, picks) {
  const { n, material, ux, uy, uz } = s;
  const { solid, field } = layers;
  const { width, height } = solid;
  let peak = 0,
    strongest = -1;
  for (let j = 0; j < ux.length; j++) {
    if (material[j] === 3) continue;
    const speed = Math.hypot(ux[j], uy[j], uz[j]);
    if (speed > peak) {
      peak = speed;
      strongest = j;
    }
  }
  if (strongest < 0) return;
  const pitch = scale * 11,
    cols = Math.ceil(width / pitch);
  const occupied = new Uint8Array(cols * Math.ceil(height / pitch));
  const bucket = (x, y) => Math.floor(x / pitch) + cols * Math.floor(y / pitch);
  function trace(x, y, z, phase, sign) {
    const path = [];
    const step = sign * Math.min(0.22, n / 64);
    const x0 = x,
      y0 = y,
      z0 = z;
    for (let k = 0; k < 114; k++) {
      const u = velocity(s, x, y, z, phase);
      if (!u || u[3] < peak * 0.0001) break;
      const [a, b, d] = projectSample(layers, x, y, z);
      const j = Math.floor(a) + width * Math.floor(b);
      if (a < 0 || a >= width || b < 0 || b >= height || solid.depth[j] > d) break;
      const cell = bucket(a, b);
      if (occupied[cell]) break;
      path.push({ a, b, id: u[4], cell });
      if (k > 10 && Math.hypot(x - x0, y - y0, z - z0) < Math.abs(step)) {
        return { path, closed: true };
      }
      const v = velocity(
        s,
        x + (u[0] * step) / 2,
        y + (u[1] * step) / 2,
        z + (u[2] * step) / 2,
        phase,
      );
      if (!v) break;
      x += step * v[0];
      y += step * v[1];
      z += step * v[2];
    }
    return { path, closed: false };
  }

  // Retain a sampled cell at each rendered point along an overview streamline.
  function probeLine(a, b) {
    const m = Math.ceil(Math.hypot(a.a - b.a, a.b - b.b)) || 1;
    for (let j = 0; j <= m; j++) {
      const t = j / m,
        x = Math.round(lerp(a.a, b.a, t)),
        y = Math.round(lerp(a.b, b.b, t));
      const id = t < 0.5 ? a.id : b.id;
      for (let r = Math.max(0, y - 1); r <= Math.min(height - 1, y); r++)
        for (let q = Math.max(0, x - 1); q <= Math.min(width - 1, x); q++)
          picks[r * width + q] = id;
    }
  }

  function seed(x, y, z) {
    const phase = material[Math.floor(x) + 2 * n * (Math.floor(y) + n * Math.floor(z))];
    if (phase === 3) return;
    const { path, closed } = trace(x, y, z, phase, 1);
    if (!closed) {
      const prior = trace(x, y, z, phase, -1).path;
      prior.shift();
      path.unshift(...prior.reverse());
    }
    if (path.length < 5) return;
    let length = 0,
      span = 0;
    for (let i = 1; i < path.length; i++) {
      const a = path[i],
        b = path[i - 1];
      length += Math.hypot(a.a - b.a, a.b - b.b);
      a.s = length;
      span = Math.max(span, Math.hypot(a.a - path[0].a, a.b - path[0].b));
    }
    // Do not mark a nearly end-on streamline with a full-size arrow.
    if (length < 31 * scale || span < 12 * scale) return;
    const mark = path.findIndex((p) => p.s >= 0.59 * length);
    const start = path[0],
      tip = path[mark],
      join = path[mark - 1],
      end = path.at(-1);
    const color = phase === 1 ? '#d0f7ff' : '#6bffec';
    c.globalAlpha = field ? 0.44 : phase === 1 ? 0.96 : 0.74;
    c.beginPath();
    let prior = start;
    for (const p of path) {
      occupied[p.cell] = 1;
      c.lineTo(p.a, p.b);
      if (!field) probeLine(prior, p);
      prior = p;
    }
    c.strokeStyle = '#0a24395a';
    c.lineWidth = scale * 2.1;
    c.stroke();
    c.strokeStyle = color + 'c0';
    if (Math.hypot(end.a - start.a, end.b - start.b) > 0.2 * length) {
      const gradient = c.createLinearGradient(start.a, start.b, end.a, end.b);
      gradient.addColorStop(0, color + '57');
      gradient.addColorStop(0.57, color + 'ff');
      gradient.addColorStop(1, color + '3c');
      c.strokeStyle = gradient;
    }
    c.fillStyle = color;
    c.lineWidth = scale * 1.25;
    c.stroke();
    const angle = Math.atan2(tip.b - join.b, tip.a - join.a);
    const u = Math.cos(angle) * scale,
      v = Math.sin(angle) * scale;
    c.beginPath();
    c.moveTo(tip.a + 4 * u, tip.b + 4 * v);
    c.lineTo(tip.a - 3 * u - 2 * v, tip.b - 3 * v + 2 * u);
    c.lineTo(tip.a - 3 * u + 2 * v, tip.b - 3 * v - 2 * u);
    c.fill();
  }
  c.save();
  seed(
    (strongest % (2 * n)) + 0.5,
    (Math.floor(strongest / (2 * n)) % n) + 0.5,
    Math.floor(strongest / (2 * n * n)) + 0.5,
  );
  for (const z of [0.52, 0.28, 0.76])
    for (let i = 0; i < 8; i++)
      for (let j = 0; j < 6; j++) seed((n * (i + 0.5)) / 4, (n * (j + 0.5)) / 6, n * z);
  c.restore();
}

function cage(c, view, scale, foreground) {
  const extents = [2, 1, 1];
  const point = (v) => view.point(...v);
  c.save();
  c.lineWidth = scale * 0.9;
  c.lineJoin = 'round';
  c.beginPath();
  for (let i = 0; i < 3; i++) {
    const j = (i + 1) % 3,
      k = (i + 2) % 3;
    for (let l = 0; l < 4; l++) {
      const pos = [0, 0, 0];
      pos[j] = l & 1 ? extents[j] : 0;
      pos[k] = l & 2 ? extents[k] : 0;
      const near = view.normal[j] >= 0 === !!pos[j] && view.normal[k] >= 0 === !!pos[k];
      if (near !== foreground) continue;
      const a = point(pos);
      pos[i] = extents[i];
      const b = point(pos);
      c.moveTo(a[0], a[1]);
      c.lineTo(b[0], b[1]);
    }
  }
  c.strokeStyle = foreground ? '#d9fafb8c' : '#a3dbed70';
  c.stroke();
  if (!foreground) {
    c.strokeStyle = '#83b3be42';
    c.lineWidth = scale * 0.65;
    c.beginPath();
    for (let j = 1; j < 16; j++) {
      const a = view.point(j / 8, 0, 0),
        b = view.point(j / 8, 0, 1);
      c.moveTo(a[0], a[1]);
      c.lineTo(b[0], b[1]);
      if (j >= 8) continue;
      const d = view.point(0, 0, j / 8),
        e = view.point(2, 0, j / 8);
      c.moveTo(d[0], d[1]);
      c.lineTo(e[0], e[1]);
    }
    c.stroke();
  }
  c.restore();
}

// Cancel the internal edges of the front-facing reference polygons.
function reference(c, s, view, scale) {
  const { n, material } = s;
  const edges = new Map(),
    size = [2 * n, n, n],
    stride = [1, 2 * n, 2 * n * n];
  const id = (p) => p[0] + (2 * n + 1) * (p[1] + (n + 1) * p[2]);
  function edge(a, b) {
    const x = id(a),
      y = id(b);
    const key = Math.min(x, y) * 65536 + Math.max(x, y);
    if (!edges.delete(key)) edges.set(key, [a, b]);
  }
  for (let i = 0; i < material.length; i++) {
    if (material[i] !== 3) continue;
    const at = [i % (2 * n), Math.floor(i / (2 * n)) % n, Math.floor(i / (2 * n * n))];
    for (let axis = 0; axis < 3; axis++) {
      const dir = Math.sign(view.normal[axis]),
        head = at[axis] + dir;
      if (!dir || (head >= 0 && head < size[axis] && material[i + stride[axis] * dir] === 3))
        continue;
      const a = at.slice();
      if (dir > 0) a[axis]++;
      const b = a.slice(),
        d = a.slice();
      b[(axis + 1) % 3]++;
      d[(axis + 2) % 3]++;
      const e = d.slice();
      e[(axis + 1) % 3]++;
      edge(a, b);
      edge(b, e);
      edge(e, d);
      edge(d, a);
    }
  }
  c.save();
  c.beginPath();
  for (const [x, y] of edges.values()) {
    const a = view.point(...x.map((t) => t / n)),
      b = view.point(...y.map((t) => t / n));
    c.moveTo(a[0], a[1]);
    c.lineTo(b[0], b[1]);
  }
  c.lineWidth = scale * 1.2;
  c.strokeStyle = '#071c26a0';
  c.setLineDash([scale * 3, scale * 3]);
  c.stroke();
  c.restore();
}

function axes(c, view, w, h) {
  const size = Math.min(w, h) * 0.065;
  const x = size + 20,
    y = h - x,
    origin = view.point(1, 0.5, 0.5);
  c.font = '11px "SF Mono", Menlo, monospace';
  c.textAlign = 'center';
  c.textBaseline = 'middle';
  const tags = [];
  for (let i = 0; i < 3; i++) {
    const p = [1, 0.5, 0.5];
    p[i] += size / view.scale;
    const t = view.point(...p);
    const u = t[0] - origin[0],
      v = t[1] - origin[1];
    const length = Math.hypot(u, v);
    if (length < 0.16 * size) continue;
    c.lineWidth = 1.3;
    c.strokeStyle = c.fillStyle = ['#ffa77e', '#86f6d2', '#93c9ff'][i];
    c.beginPath();
    c.moveTo(x, y);
    c.lineTo(x + u, y + v);
    c.stroke();
    let tx = x + (1 + 9 / length) * u,
      ty = y + (1 + 9 / length) * v;
    for (const [a, b] of tags) {
      if (Math.hypot(tx - a, ty - b) >= 12) continue;
      const dir = (tx - a) * v > (ty - b) * u ? 1 : -1;
      tx += (dir * 12 * v) / length;
      ty -= (dir * 12 * u) / length;
    }
    tags.push([tx, ty]);
    c.lineWidth = 2.5;
    c.strokeStyle = '#0c2030ce';
    c.strokeText('xyz'[i], tx, ty);
    c.fillText('xyz'[i], tx, ty);
  }
}

// Mark observations only on the separate material-coordinate arrival view.
function drawSite(c, view, s, v, w, h) {
  const { gas, water } = v.site;
  const n = s.n;
  const vertex = (x, y, z) => {
    const j = x + (2 * n + 1) * (y + (n + 1) * z);
    return view.point(
      x / n + v.amplify * s.dx[j],
      y / n + v.amplify * s.dy[j],
      z / n + v.amplify * s.dz[j],
    );
  };
  function tag(points, dx, dy, name, color) {
    const x = points.reduce((a, p) => a + p[0], 0) / points.length;
    const y = points.reduce((a, p) => a + p[1], 0) / points.length;
    if (!(x >= 0 && x < w && y >= 0 && y < h)) return;
    const small = w < 450;
    const label = small ? name[0] : name;
    const length = small ? 26 : 18 + c.measureText(label).width;
    const xx = clamp(x + dx * Math.min(0.2 * w, 120), length / 2 + 3, w - length / 2 - 3);
    const yy = clamp(y + dy * Math.min(0.23 * h, 94), 15, h - 15);
    c.lineWidth = 1.3;
    c.strokeStyle = color;
    c.beginPath();
    c.moveTo(x, y);
    c.lineTo(xx, yy);
    c.stroke();
    c.beginPath();
    c.arc(x, y, 4, 0, Math.PI * 2);
    c.fillStyle = color;
    c.fill();
    c.beginPath();
    c.roundRect(xx - length / 2, yy - 11, length, 22, 6);
    c.fillStyle = 'rgba(8,34,48,.96)';
    c.fill();
    c.stroke();
    c.fillStyle = color;
    c.fillText(label, xx, yy + 0.5);
  }
  c.save();
  c.lineJoin = 'round';
  c.font = 'bold 12px -apple-system, sans-serif';
  c.textBaseline = 'middle';
  c.textAlign = 'center';
  const [x, y, z] = gas;
  const [X, Y, Z] = water;
  tag(
    [vertex(x, y, z), vertex(x, y + 1, z), vertex(x, y, z + 1), vertex(x, y + 1, z + 1)],
    -1,
    -0.7,
    'A  気固面',
    '#ffcc92',
  );
  tag(
    [
      vertex(X, Y + 1, Z),
      vertex(X + 1, Y + 1, Z),
      vertex(X, Y + 1, Z + 1),
      vertex(X + 1, Y + 1, Z + 1),
    ],
    0.68,
    1,
    'B  水面',
    '#8de6ff',
  );
  tag([vertex(x + 1, y + 1, z), vertex(x + 1, y + 1, z + 1)], 1, -1, 'C  気体渦度', '#8cf8da');
  const rotation = v.site.rotation;
  if (rotation)
    tag(
      [vertex(...rotation.vertex)],
      -0.92,
      -1,
      rotation.confirmed ? 'D  旋回' : 'D  判定点',
      '#e3c7ff',
    );
  c.restore();
}

export function drawCoupled({ c, w, h }, s, v) {
  if (!(w > 0 && h > 0)) return null;
  // Bound work at large zoom levels without changing the camera on playback.
  const scale = Math.min(2, Math.sqrt(1100000 / (w * h)));
  const width = Math.ceil(w * scale),
    height = Math.ceil(h * scale);
  const surface = document.createElement('canvas');
  surface.width = width;
  surface.height = height;
  const paint = surface.getContext('2d');
  const view = camera(width, height, v);
  const layers = mesh(s, v, view, width, height);
  const picks = materialImage(paint, view, s, v, layers, scale);
  if (v.lines) drawLines(paint, s, layers, scale, picks);
  if (v.mesh && !layers.field && (v.amplify ?? 1) > 0) reference(paint, s, view, scale);
  cage(paint, view, scale, true);
  c.save();
  const screen = camera(w, h, v);
  cage(c, screen, 1, false);
  c.drawImage(surface, 0, 0, w, h);
  surface.width = surface.height = 1;
  axes(c, screen, w, h);
  if (s.field === 'overview' && v.site && s.time === v.site.time) {
    drawSite(c, screen, s, v, w, h);
  }
  c.restore();

  const n = s.n;
  return (x, y) => {
    if (!(x >= 0 && x < w && y >= 0 && y < h)) return null;
    const j = Math.floor((x * width) / w) + width * Math.floor((y * height) / h);
    const i = picks[j];
    if (i < 0) return null;
    const loc = [i % (2 * n), Math.floor(i / (2 * n)) % n, Math.floor(i / (2 * n * n))];
    const coords = loc.map((u, k) => 'xyz'[k] + ' ' + fmt((u + 0.5) / n, 4)).join('   ');
    const value = s.field === 'overview' ? Math.hypot(s.ux[i], s.uy[i], s.uz[i]) : s.values[i];
    return {
      position: labels[s.material[i]] + '   セル ' + loc.join(' · ') + '\n参照   ' + coords,
      value,
    };
  };
}
