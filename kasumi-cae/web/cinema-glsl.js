import { field } from './shaders.js';

// GLSL of the lit pictures. Shapes, colours of values and motion come from
// the solution only. Light, shadow, reflection and refraction are added here.
// Every shader works in linear light and leaves values above 1 to `finish`.
const screen = `out vec2 uv;
void main() { uv = vec2((gl_VertexID << 1) & 2, gl_VertexID & 2); gl_Position = vec4(uv * 2. - 1., 0., 1.); }`;

// The room: a dark studio with one large soft lamp and two narrow ones. The
// lamps stand beyond the subject as seen from the camera, so that surfaces
// show their shape from every side. The key light keeps its place.
const room = `
const float PI = 3.14159265;
uniform vec2 aim;        // horizontal direction from the camera to the subject
uniform vec3 key, lamp;  // direction to the key light and its colour
vec3 lamps(vec3 d) {
  float a = dot(d.xz, aim), b = dot(d.xz, vec2(-aim.y, aim.x)), up = max(d.y, .02);
  vec3 c = mix(vec3(.034, .043, .056), vec3(.010, .012, .017), smoothstep(-.05, .65, d.y));
  vec2 q = vec2(b, a) / up;
  float soft = smoothstep(2.7, 1.3, q.y) * smoothstep(.1, .8, q.y) * smoothstep(2.1, 1.2, abs(q.x));
  float side = smoothstep(.10, .02, abs(b * .94 - .82 + .1 * a)) * smoothstep(.02, .12, d.y) * smoothstep(.8, .5, d.y);
  float rim = smoothstep(.10, .02, abs(b * .94 + .84 - .1 * a)) * smoothstep(.02, .12, d.y) * smoothstep(.8, .5, d.y);
  float low = smoothstep(.02, .16, d.y) * smoothstep(.62, .2, d.y) * smoothstep(.1, .9, a);
  return c + vec3(.62, .78, .92) * low * .34 + vec3(1., .985, .955) * soft * 4.4 + vec3(.62, .82, 1.) * side * 2.4 + vec3(1., .86, .72) * rim * 1.3;
}
vec3 wall(vec3 d) { return mix(vec3(.0125, .0135, .0165), vec3(.0030, .0032, .0038), smoothstep(-.12, .45, d.y)); }
vec3 decode(vec3 c) { return mix(c / 12.92, pow((c + .055) / 1.055, vec3(2.4)), step(.04045, c)); }
float schlick(float c, float f) { return f + (1. - f) * pow(clamp(1. - c, 0., 1.), 5.); }
float bits(uvec2 v) { v = v * 1664525u + 1013904223u; v.x += v.y * 1664525u; v.y += v.x * 1664525u; v ^= v >> 16u; v.x += v.y * 1664525u; return float((v.x ^ (v.x >> 16u)) >> 8u) / 16777216.; }
`;

// One stored time of the water: red holds the liquid fraction of the cell and
// green the part that no drawn surface can show, thin spray in the air and
// small bubbles in the water. One more cell lies behind the floor and behind
// each wall. It counts as full where the cell in front of it is wet, so a
// film thinner than one cell keeps its true thickness on floor and walls.
export const ripen = [
  screen,
  `uniform sampler3D raw; uniform int layer; out vec4 color;
float behind(float a) { return max(a, .98 * smoothstep(.01, .1, a)); }
void main() {
  if (layer < 1) { color = vec4(.98, 0, 0, 0); return; }
  ivec3 n = textureSize(raw, 0), i = ivec3(gl_FragCoord.x - 1., layer - 1, gl_FragCoord.y - 1.), c = clamp(i, ivec3(0), n - 1);
  float a = texelFetch(raw, c, 0).r, most = 0., least = 1.;
  if (c != i) { color = vec4(behind(a), 0, 0, 0); return; }
  for (int k = 0; k < 8; k++) {
    ivec3 e = i + ivec3(k & 1, (k >> 1) & 1, k >> 2);
    float m = texture(raw, vec3(e) / vec3(n)).r;
    if (e.y == 0) m = .5 * (m + .98);
    if (e.x == 0 || e.x == n.x || e.z == 0 || e.z == n.z) m = .5 * (m + behind(m));
    most = max(most, m); least = min(least, m);
  }
  float white = a * (1. - smoothstep(.22, .42, most)) + max(1. - a - .06, 0.) * smoothstep(.55, .75, least);
  color = vec4(a, white, 0, 0);
}`,
];

// The water at the shown time. Both neighbours in time are carried along the
// computed velocity to this instant and smoothed by a cubic spline.
export const sea = [
  screen,
  `uniform sampler3D before, after, driftA, driftB; uniform vec3 size, reach; uniform float blend, cell; uniform vec2 speed; uniform int layer, count;
in vec2 uv; out vec4 color;
vec3 place(vec3 p) { return (p.xzy + cell) / (size.xzy + cell * vec3(2, 2, 1)); }
float spline(sampler3D s, vec3 at) {
  vec3 n = vec3(textureSize(s, 0)), q = at * n - .5, b = floor(q), f = q - b, g = 1. - f;
  vec3 w1 = 2. / 3. - .5 * f * f * (2. - f), w2 = 2. / 3. - .5 * g * g * (2. - g);
  vec3 a = g * g * g / 6. + w1, c = f * f * f / 6. + w2;
  vec3 l = (b - .5 + w1 / a) / n, h = (b + 1.5 + f * f * f / 6. / c) / n;
  vec4 lo = vec4(texture(s, l).r, texture(s, vec3(h.x, l.yz)).r, texture(s, vec3(l.x, h.y, l.z)).r, texture(s, vec3(h.xy, l.z)).r);
  vec4 hi = vec4(texture(s, vec3(l.xy, h.z)).r, texture(s, vec3(h.x, l.y, h.z)).r, texture(s, vec3(l.x, h.yz)).r, texture(s, h).r);
  vec4 m = lo * a.z + hi * c.z;
  return dot(m, vec4(a.x * a.y, c.x * a.y, a.x * c.y, c.x * c.y));
}
void main() {
  vec3 p = (vec3(uv, (float(layer) + .5) / float(count)) * (size.xzy + cell * vec3(2, 2, 1)) - cell).xzy;
  vec3 q = clamp(p, vec3(0), size), at = q / size;
  vec3 u = mix(texture(driftA, at).xyz * speed.x, texture(driftB, at).xyz * speed.y, blend);
  if (p.y < cell) u.y *= max(p.y, 0.) / cell;
  // Nothing comes in through the walls, and what lies behind them stays.
  vec3 a = clamp(q - u * reach.x, vec3(0), size) + p - q, b = clamp(q + u * reach.y, vec3(0), size) + p - q;
  a = place(a); b = place(b);
  color = vec4(mix(spline(before, a), spline(after, b), blend), mix(texture(before, a).g, texture(after, b).g, blend), 0, 0);
}`,
];

const water = `
uniform sampler3D sea;
uniform vec3 size, absorb; uniform float edge, top;
uniform vec3 place[8], pole[8]; uniform vec2 radii; uniform int count;
vec3 cellOf() { return ((size.xzy + edge * vec3(2, 2, 1)) / vec3(textureSize(sea, 0))).xzy; }
vec3 inSea(vec3 p) { return (p.xzy + edge) / (size.xzy + edge * vec3(2, 2, 1)); }
vec2 look(vec3 p) { return textureLod(sea, inSea(p), 0.).rg; }
float wet(vec3 p) { return textureLod(sea, inSea(p), 0.).r; }
vec3 outward(vec3 p) {
  vec3 e = cellOf() * 1.35;
  vec3 g = vec3(wet(p + vec3(e.x, 0, 0)) - wet(p - vec3(e.x, 0, 0)), wet(p + vec3(0, e.y, 0)) - wet(p - vec3(0, e.y, 0)),
    wet(p + vec3(0, 0, e.z)) - wet(p - vec3(0, 0, e.z))) / e;
  return dot(g, g) > 0. ? -normalize(g) : vec3(0, 1, 0);
}
bool ellipsoid(vec3 o, vec3 d, int i, inout float t, out vec3 n) {
  vec3 z = pole[i], c = o - place[i];
  float dz = dot(d, z), cz = dot(c, z);
  vec3 dp = (d - z * dz) / radii.x, cp = (c - z * cz) / radii.x;
  dz /= radii.y; cz /= radii.y;
  float A = dot(dp, dp) + dz * dz, B = dot(dp, cp) + dz * cz, C = dot(cp, cp) + cz * cz - 1., D = B * B - A * C;
  if (D < 0.) return false;
  float s = (-B - sqrt(D)) / A;
  if (s <= 1e-5 * size.x || s >= t) return false;
  t = s;
  vec3 h = c + d * s; float hz = dot(h, z);
  n = normalize((h - z * hz) / (radii.x * radii.x) + z * hz / (radii.y * radii.y));
  return true;
}
int floats(vec3 o, vec3 d, inout float t, out vec3 n) {
  int found = -1; vec3 m;
  for (int i = 0; i < count; i++) if (ellipsoid(o, d, i, t, m)) { found = i; n = m; }
  return found;
}
// Where the ray next crosses the surface, at most \`end\` away. Blocks that
// are all dry or all wet are crossed in long steps.
float crossing(vec3 o, vec3 d, float end, bool inside, int steps) {
  vec3 e = cellOf(); float s = min(e.x, e.y), t = 0., last = 0.;
  for (int k = 0; k < steps; k++) {
    vec3 at = inSea(o + d * t);
    if ((textureLod(sea, at, 0.).r > .5) != inside) {
      float lo = last, hi = t;
      for (int j = 0; j < 7; j++) { float m = .5 * (lo + hi); if ((wet(o + d * m) > .5) == inside) lo = m; else hi = m; }
      return hi;
    }
    if (t >= end) break;
    last = t;
    float m = textureLod(sea, at, 3.).r;
    t = min(end, t + ((inside ? m > .9992 : m < 1e-5) ? 4. * s : 1.1 * s));
  }
  return -1.;
}
`;

// Light that reaches the floor of the tank. Each texel follows one ray of the
// key light: down to the water, bent at its surface, on to the floor.
export const beams = [
  screen,
  water +
    `uniform vec3 key; uniform vec3 bend; in vec2 uv;
layout(location = 0) out vec4 red; layout(location = 1) out vec4 green; layout(location = 2) out vec4 blue;
void main() {
  vec2 q = uv * 1.04 - .02;
  vec3 foot = vec3(q.x * size.x, 0, q.y * size.z), d = -key;
  float rise = top / key.y;
  vec3 o = foot + key * rise;
  float t = rise, s; vec3 n;
  bool blocked = floats(o, d, t, n) >= 0;
  vec4 out3[3];
  for (int c = 0; c < 3; c++) out3[c] = vec4(q, blocked ? 0. : 1., 0.);
  if (!blocked) {
    // Leave out the part of the ray that runs outside of the glass.
    vec3 a = (vec3(0) - o) / d, b = (size - o) / d;
    float into = max(max(min(a.x, b.x), min(a.z, b.z)), 0.);
    vec3 from = o + d * into;
    bool under = wet(from) > .5;
    s = under ? 0. : crossing(from, d, rise - into, false, 200);
    if (s >= 0. && into < rise) {
      vec3 p = from + d * s;
      n = under && into > 0. ? (abs(p.x) < 1e-3 * size.x ? vec3(-1, 0, 0) : p.x > size.x * .999 ? vec3(1, 0, 0) : p.z < 1e-3 * size.z ? vec3(0, 0, -1) : vec3(0, 0, 1)) : outward(p);
      if (dot(n, key) < .02) n = normalize(n + key * (.02 - dot(n, key)));
      float cosine = dot(n, key), through = 1. - (.02 + .98 * pow(1. - cosine, 5.));
      for (int c = 0; c < 3; c++) {
        vec3 r = refract(d, n, 1. / bend[c]);
        if (r.y > -.02) { out3[c].z = 0.; continue; }
        float way = p.y / -r.y;
        vec3 land = p + r * way;
        vec3 m; float stop = way;
        out3[c] = vec4(land.xz / size.xz, through * exp(-absorb[c] * way), 0.);
        if (floats(p, r, stop, m) >= 0) out3[c].z = 0.;
      }
    }
  }
  red = out3[0]; green = out3[1]; blue = out3[2];
}`,
];
export const pool = [
  `uniform sampler2D beams; uniform int side; out vec2 from; out float power;
void main() {
  int cell = gl_VertexID / 6, k = gl_VertexID % 6;
  ivec2 i = ivec2(cell % (side - 1), cell / (side - 1)) + ivec2(k == 1 || k == 2 || k == 4, k == 2 || k == 4 || k == 5);
  vec4 b = texelFetch(beams, i, 0);
  from = (vec2(i) + .5) / float(side) * 1.04 - .02; power = b.z;
  gl_Position = vec4(b.xy * 2. - 1., 0., 1.);
}`,
  `uniform float texels; in vec2 from; in float power; out vec4 color;
void main() {
  vec2 a = dFdx(from), b = dFdy(from);
  color = vec4(min(abs(a.x * b.y - a.y * b.x) * texels * texels, 24.) * power);
}`,
];

// One ray per pixel through room, glass, water, floats and floor. The ray
// follows the brighter branch at each surface; the first reflection on the
// water is followed as well.
export const tank = [
  screen,
  room +
    water +
    `uniform sampler2D pool; uniform vec3 eye, right, over, dye; uniform mat4 back; uniform vec2 shift, lens; uniform float focus, base, tiles, paint;
uniform sampler2D lut; uniform sampler3D driftA, driftB; uniform vec2 speed, range; uniform float blend;
in vec2 uv; out vec4 color;
const float IOR = 1.333;
vec3 through(vec3 p, vec3 d) {
  // Share of the key light that arrives after the water on its way.
  vec3 a = (vec3(0) - p) / d, b = (vec3(size.x, top, size.z) - p) / d, mn = min(a, b), mx = max(a, b);
  float s = max(max(mn.x, mn.y), max(mn.z, 0.)), e = min(mx.x, min(mx.y, mx.z)), sum = 0.;
  if (e <= s) return vec3(1);
  float dt = (e - s) / 12.;
  for (int k = 0; k < 12; k++) sum += smoothstep(.4, .6, wet(p + d * (s + dt * (float(k) + .5))));
  float t = e; vec3 n;
  float solid = floats(p, d, t, n) >= 0 ? .15 : 1.;
  return exp(-absorb * sum * dt * 1.4) * solid * (sum > .5 ? .86 : 1.);
}
vec3 buoy(vec3 p, vec3 n, vec3 d, int i) {
  vec3 tone = abs(dot(n, pole[i])) < .22 ? vec3(.86, .85, .82) : vec3(.86, .20, .05);
  vec3 r = reflect(d, n);
  return tone * (lamp * max(dot(n, key), 0.) * through(p + n * .02 * radii.x, key) + vec3(.20, .23, .27) * (.62 + .38 * n.y)) + lamps(r) * schlick(-dot(n, d), .04) * .8;
}
vec3 bed(vec3 p) {
  vec2 q = p.xz / size.xz * tiles, w = max(fwidth(q), vec2(1e-4));
  vec2 l = abs(fract(q - .5) - .5) / w, five = abs(fract(q / 5. - .5) - .5) / w * 5.;
  float fade = 1. - smoothstep(.12, .45, max(w.x, w.y));
  float line = (1. - smoothstep(.3, 1.2, min(l.x, l.y))) * .16 * fade + (1. - smoothstep(.4, 1.3, min(five.x, five.y))) * .2;
  vec3 tone = vec3(.120, .143, .162) + vec3(.11, .125, .135) * line;
  float deep = 0.;
  for (int k = 0; k < 6; k++) deep += smoothstep(.4, .6, wet(vec3(p.x, top * (float(k) + .5) / 6., p.z)));
  deep *= top / 6.;
  vec3 direct = textureLod(pool, p.xz / size.xz, 0.).rgb * lamp * key.y;
  return tone * (direct + vec3(.13, .16, .19) * exp(-absorb * deep * 1.25));
}
vec3 table(vec3 p, vec3 d) {
  vec2 q = (p.xz - .5 * size.xz) / size.x;
  float far = dot(q, q);
  vec3 lit = lamp * key.y * through(p + vec3(0, 1e-4 * size.x, 0), key) * exp(-far * 1.1);
  // Less of the room is seen beside the tank.
  vec2 gap = max(abs(q) - .5, 0.); float near = length(gap);
  return vec3(.030, .032, .036) * (lit + vec3(.10, .12, .15) * (1. - .55 * exp(-near * 9.)) * exp(-far * .5));
}
// Bright polished edges of the glass, thinner than one cell.
float bar(vec3 p, vec3 n, out vec3 tilt) {
  float w = .0045 * size.x; vec3 a = min(p, size - p), s = sign(p - .5 * size);
  tilt = n; float best = 1e9;
  if (n.x == 0. && a.x < best) { best = a.x; tilt = normalize(n + vec3(s.x, 0, 0) * (1. - a.x / w)); }
  if (n.y == 0. && size.y - p.y < best) { best = size.y - p.y; tilt = normalize(n + vec3(0, 1, 0) * (1. - best / w)); }
  if (n.z == 0. && a.z < best) { best = a.z; tilt = normalize(n + vec3(0, 0, s.z) * (1. - a.z / w)); }
  return best < w ? 1. - smoothstep(.75, 1., best / w) : 0.;
}
struct Ray { vec3 o, d, T; bool ready; };
vec3 follow(vec3 o, vec3 d, vec3 T, int turns, bool first, inout Ray side) {
  vec3 L = vec3(0), n;
  float tiny = 2e-4 * size.x, ground = -base;
  bool in3 = all(greaterThan(o, vec3(0))) && all(lessThan(o, size)), under = in3 && wet(o) > .5, seen = first;
  for (int turn = 0; turn < turns; turn++) {
    vec3 a = (vec3(0) - o) / d, b = (size - o) / d, mn = min(a, b), mx = max(a, b);
    if (!in3) {
      float s = max(mn.x, max(mn.y, mn.z)), e = min(mx.x, min(mx.y, mx.z)), g = d.y < 0. ? (ground - o.y) / d.y : 1e9;
      // The slab under the tank.
      vec3 sa = (vec3(-.012 * size.x, ground, -.012 * size.x) - o) / d, sb = (vec3(1.012 * size.x, 0, size.z + .012 * size.x) - o) / d, sn = min(sa, sb), sx = max(sa, sb);
      float ss = max(sn.x, max(sn.y, sn.z)), se = min(sx.x, min(sx.y, sx.z));
      if (e > s && s > tiny && s < g && s < (se > ss && ss > tiny ? ss : 1e9)) {
        n = mn.x == s ? vec3(-sign(d.x), 0, 0) : mn.y == s ? vec3(0, -sign(d.y), 0) : vec3(0, 0, -sign(d.z));
        vec3 p = o + d * s; vec3 tilt;
        float line = bar(p, n, tilt);
        if (n.y > 0.) {
          float rim = min(min(p.x, size.x - p.x), min(p.z, size.z - p.z)) / (.0045 * size.x);
          line = 1. - smoothstep(.8, 1., rim); tilt = n;
        }
        if (line > 0.) {
          vec3 r = reflect(d, dot(tilt, d) < 0. ? tilt : n);
          L += T * line * (lamps(r) * .24 + vec3(.03, .055, .055)); T *= mix(vec3(1), vec3(.5, .64, .62), line);
        }
        in3 = true; under = wet(p - n * tiny) > .5;
        float F = n.y > 0. && !under ? 0. : schlick(-dot(n, d), .04) * (n.y > 0. ? 1. : .8);
        L += T * F * min(lamps(reflect(d, n)), vec3(1.6)); T *= 1. - F;
        o = p - n * tiny;
        if (under) d = refract(d, n, 1. / IOR);
        continue;
      }
      if (se > ss && ss > tiny && ss < g) {
        vec3 p = o + d * ss;
        n = sn.x == ss ? vec3(-sign(d.x), 0, 0) : sn.y == ss ? vec3(0, -sign(d.y), 0) : vec3(0, 0, -sign(d.z));
        L += T * (vec3(.022, .024, .028) * (lamp * max(dot(n, key), 0.) + .3) + schlick(-dot(n, d), .04) * lamps(reflect(d, n)) * .35);
        return L;
      }
      if (g < 1e8) {
        vec3 p = o + d * g; vec2 q = (p.xz - .5 * size.xz) / size.x;
        float F = schlick(-d.y, .035) * .85, far = exp(-dot(q, q) * .16);
        L += T * mix(wall(d), table(p, d), far);
        T *= F * far; o = p + vec3(0, tiny, 0); d.y = -d.y;
        if (max(T.x, max(T.y, T.z)) < .004) return L;
        if (max(max(abs(q.x), abs(q.y)) , 0.) > 6.) return L;
        // The mirror image of the lamps on the table stays out of the picture.
        seen = true;
        continue;
      }
      return L + T * (seen ? wall(d) : lamps(d));
    }
    // Inside the tank.
    float end = min(mx.x, min(mx.y, mx.z)), stop = end;
    int body = floats(o, d, stop, n);
    float reach = stop;
    if (!under && o.y > top && d.y < 0.) {
      // Nothing is wet above the highest cell.
      float s = (top - o.y) / d.y;
      if (s > 0. && s < reach) { o += d * s; end -= s; stop -= s; reach -= s; }
    }
    if (!under && o.y >= top && d.y >= 0.) reach = 0.;
    float t = reach > 0. ? crossing(o, d, reach, under, 190) : -1.;
    float len = t >= 0. ? t : stop;
    // Water between here and there, with the light that shines through it.
    if (under) {
      vec3 bent = refract(-key, vec3(0, 1, 0), 1. / IOR), sum = vec3(0);
      float dt = len / 9.;
      for (int k = 0; k < 9; k++) {
        vec3 p = o + d * dt * (float(k) + .5), q = p + bent * (p.y / -bent.y);
        vec3 shaft = textureLod(pool, q.xz / size.xz, 1.5).rgb * exp(-absorb * (top - p.y) * .3);
        float milk = look(p).g;
        vec3 fall = exp(-absorb * dt * (float(k) + .5));
        sum += fall * dt * (dye * (shaft * lamp + vec3(.16, .18, .2)) + milk * 30. / size.x * (vec3(.42, .50, .55) + lamp * .22));
      }
      L += T * sum;
      T *= exp(-absorb * len);
    } else if (reach > 0.) {
      float dt = min(len, reach) / 14.;
      for (int k = 0; k < 14; k++) {
        vec3 p = o + d * dt * (float(k) + .5);
        float mist = look(p).g;
        if (mist < .03) continue;
        float cover = 1. - exp(-(mist - .03) * dt * 46. / size.x);
        L += T * cover * (vec3(.30, .33, .36) + lamp * .36 * through(p, key)); T *= 1. - cover;
      }
    }
    if (t < 0.) {
      vec3 p = o + d * stop;
      if (body >= 0) return L + T * buoy(p, n, d, body);
      if (p.y < tiny * 2. && d.y < 0.) return L + T * bed(p);
      // Out through the glass, or back from it if the angle is flat.
      n = mx.x == end || abs(p.x - .5 * size.x) > .5 * size.x - tiny ? vec3(sign(d.x), 0, 0) : abs(p.z - .5 * size.z) > .5 * size.z - tiny ? vec3(0, 0, sign(d.z)) : vec3(0, sign(d.y), 0);
      vec3 tilt; float line = n.y == 0. ? bar(p, n, tilt) : 0.;
      if (line > 0.) { L += T * line * (lamps(reflect(d, tilt)) * .12 + vec3(.022, .04, .04)); T *= mix(vec3(1), vec3(.55, .68, .66), line); }
      if (under) {
        vec3 r = refract(d, -n, IOR);
        if (dot(r, r) < .5) { d = reflect(d, -n); o = p - n * tiny; continue; }
        T *= 1. - schlick(dot(r, n), .04); d = r;
      } else if (n.y == 0.) { float F = schlick(dot(d, n), .04) * .8; L += T * F * lamps(reflect(d, n)) * .3; T *= 1. - F; }
      in3 = under = false; o = p + n * tiny; seen = true;
      continue;
    }
    vec3 p = o + d * t;
    n = outward(p);
    if (under) n = -n;
    if (dot(n, d) > -.01) n = normalize(n - d * (dot(n, d) + .01));
    float c = -dot(n, d);
    vec3 r = reflect(d, n), f = refract(d, n, under ? IOR : 1. / IOR);
    if (dot(f, f) < .5) { d = r; o = p + n * tiny; continue; }
    float F = under ? schlick(dot(f, -n), .02) : schlick(c, .02);
    if (!under) {
      if (first && !side.ready) { side = Ray(p + n * tiny, r, T * F, true); }
      else L += T * F * lamps(vec3(r.x, max(r.y, .02), r.z));
      vec3 h = normalize(key - d);
      L += T * lamp * pow(max(dot(n, h), 0.), 900.) * 5. * schlick(c, .02) * 6.;
    }
    if (paint > 0. && !under) {
      // The speed of the water on its surface, in the colours of the scale.
      vec3 q = p / size, u = mix(texture(driftA, q).xyz * speed.x, texture(driftB, q).xyz * speed.y, blend);
      float v = clamp((length(u) - range.x) / (range.y - range.x), 0., 1.);
      vec3 tone = decode(texture(lut, vec2((v * 255. + .5) / 256., .5)).rgb);
      L += T * (1. - F) * paint * tone * (.42 + .5 * max(dot(n, key), 0.)); T *= 1. - paint;
    }
    T *= 1. - F; d = f; o = p - n * tiny; under = !under;
    if (max(T.x, max(T.y, T.z)) < .004) return L;
  }
  return L;
}
void main() {
  vec4 a = back * vec4(uv * 2. - 1. + shift, -1., 1.), b = back * vec4(uv * 2. - 1. + shift, 1., 1.);
  vec3 d = normalize(b.xyz / b.w - a.xyz / a.w), o = eye;
  if (focus > 0.) { vec3 p = o + d * focus; o += right * lens.x + over * lens.y; d = normalize(p - o); }
  Ray side = Ray(vec3(0), vec3(0), vec3(0), false), none = side;
  vec3 c = follow(o, d, vec3(1), 10, true, side);
  if (side.ready && max(side.T.x, side.T.y) > .003) {
    none.ready = true;
    // Rays that leave upwards see the lamps, the others see the scene.
    c += follow(side.o, side.d, side.T, 4, false, none);
  }
  color = vec4(min(c, vec3(14)), 1.);
}`,
];

// A shock that crosses four layers at once: liquid, gas, liquid and solid. The
// first two meet at a curved surface. Lengths are parts of the drawn length.
// x runs across the layers, y upwards and z along the wave, towards the
// quiet side for small z. Two rows of the film: ahead of the front, behind it.
export const stack = [
  screen,
  room +
    `uniform mat4 back; uniform vec3 eye; uniform vec2 shift;
uniform sampler2D film, lut;   // value, speed along the wave, density
uniform vec4 from, to;         // ends of the four layers
uniform vec3 bowl;             // centre and radius of the curved surface
uniform vec3 size;             // of the block
uniform vec3 board;            // foot, top and place of the graph
uniform vec4 sheet;            // time, speed of the front, time between two marks, distance between two rows
uniform vec2 window, level, jump, tick;
uniform float front, each, pix;
uniform bool covered, tied;
in vec2 uv; out vec4 color;
int layer(vec2 p) {
  if (p.x > to.z) return 3;
  if (p.x > to.y) return 2;
  vec2 q = p - bowl.xy;
  return p.x < bowl.x && dot(q, q) > bowl.z * bowl.z ? 0 : 1;
}
vec3 probe(int r, float x, float side) {
  float q = clamp((x - from[r]) / (to[r] - from[r]), 0., 1.) * (each - 1.) + .5;
  return textureLod(film, vec2((float(r) * each + q) / (4. * each), .25 + .5 * side), 0.).rgb;
}
vec3 tone(float v) { return decode(textureLod(lut, vec2((clamp((v - window.x) / (window.y - window.x), 0., 1.) * 255. + .5) / 256., .5), 0.).rgb); }
vec3 over(vec4 a, vec3 b) { return a.rgb + b * (1. - a.a); }
// ---- the graph behind: the same values along the middle of the block
int middle(float x) { return x > to.z ? 3 : x > to.y ? 2 : x > from.y ? 1 : 0; }
float rise(float x, float side) { x = clamp(x, 0., 1.); return board.x + (board.y - board.x) * clamp((probe(middle(x), x, side).r - level.x) / (level.y - level.x), 0., 1.); }
float curve(vec2 p, float side, float w) {
  float d = 1e3; vec2 a = vec2(p.x - 5. * w, rise(p.x - 5. * w, side));
  for (int i = -4; i <= 5; i++) {
    float x = p.x + float(i) * w;
    vec2 b = vec2(x, rise(x, side)), q = (p - a) / w, r = (b - a) / w;
    d = min(d, length(q - r * clamp(dot(q, r) / max(dot(r, r), 1e-6), 0., 1.)));
    a = b;
  }
  return d;
}
vec4 graph(vec3 p, float w) {
  if (p.x < 0. || p.x > 1. || p.y < board.x - .01 || p.y > board.y + .04) return vec4(0);
  int r = middle(p.x);
  vec2 v = vec2(probe(r, p.x, 0.).r, probe(r, p.x, 1.).r), top = vec2(rise(p.x, 0.), rise(p.x, 1.));
  // The lower of the two stands in front.
  float first = top.x < top.y ? 0. : 1., low = min(top.x, top.y), high = max(top.x, top.y), side = p.y < low ? first : 1. - first;
  float under = step(p.y, high) * step(board.x, p.y), g = (p.y - board.x) / (board.y - board.x) * 4.;
  float rule = under > 0. ? 0. : smoothstep(1.2, .2, abs(fract(g + .5) - .5) * (board.y - board.x) / 4. / w) * .028;
  vec3 c = tone(side > .5 ? v.y : v.x);
  float deep = clamp((p.y - (p.y < low ? board.x : low)) / max(p.y < low ? low - board.x : high - low, 1e-4), 0., 1.);
  vec4 o = vec4(c, 1.) * under * mix(.14, .74, deep * deep) + vec4(vec3(rule), 0.);
  for (int i = 0; i < 2; i++) {
    float s = float(i), d = curve(p.xy, s, w);
    vec3 t = tone(i == 1 ? v.y : v.x);
    o.rgb += t * .24 * exp(-d * d * .012);
    o = mix(o, vec4(mix(t, vec3(1.), i == 1 ? .66 : .42) * 1.3, 1.), smoothstep(i == 1 ? 2.5 : 1.7, .8, d) * (i == 1 ? 1. : .85));
  }
  return o;
}
// ---- the room
float lit(vec3 p) {
  vec3 e = -p / key, f = (size - p) / key, mn = min(e, f), mx = max(e, f);
  return 1. - .85 * smoothstep(0., .22 * size.y, min(mx.x, min(mx.y, mx.z)) - max(max(mn.x, mn.z), 0.));
}
vec3 spill(float x, float side) {
  vec3 s = vec3(0);
  for (int i = -2; i <= 2; i++) { float at = clamp(x + float(i) * .05, 0., 1.); s += tone(probe(middle(at), at, side).r); }
  return s / 5.;
}
vec3 ground(vec3 o, vec3 d) {
  vec3 c = wall(d);
  if (d.y >= 0. || o.y <= 0.) return c;
  vec3 p = o - d * (o.y / d.y);
  vec2 q = p.xz - vec2(.5, .5 * size.z), out_ = max(abs(q) - vec2(.5, .5 * size.z), 0.);
  float far = dot(q, q) / 1.7;
  vec3 e = vec3(.030, .032, .036) * (lamp * key.y * lit(p) * exp(-far * 2.2) + vec3(.10, .12, .15) * exp(-far));
  // Light that the glowing layers throw on the table.
  e += vec3(.10) * spill(p.x, step(front, p.z)) * exp(-length(out_) * 9.) * .32;
  return mix(c, e, exp(-far * .5));
}
vec3 rear(vec3 o, vec3 d, bool dark) {
  vec3 c = dark ? vec3(0) : ground(o, d);
  float t = (board.z - o.z) / d.z;
  return t > 0. && (d.y >= 0. || t < -o.y / d.y) ? over(graph(o + d * t, max(t, distance(eye, o + d * t)) * pix), c) : c;
}
// ---- the block
vec3 steel(vec3 p, vec3 n, vec3 d) {
  float grain = bits(uvec2(ivec2(floor(vec2(p.y * 900. + 31. * n.x, p.x * 900.) + 4096.)))), long_ = bits(uvec2(ivec2(floor(vec2(p.z * 40. + 7. * grain, (p.x + p.y) * 900.) + 4096.))));
  vec3 c = vec3(.105, .110, .120) * (lamp * max(dot(n, key), 0.) * .62 + vec3(.30, .33, .37) * (.62 + .38 * n.y));
  vec3 across = normalize(cross(n, vec3(0., 0., 1.)) + vec3(1e-4, 0., 0.)), r = vec3(0);
  for (int i = -2; i <= 2; i++) r += lamps(normalize(reflect(d, normalize(n + across * float(i) * .16)))) / 5.;
  return (c + min(r, vec3(3.)) * vec3(.075, .079, .086)) * (.72 + .56 * mix(grain, long_, .6));
}
// Marks that move with the material. A mark is flat at the moment at which the
// front reaches it. From its speed on each side its place follows exactly.
float marks(vec3 p, int r, float side, float w) {
  float rel = probe(r, p.x, side).g - sheet.y, at = (sheet.x - (p.z - front) / rel) / sheet.z;
  return abs(fract(at + .5) - .5) * abs(rel) * sheet.z / w;
}
vec3 drawn(vec3 c, vec3 p, int r, float side, vec3 n, float w, float strength) {
  if (tied && abs(n.z) < .5) {
    c = mix(c, mix(c, vec3(1.), .8), strength * smoothstep(1.3, .35, marks(p, r, side, w)));
    if (n.y > .5) c = mix(c, mix(c, vec3(1.), .8), .4 * strength * smoothstep(1.3, .35, abs(fract((p.x - to.y) / sheet.w + .5) - .5) * sheet.w / w));
  }
  float d = abs(p.z - front) / w, e = 1e3;
  if (abs(n.z) < .5) c = mix(c + vec3(.35, .5, .6) * strength * exp(-d * d / 40.) * .7, vec3(1.5, 1.6, 1.7), strength * 1.4 * smoothstep(2.2, .7, d));
  // Where two materials meet.
  if (abs(n.x) < .5) {
    e = min(abs(p.x - to.y), abs(p.x - to.z));
    if (p.x < bowl.x) e = min(e, abs(length(p.xy - bowl.xy) - bowl.z));
    c += vec3(.45, .62, .68) * .7 * smoothstep(1.9, .4, e / w);
  }
  return c;
}
vec3 below(vec3 p, float w) {
  vec2 g = abs(fract((p.xz - vec2(to.y, tick.x)) / tick.y + .5) - .5) * tick.y / w;
  return vec3(.046, .050, .056) * (1. + 1.4 * smoothstep(1.4, .3, min(g.x, g.y))) + tone(probe(layer(p.xy), p.x, step(front, p.z)).r) * .05;
}
// The path of light: mist in the gas, water, metal. Mist and water glow in the
// tone of the value there. The mist is as thick as the gas is dense. The front
// is a sheet of light, brighter where the material becomes denser in it.
vec3 block(vec3 o, vec3 d, float t, vec3 n, bool dark) {
  vec3 p = o + d * t, p0 = p;
  float w = max(t, distance(eye, p)) * pix, side = step(front, p.z);
  int r = layer(p.xy);
  if (covered && n.y > .5) return drawn(tone(probe(r, p.x, side).r), p, r, side, n, w, .62);
  if (r == 3) return drawn(steel(p, n, d) + tone(probe(3, p.x, side).r) * (n.y > .5 ? .16 : .085), p, r, side, n, w, .4);
  bool water = r != 1;
  vec3 seen = lamps(reflect(d, n)) * schlick(-dot(n, d), .04) * (water ? .8 : .35);
  vec3 dir = water ? refract(d, n, 1. / 1.33) : d, clear = vec3(1), glow = vec3(0), end = vec3(0);
  for (int i = 0; i < 16; i++) {
    vec3 f = (step(vec3(0), dir) * size - p) / dir, m = vec3(0);
    float run = min(f.x, min(f.y, f.z));
    int what = 0, next = r;
    float c = r == 1 ? (dir.x > 0. ? to.y : -1.) : r == 2 ? (dir.x > 0. ? to.z : to.y) : -1.;
    if (c > 0.) { float a = (c - p.x) / dir.x; if (a < run) { run = max(a, 0.); what = 1; next = r + (dir.x > 0. ? 1 : -1); m = vec3(-sign(dir.x), 0., 0.); } }
    if (r < 2) {
      vec2 q = p.xy - bowl.xy;
      float A = dot(dir.xy, dir.xy), B = dot(q, dir.xy), C = dot(q, q) - bowl.z * bowl.z, h = B * B - A * C;
      if (h > 0.) {
        float a = (-B + (r == 0 ? -1. : 1.) * sqrt(h)) / A;
        if (a > 1e-5 && a < run && p.x + dir.x * a < bowl.x) { run = a; what = 2; next = 1 - r; m = vec3((q + dir.xy * a) / bowl.z, 0.); if (r == 1) m = -m; }
      }
    }
    float a = (front - p.z) / dir.z;
    if (a > 1e-5 && a < run) { run = a; what = 3; }
    run = max(run, 0.);
    float ds = run / 4.;
    for (int j = 0; j < 4; j++) {
      vec3 q = p + dir * run * (float(j) + .5) / 4., v = probe(r, q.x, side);
      vec3 k = tone(v.r) * (.55 + .45 * q.y / size.y);
      if (r != 1) { glow += clear * (k * 1.5 + vec3(.004, .022, .030)) * (1. - exp(-1.5 * ds)); clear *= exp(-vec3(3.4, 1.1, .6) * ds); }
      else { float b = 1. - exp(-1.05 * v.b * ds); glow += clear * (k * 1.35 + vec3(.020)) * b; clear *= 1. - b; }
    }
    p += dir * run;
    if (what == 3) {
      float slope = 1. - abs(dir.z);
      glow += clear * vec3(.55, .78, 1.) * (r == 1 ? jump.x : jump.y) * (.16 + .5 * slope * slope);
      side = 1. - side; p += dir * 1e-5;
      continue;
    }
    if (what == 0) {
      if (f.y <= min(f.x, f.z) && dir.y < 0.) { end = below(p, w); break; }
      m = f.y <= min(f.x, f.z) ? vec3(0., -1., 0.) : f.x < f.z ? vec3(-sign(dir.x), 0., 0.) : vec3(0., 0., -sign(dir.z));
      if (covered && m.y < -.5) { end = tone(probe(r, p.x, side).r) * .8; break; }
      vec3 away = r != 1 ? refract(dir, m, 1.33) : dir;
      if (away == vec3(0)) { dir = reflect(dir, m); p += dir * 1e-5; continue; }
      end = rear(p, away, dark);
      break;
    }
    if (next == 3) { end = drawn(steel(p, m, dir) + tone(probe(3, p.x, side).r) * .2, p, 3, side, vec3(0., 0., 1.), w, .3); break; }
    // From gas to liquid or back.
    vec3 bent = refract(dir, m, r != 1 ? 1.33 : 1. / 1.33);
    if (bent == vec3(0)) { dir = reflect(dir, m); p += dir * 2e-5; continue; }
    float slope = 1. - abs(dot(dir, m));
    glow += clear * (lamps(reflect(dir, m)) * schlick(abs(dot(dir, m)), .02) * .5 + vec3(.05, .10, .12) * slope * slope);
    dir = bent; r = next; p += dir * 1e-5;
  }
  vec3 c = seen + glow + clear * end;
  vec3 e = min(p0, size - p0) + abs(n) * 9.;
  c += vec3(.34, .44, .50) * .5 * smoothstep(1.9, .4, min(e.x, min(e.y, e.z)) / w);
  return drawn(c, p0, layer(p0.xy), step(front, p0.z), n, w, n.y > .5 ? .42 : .26);
}
vec3 scene(vec3 o, vec3 d, bool dark, out float near) {
  vec3 e = -o / d, f = (size - o) / d, a = min(e, f), b = max(e, f), n;
  float tb = (board.z - o.z) / d.z, t0 = max(a.x, max(a.y, a.z)), t1 = min(b.x, min(b.y, b.z));
  near = t0 < t1 && t0 > 0. ? t0 : 1e9;
  if (near > 1e8) return rear(o, d, dark);
  n = -sign(d) * step(vec3(t0 - 1e-6), a);
  if (dot(n, n) > 1.5) n = vec3(0., n.y, n.y == 0. ? n.z : 0.);
  vec3 c = block(o, d, t0, n, dark);
  if (tb > 0. && tb < t0) c = over(graph(o + d * tb, max(tb, distance(eye, o + d * tb)) * pix), c);
  return c;
}
void main() {
  vec4 a = back * vec4(uv * 2. - 1. + shift, -1., 1.), b = back * vec4(uv * 2. - 1. + shift, 1., 1.);
  vec3 o = eye, d = normalize(b.xyz / b.w - a.xyz / a.w);
  float near, skip;
  vec3 c = scene(o, d, false, near);
  float t = d.y < 0. ? -o.y / d.y : 1e9, wallAt = (board.z - o.z) / d.z;
  if (t < near && o.y > 0. && t < 1e8 && !(wallAt > 0. && wallAt < t && o.y + d.y * wallAt < board.y)) {
    vec3 p = o + d * t;
    vec2 q = p.xz - vec2(.5, .5 * size.z);
    c += scene(p + vec3(0., 1e-4, 0.), reflect(d, vec3(0., 1., 0.)), true, skip) * schlick(-d.y, .05) * exp(-dot(q, q) * .35) * .9;
  }
  color = vec4(c, 1.);
}`,
];

// ---- flow around and through things ----------------------------------------
// The map of the air has finer cells near the body: along each axis the place
// is a hyperbolic sine of the map coordinate.
const warp = `
uniform vec3 airLow, airHigh, bendAt, bendBy, bendLow, bendHigh; uniform bool bent;
vec3 unitOf(vec3 p) { return bent ? (asinh((p - bendAt) / bendBy) - bendLow) / (bendHigh - bendLow) : (p - airLow) / (airHigh - airLow); }
vec3 placeOf(vec3 t) { return bent ? bendAt + bendBy * sinh(mix(bendLow, bendHigh, t)) : mix(airLow, airHigh, t); }
`;
// For every point: where on the inlet its air came in, and how long ago. The
// computed velocity is followed upstream. Air that never came in has w = 0;
// where it goes round and round behind a body, z is negative.
export const origin = [
  screen,
  warp +
    `uniform sampler3D flow; uniform float pace, size; uniform int layer, count; in vec2 uv; out vec4 color;
vec3 at(vec3 p) { vec3 n = vec3(textureSize(flow, 0)); return texture(flow, ((p - airLow) / (airHigh - airLow) * (n - 1.) + .5) / n).xyz; }
void main() {
  vec3 p = placeOf(vec3(uv, (float(layer) + .5) / float(count))), n = vec3(textureSize(flow, 0)), first = p, span = airHigh - airLow;
  float ds = .5 * min(span.x / n.x, min(span.y / n.y, span.z / n.z)), time = 0., far = first.x - airLow.x + size;
  vec4 found = vec4(0); bool slow = false, round = true;
  for (int k = 0; k < 1100; k++) {
    if (float(k) * ds > far) break;
    vec3 u = at(p); float s = length(u);
    if (s < 2e-4 * pace) { slow = true; break; }
    u = at(p - .5 * ds * u / s); s = length(u);
    if (s < 2e-4 * pace) { slow = true; break; }
    vec3 q = p - ds * u / s;
    if (q.x <= airLow.x) {
      float part = (p.x - airLow.x) / max(p.x - q.x, 1e-12);
      q = mix(p, q, part);
      // The mean speed on the way. Unlike the time it stays smooth up to a
      // wall, where the time has no bound.
      color = vec4(q.y, q.z, (first.x - airLow.x) / max(time + part * ds / s, 1e-20), 1.);
      return;
    }
    p = clamp(q, airLow, airHigh); time += ds / s;
  }
  color = vec4(0);
  if (slow) return;
  // It took a long way round. It circles unless it leaves with the stream.
  p = first; far = airHigh.x - first.x + size;
  for (int k = 0; k < 1100; k++) {
    if (float(k) * ds > far) break;
    vec3 u = at(p); float s = length(u);
    if (s < 2e-4 * pace) break;
    u = at(p + .5 * ds * u / s); s = length(u);
    if (s < 2e-4 * pace) break;
    p += ds * u / s;
    if (p.x >= airHigh.x) return;
  }
  color.z = -1.;
}`,
];
// How strongly the map stretches here, how fast the mean speed changes, and
// where the air circles. Threads of smoke that became thinner than the samples
// of the map fade out instead of breaking up.
export const ease = [
  screen,
  warp +
    `uniform sampler3D map; uniform float thick; uniform int layer; out vec4 color;
void main() {
  ivec3 i = ivec3(gl_FragCoord.xy, layer), n = textureSize(map, 0);
  float sum = 0., good = 1., bend = 0., voxel = 1e9;
  for (int k = 0; k < 3; k++) {
    ivec3 e = ivec3(k == 0, k == 1, k == 2), u = min(i + e, n - 1), v = max(i - e, ivec3(0));
    vec4 a = texelFetch(map, u, 0), b = texelFetch(map, v, 0);
    float gap = placeOf((vec3(u) + .5) / vec3(n))[k] - placeOf((vec3(v) + .5) / vec3(n))[k], cell = gap / float(max(u[k] - v[k], 1));
    good = min(good, min(a.w, b.w));
    vec2 d = (a.xy - b.xy) / gap;
    float rise = (a.z * a.w - b.z * b.w) / gap;
    sum += dot(d, d); bend += rise * rise; voxel = min(voxel, cell);
  }
  float g = sqrt(sum), circling = 0.;
  for (int k = 0; k < 27; k++) {
    vec4 m = texelFetch(map, clamp(i + ivec3(k % 3, (k / 3) % 3, k / 9) - 1, ivec3(0), n - 1), 0);
    circling += m.w < .5 && m.z < -.5 ? 1. / 27. : 0.;
  }
  color = vec4(good * smoothstep(.10, .40, thick / max(g, 1e-6) / voxel), good > .5 ? g : 1e3, sqrt(bend), circling);
}`,
];
const air = `
uniform sampler3D map, ease, flow; uniform vec3 low, high; uniform vec4 duct, rake; uniform float rows, now, age, beat, milk, cross; uniform vec2 mix2, behind; uniform int style;
vec3 inRoom(vec3 p) { return (p - low) / (high - low); }
float free(vec3 p) { vec3 n = vec3(textureSize(flow, 0)); return textureLod(flow, ((p - airLow) / (airHigh - airLow) * (n - 1.) + .5) / n, 0.).w; }
// Smoke at a point, and how far the next smoke is away at least. The
// eddy is the share of air that circles there and never came in.
float smoke(vec3 p, out float gap, out float eddy) {
  vec3 q = unitOf(p);
  vec4 m = textureLod(map, q, 0.), e = textureLod(ease, q, 0.);
  gap = 0.; eddy = 0.;
  if (any(lessThan(q, vec3(0))) || any(greaterThan(q, vec3(1)))) return 0.;
  eddy = smoothstep(.40, .66, e.a) * smoothstep(.2, .7, free(p));
  if (style == 0 && m.w < .5) return 0.;
  // At a wall the mean speed is zero, so there it is not divided by the weight.
  float way = max(p.x - airLow.x, 0.), v = max(style == 1 ? m.z : m.z / m.w, 1e-20), since = way / v;
  float phase = fract((now - since) / beat), front = smoothstep(0., .12 * beat, age - since);
  if (front <= 0.) return 0.;
  if (style == 1) {
    // Dye let in at equal times over the whole section. It fades where its
    // layers are thinner than the samples of the map, and when it gets old.
    if (duct.z > 0. && length(p.yz - duct.xy) > duct.z * .998) return 0.;
    float cell = (airHigh.y - airLow.y) / float(textureSize(map, 0).y), thin = cell * (1. + way * e.b / v) / (v * beat);
    return front * smoothstep(0., .03, phase) * smoothstep(.30, .05, phase) * smoothstep(.34, .08, thin) * smoothstep(1.9, 1.1, since / cross);
  }
  m.xyz /= m.w;
  front *= smoothstep(.5, .95, m.w);
  vec2 o = m.xy - rake.xy;
  // The same row again, at other depths.
  if (behind.y > 0.) o.y -= behind.x * clamp(floor(o.y / behind.x + .5), -behind.y, 0.);
  // Rows of nozzles, one upright and one flat.
  vec2 k = o - (clamp(floor(o / rake.z), -rows, rows - 1.) + .5) * rake.z, d2 = vec2(length(vec2(k.x, o.y)), length(vec2(o.x, k.y)));
  float d = min(mix2.x > .01 ? d2.x : 1e9, mix2.y > .01 ? d2.y : 1e9);
  vec2 body = smoothstep(vec2(2.1), vec2(.8), d2 / rake.w) * mix2;
  front *= smoothstep(high.x, mix(high.x, low.x, .14), p.x);
  gap = max(d - 2.1 * rake.w, 0.) / max(e.y, 1.);
  float puff = smoothstep(0., .16, phase) * smoothstep(1., .34, phase);
  return front * max(body.x, body.y) * e.x * mix(.30, 1., puff);
}
`;
// Share of the key light that reaches each point through smoke and past the
// body.
export const veil = [
  screen,
  warp +
    air +
    `uniform vec3 toKey; uniform int layer, count; in vec2 uv; out vec4 color;
void main() {
  vec3 p = low + vec3(uv, (float(layer) + .5) / float(count)) * (high - low), b = (mix(low, high, step(0., toKey)) - p) / toKey;
  float far = min(b.x, min(b.y, b.z)), size = high.y - low.y, dt = min(far, size) / 30., sum = 0., wall = 1., gap, eddy;
  for (int k = 0; k < 30; k++) {
    vec3 q = p + toKey * dt * (float(k) + .7);
    sum += smoke(q, gap, eddy);
    if (duct.z <= 0.) wall = min(wall, smoothstep(.0, .7, free(q)));
  }
  color = vec4(exp(-sum * dt * milk * .55) * mix(.06, 1., wall), 0, 0, 0);
}`,
];
const world = `
uniform mat3 pose; uniform vec3 low, high; uniform float tiles; uniform bool block; uniform sampler3D veil; uniform bool veiled;
float keyAt(vec3 p) {
  float t = veiled ? textureLod(veil, clamp((p - low) / (high - low), vec3(0), vec3(1)), 0.).r : 1.;
  vec3 out2 = step(low - 1e-6, p) * step(p, high + 1e-6);
  return mix(1., t, veiled ? out2.x * out2.y * out2.z : 0.);
}
`;
// The room and the black glass table that the scene stands on, with fine
// lines at round distances under the computed region.
export const stand = [
  screen,
  room +
    world +
    `uniform mat4 back; uniform vec3 eye; uniform vec2 shift; uniform sampler2D mirror; in vec2 uv; out vec4 color;
void main() {
  vec4 a = back * vec4(uv * 2. - 1. + shift, -1., 1.), b = back * vec4(uv * 2. - 1. + shift, 1., 1.);
  vec3 d = pose * normalize(b.xyz / b.w - a.xyz / a.w), o = pose * eye, lo = pose * low, hi = pose * high;
  vec3 c = wall(d);
  float t = (lo.y - o.y) / d.y;
  if (t > 0. && o.y > lo.y) {
    vec3 p = o + d * t; vec2 mid = .5 * (lo.xz + hi.xz), half2 = .5 * (hi.xz - lo.xz), q = p.xz - mid;
    float size = length(hi - lo), far = dot(q, q) / (size * size);
    // Light on the table: the key light minus the shadow of the scene.
    float lit = keyAt(transpose(pose) * vec3(p.x, lo.y + .004 * (hi.y - lo.y), p.z));
    if (block) {
      vec3 e = (lo - p) / key, f = (hi - p) / key, mn = min(e, f), mx = max(e, f);
      float s = max(max(mn.x, mn.z), 0.), r = min(mx.x, min(mx.y, mx.z));
      lit *= 1. - .92 * smoothstep(0., .22 * (hi.y - lo.y), r - s);
    }
    vec2 gap = max(abs(q) - half2, 0.);
    vec3 e = vec3(.030, .032, .036) * (lamp * key.y * lit * exp(-far * 2.2) + vec3(.10, .12, .15) * exp(-far));
    vec2 g = (p.xz - lo.xz) / tiles, w = max(fwidth(g), vec2(1e-5)), l = abs(fract(g - .5) - .5) / w;
    float line = 1. - smoothstep(.2, 1.1, min(l.x, l.y)), inside = 1. - smoothstep(0., .004 * size, max(gap.x, gap.y));
    vec2 rim = abs(abs(q) - half2) / max(fwidth(q), vec2(1e-6));
    e += vec3(.030, .036, .042) * inside * line * (1. - smoothstep(.15, .5, max(w.x, w.y))) * (.35 + .65 * lit);
    vec3 seen = vec3(0);
    vec2 px = 1. / vec2(textureSize(mirror, 0));
    for (int k = 0; k < 9; k++) seen += textureLod(mirror, uv + (vec2(k % 3, k / 3) - 1.) * px * 1.2, 0.).rgb / 9.;
    c = mix(c, e, exp(-far * .5)) + seen * schlick(-d.y, .045) * exp(-far * .6);
  }
  color = vec4(c, 1.);
}`,
];
// A solid surface under the lamps. A value on it keeps the hue of its scale.
export const skin = [
  `uniform mat4 view; layout(location = 0) in vec3 at; layout(location = 1) in vec3 normal; layout(location = 2) in float value;
out vec3 spot, face; out float v;
void main() { spot = at; face = normal; v = value; gl_Position = view * vec4(at, 1.); }`,
  room +
    world +
    `uniform vec3 eye, tone; uniform vec2 range, rise; uniform float gloss; uniform sampler2D lut; uniform bool tinted; in vec3 spot, face; in float v; out vec4 color;
void main() {
  vec3 d = normalize(spot - eye), n = normalize(face);
  if (dot(n, d) > 0.) n = -n;
  float lit = keyAt(spot + n * .012 * length(high - low));
  vec3 u = pose * n, w = pose * d, base = tinted && v > -1e29 ? decode(texture(lut, vec2(clamp((v - range.x) / (range.y - range.x), .002, .998), .5)).rgb) : tone;
  float k = max(dot(u, key), 0.);
  vec3 c = base * (lamp * k * lit * .72 + vec3(.30, .33, .37) * (.62 + .38 * u.y));
  // A cut face: turned metal under a lamp from above.
  if (v < -1e29) c = tone * mix(.16, .86, smoothstep(0., 1.15, (spot.y - rise.x) / (rise.y - rise.x))) * vec3(1., 1.01, 1.04);
  c += lamps(reflect(w, u)) * min(schlick(-dot(u, w), .04), .22) * gloss;
  color = vec4(c, 1.);
}`,
];
const cloud = `
uniform sampler3D cloud; uniform vec3 low, high; uniform vec2 window; uniform vec4 duct;
// Red holds value × mask and green the mask, so walls do not bleed.
vec2 probe(vec3 p) {
  vec3 n = vec3(textureSize(cloud, 0));
  vec2 s = texture(cloud, ((p - low) / (high - low) * (n - 1.) + .5) / n).rg;
  return vec2(s.g > 0. ? s.r / s.g : 0., s.g);
}
vec3 decode(vec3 c) { return mix(c / 12.92, pow((c + .055) / 1.055, vec3(2.4)), step(.04045, c)); }
`;
// A measuring plane: its colours equal the scale and carry no light.
export const plate = [
  `uniform mat4 view; uniform vec3 corner, right, up; out vec3 at;
void main() {
  at = corner + right * float(gl_VertexID & 1) + up * float(gl_VertexID >> 1);
  gl_Position = view * vec4(at, 1.);
}`,
  cloud +
    `uniform sampler2D lut; uniform float bands, shade; in vec3 at; out vec4 color;
void main() {
  vec2 s = probe(at);
  if (s.g < .34) discard;
  if (duct.z > 0.) { float r = length(at.yz - duct.xy); if (r > duct.z || r < duct.w) discard; }
  float t = clamp((s.r - window.x) / (window.y - window.x), 0., 1.);
  vec3 c = decode(texture(lut, vec2((t * 255. + .5) / 256., .5)).rgb);
  if (bands > 0.) {
    float q = t * bands, w = fwidth(q), d = abs(fract(q - .5) - .5) / max(w, 1e-6);
    c = mix(c, c * .3, .6 * (1. - smoothstep(.35, 1.25, d)));
  }
  color = vec4(c * shade, 1.);
}`,
];
// Streamlines as lit cords. The bright beat runs with the flow.
export const cord = [
  `uniform mat4 view; uniform vec3 eye; uniform float width;
layout(location = 0) in vec3 at; layout(location = 1) in vec3 dir; layout(location = 2) in vec4 data;
out float side, time, pace, ends; out vec3 normal, across, spot;
void main() {
  side = data.x; time = data.y; pace = data.z; ends = data.w; spot = at;
  vec3 w = normalize(eye - at);
  across = normalize(cross(dir, w)); normal = normalize(cross(across, dir));
  gl_Position = view * vec4(at + across * side * width, 1.);
}`,
  room +
    world +
    `uniform float clock, period; uniform vec3 tone; uniform bool plain; uniform sampler2D lut; in float side, time, pace, ends; in vec3 normal, across, spot; out vec4 color;
void main() {
  if (ends < .02) discard;
  vec3 base = plain ? tone : decode(texture(lut, vec2(clamp(pace, .002, .998), .5)).rgb);
  float beat = period > 0. ? pow(fract(time / period - clock), 5.) : 0., s = clamp(side, -1., 1.);
  vec3 n = pose * normalize(across * s + normal * sqrt(max(0., 1. - s * s)));
  vec3 c = base * (lamp * max(dot(n, key), 0.) * .8 * keyAt(spot) + vec3(.34, .36, .40)) + vec3(.10) * pow(max(dot(n, normalize(key + pose * normal)), 0.), 24.);
  color = vec4(plain ? c * (.75 + .9 * beat) : mix(c, vec3(.9), .5 * beat), 1.);
}`,
];
// Threads of smoke as nested tubes of paths. The volume between two tubes
// carries the same smoke all the way, so a thread that the flow stretches to
// a film turns faint, as real smoke does. Each picture draws every layer at
// another depth (`inner`), and their mean is smooth.
export const thread = [
  `uniform sampler2D paths; uniform int rings, around, shells; uniform float inner; uniform vec3 shift; uniform mat4 view;
out vec3 spot, normal; out float q, span, time, live;
vec4 one(int row, int rim, int ring) { return texelFetch(paths, ivec2(clamp(ring, 0, rings - 1), row * around + (rim + around) % around), 0); }
vec3 at(int row, int rim, int ring) { return mix(one(row, rim, ring).xyz, one(row + 1, rim, ring).xyz, inner); }
void main() {
  int k = gl_InstanceID % around, layer = (gl_InstanceID / around) % shells, row = gl_InstanceID / (around * shells) * (shells + 1) + layer;
  int i = gl_VertexID >> 1, rim = k + (gl_VertexID & 1);
  vec4 a = one(row, rim, i), b = one(row + 1, rim, i);
  vec3 out2 = b.xyz - a.xyz;
  normal = cross(at(row, rim, i + 1) - at(row, rim, i - 1), at(row, rim + 1, i) - at(row, rim - 1, i));
  normal = length(normal) > 0. ? normalize(normal) : vec3(0, 1, 0);
  if (dot(normal, out2) < 0.) normal = -normal;
  spot = mix(a.xyz, b.xyz, inner) + shift; span = dot(out2, normal); time = mix(a.w, b.w, inner);
  q = (float(layer) + inner) / float(shells); live = min(a.w, b.w) < 0. ? 0. : 1.;
  gl_Position = view * vec4(spot, 1.);
}`,
  room +
    world +
    `uniform vec3 eye, toKey; uniform float now, age, beat, milk, strength, tint, thin; uniform sampler3D cloud; uniform sampler2D lut; uniform vec2 window;
in vec3 spot, normal; in float q, span, time, live; out vec4 color;
void main() {
  if (live < .999) discard;
  float front = smoothstep(0., .12 * beat, age - time) * smoothstep(high.x, mix(high.x, low.x, .14), spot.x);
  if (front <= 0.) discard;
  vec3 d = normalize(spot - eye), n = normalize(normal);
  float phase = fract((now - time) / beat), puff = smoothstep(0., .16, phase) * smoothstep(1., .34, phase);
  // A ray crosses a round layer over a limited length, even at its rim. Films
  // are drawn fainter than they are, or they would hide what they wrap.
  float o = exp(-3.4 * q * q) * smoothstep(1., .8, q) * pow(clamp(span / thin, 0., 1.), .9) * front * mix(.30, 1., puff) * strength * milk * span / max(abs(dot(n, d)), mix(.5, .16, q));
  float form = mix(.46, 1.42, smoothstep(-1., .9, dot(n, toKey) * smoothstep(0., .8, q))), glance = dot(pose * d, key);
  float lobe = .9 + .9 * pow(max(glance, 0.), 4.) + .2 * max(-glance, 0.);
  vec3 tone = vec3(.80, .85, .92);
  if (tint > 0.) {
    vec3 s = vec3(textureSize(cloud, 0)); vec2 v = textureLod(cloud, ((spot - low) / (high - low) * (s - 1.) + .5) / s, 0.).rg;
    tone = mix(tone, decode(texture(lut, vec2(clamp((v.r / max(v.g, 1e-4) - window.x) / (window.y - window.x), .002, .998), .5)).rgb) * 1.5, tint);
  }
  color = vec4(tone * (lamp * keyAt(spot) * form * lobe * .74 + vec3(.075, .09, .115)), 1.) * o;
}`,
];
// The gathered threads over the picture behind them.
export const mist = [
  screen,
  `uniform sampler2D map; in vec2 uv; out vec4 color;
void main() {
  vec4 m = texelFetch(map, ivec2(gl_FragCoord.xy), 0);
  float a = 1. - exp(-m.a);
  color = vec4(m.rgb / max(m.a, 1e-5) * a, a);
}`,
];
// Dye in a pipe, or the air that circles behind a body, in front of the solid
// picture.
export const drift = [
  screen,
  room +
    warp +
    air +
    `uniform mat3 pose; uniform mat4 back; uniform vec3 eye, toKey, boxLow, boxHigh; uniform vec2 shift; uniform float turn, thick; uniform vec3 dye; uniform int steps; uniform sampler2D solid, depth; uniform sampler3D veil; uniform sampler3D cloud; uniform sampler2D lut; uniform vec2 window; uniform float tint;
in vec2 uv; out vec4 color;
float hash(vec2 p) { return fract(52.9829189 * fract(dot(p, vec2(.06711056, .00583715)))); }
void main() {
  vec4 base = texelFetch(solid, ivec2(gl_FragCoord.xy), 0); float z = texelFetch(depth, ivec2(gl_FragCoord.xy), 0).r;
  vec2 q = uv * 2. - 1. + shift;
  vec4 a = back * vec4(q, -1., 1.), b = back * vec4(q, z * 2. - 1., 1.);
  vec3 o = eye, e = b.xyz / b.w; float stop = z < 1. ? length(e - o) : 1e9;
  vec3 d = normalize((back * vec4(q, 1., 1.)).xyz / (back * vec4(q, 1., 1.)).w - a.xyz / a.w);
  vec3 f = (boxLow - o) / d, g = (boxHigh - o) / d, mn = min(f, g), mx = max(f, g);
  float s = max(max(mn.x, mn.y), max(mn.z, 0.)), end = min(min(mx.x, mx.y), min(mx.z, stop));
  if (duct.z > 0.) {
    vec2 c = o.yz - duct.xy; float A = dot(d.yz, d.yz), B = dot(c, d.yz), C = dot(c, c) - duct.z * duct.z, D = B * B - A * C;
    if (D <= 0.) { color = base; return; }
    s = max(s, (-B - sqrt(D)) / A); end = min(end, (-B + sqrt(D)) / A);
  }
  if (end <= s) { color = base; return; }
  float fine = (end - s) / float(steps), t = s + fine * fract(hash(gl_FragCoord.xy) + turn), clear = 1., gap, eddy;
  vec3 sum = vec3(0), w = pose * d;
  float glance = dot(w, key), phase = .9 + .9 * pow(max(glance, 0.), 4.) + .2 * max(-glance, 0.);
  for (int k = 0; k < steps && t < end && clear > .015; k++) {
    vec3 p = o + d * t;
    float r = smoke(p, gap, eddy), dt = fine;
    if (style == 0) r = 0.;
    if (eddy > .01) {
      // Air that circles behind the body, dyed. Denser dye would hide it.
      float lit = textureLod(veil, inRoom(p), 0.).r, o2 = 1. - exp(-eddy * dt * thick);
      sum += clear * o2 * dye * (lamp * (.3 + .7 * lit) * .62 + vec3(.24, .24, .26));
      clear *= 1. - o2;
    }
    if (r > .004) {
      float lit = textureLod(veil, inRoom(p), 0.).r;
      vec3 tone = vec3(.80, .85, .92);
      if (tint > 0.) {
        vec3 n = vec3(textureSize(cloud, 0)); vec2 v = textureLod(cloud, (inRoom(p) * (n - 1.) + .5) / n, 0.).rg;
        tone = mix(tone, decode(texture(lut, vec2(clamp((v.r / max(v.g, 1e-4) - window.x) / (window.y - window.x), .002, .998), .5)).rgb) * 1.5, tint);
      }
      float o2 = 1. - exp(-r * dt * milk);
      sum += clear * o2 * tone * (lamp * lit * phase * .74 + vec3(.075, .09, .115));
      clear *= 1. - o2;
    }
    t += dt;
  }
  color = vec4(sum + clear * base.rgb, 1.);
}`,
];
// The wall of a round pipe.
export const shell = [
  skin[0],
  room +
    `uniform mat3 pose; uniform vec3 eye; uniform float side; in vec3 spot, face; in float v; out vec4 color;
void main() {
  vec3 d = normalize(spot - eye), n = normalize(face);
  bool front = dot(n, d) < 0.;
  if (front != side > 0.) discard;
  if (!front) n = -n;
  vec3 u = pose * n, w = pose * d;
  float c = -dot(u, w), F = schlick(c, .04), edge = smoothstep(.42, .06, c);
  vec3 light = lamps(reflect(w, u)) * F * (front ? .42 : .2) + vec3(.09, .14, .15) * edge * edge * (front ? 1. : .5);
  color = vec4(light, clamp(F * .3 + .22 * edge, 0., 1.) * (front ? 1. : .6));
}`,
];
// A shock: a sheet that glows more the flatter it is seen.
export const wave = [
  skin[0],
  room +
    `uniform mat3 pose; uniform vec3 eye; in vec3 spot, face; in float v; out vec4 color;
void main() {
  vec3 d = normalize(spot - eye), n = normalize(face);
  if (dot(n, d) > 0.) n = -n;
  vec3 u = pose * n, w = pose * d;
  float c = -dot(u, w), edge = smoothstep(.75, .05, c);
  color = vec4(vec3(.50, .74, 1.) * (.055 + .5 * edge) + lamps(reflect(w, u)) * schlick(c, .04) * .3, .05 + .16 * edge);
}`,
];
// Values as fog, or one surface of equal value.
// Waves along one direction: a tube or a slab of three materials on the table,
// and the graph of the same values standing behind it in light. The tone of a
// value is exact on the top of the slab, along the middle of the tube and in
// the graph. Lengths are parts of the drawn length.
export const lane = [
  screen,
  room +
    `const int CUTS = 12, TIES = 192, FRONTS = 8;
uniform mat4 back; uniform vec3 eye; uniform vec2 shift;
uniform sampler2D film, lut;   // red: value, green: density, one block per region
uniform float cuts[CUTS], kinds[CUTS], sharp[CUTS], ties[TIES], fronts[FRONTS];
uniform int count, tied, fronted;
uniform bool covered;          // the top of the slab carries the tones of the value
uniform vec2 rule;             // first place with a number, and the step between two
uniform float each, turn, pix, middle;
uniform vec2 window, level;    // part of the scale in use; values at the foot and the top of the graph
uniform vec3 slab;             // height and depth; radius of the tube, 0 for a slab
uniform vec3 board;            // foot, top and place of the graph
in vec2 uv; out vec4 color;
int region(float x) { int r = 0; for (int i = 1; i < count; i++) if (x > cuts[i]) r = i; return r; }
vec2 probe(float x, float across) {
  int r = region(x);
  float q = clamp((x - cuts[r]) / max(cuts[r + 1] - cuts[r], 1e-7), 0., 1.) * each;
  return textureLod(film, vec2((float(r) * each + clamp(q, .5, each - .5)) / float(textureSize(film, 0).x), across), 0.).rg;
}
vec3 tone(float v) { return decode(textureLod(lut, vec2((clamp((v - window.x) / (window.y - window.x), 0., 1.) * 255. + .5) / 256., .5), 0.).rgb); }
float rise(float x) { return board.x + (board.y - board.x) * clamp((probe(x, .5).r - level.x) / (level.y - level.x), 0., 1.); }
vec3 spill(float x, float wide) {
  vec3 s = vec3(0);
  for (int i = -2; i <= 2; i++) { float at = x + float(i) * wide * .5; if (at > 0. && at < 1.) s += tone(probe(at, .5).r); }
  return s / 5.;
}
// The graph is made of light, so it hides nothing: colour and cover.
vec4 graph(vec3 p, float w) {
  if (p.x < 0. || p.x > 1. || p.y < board.x - .01 || p.y > board.y + .04) return vec4(0);
  vec3 c = tone(probe(p.x, .5).r);
  float top = rise(p.x), d = 1e3;
  vec2 a = vec2(p.x - 5. * w, rise(clamp(p.x - 5. * w, 0., 1.)));
  for (int i = -4; i <= 5; i++) {
    float x = p.x + float(i) * w;
    vec2 b = vec2(x, rise(clamp(x, 0., 1.))), q = (p.xy - a) / w, r = (b - a) / w;
    d = min(d, length(q - r * clamp(dot(q, r) / max(dot(r, r), 1e-6), 0., 1.)));
    a = b;
  }
  float deep = clamp((p.y - board.x) / max(top - board.x, 1e-4), 0., 1.), under = step(p.y, top) * step(board.x, p.y);
  float g = (p.y - board.x) / (board.y - board.x) * 4., rule = under > 0. ? 0. : smoothstep(1.2, .2, abs(fract(g + .5) - .5) * (board.y - board.x) / 4. / w) * .028;
  vec4 o = vec4(c, 1.) * under * mix(.16, .82, deep * deep) + vec4(vec3(rule), 0.);
  for (int i = 0; i < fronted; i++) {
    float e = smoothstep(1.4, .3, abs(p.x - fronts[i]) / w) * (under > 0. ? .25 : .5);
    o = mix(o, vec4(.8, .88, 1., 1.), e);
  }
  o.rgb += c * .28 * exp(-d * d * .012);
  return mix(o, vec4(mix(c, vec3(1.), .62) * 1.35, 1.), smoothstep(2.4, 1.1, d));
}
float axisY() { return slab.x * .5; }
// Light of the key lamp that reaches the table.
float lit(vec3 p) {
  if (slab.z > 0.) {
    vec2 q = vec2(axisY(), slab.y * .5) - p.yz, k = normalize(key.yz);
    float away = abs(q.x * k.y - q.y * k.x), ahead = dot(q, k), x = p.x + key.x * ahead / length(key.yz);
    return 1. - .72 * smoothstep(1.08 * slab.z, .72 * slab.z, away) * step(0., ahead) * smoothstep(-.01, .01, x) * smoothstep(1.01, .99, x);
  }
  vec3 e = -p / key, f = (vec3(1., slab.xy) - p) / key, mn = min(e, f), mx = max(e, f);
  return 1. - .85 * smoothstep(0., .22 * slab.x, min(mx.x, min(mx.y, mx.z)) - max(max(mn.x, mn.z), 0.));
}
vec3 ground(vec3 o, vec3 d) {
  vec3 c = wall(d);
  if (d.y >= 0. || o.y <= 0.) return c;
  vec3 p = o - d * (o.y / d.y);
  vec2 q = p.xz - vec2(.5, .5 * slab.y);
  float far = dot(q, q) / 1.7;
  vec3 e = vec3(.030, .032, .036) * (lamp * key.y * lit(p) * exp(-far * 2.2) + vec3(.10, .12, .15) * exp(-far));
  // Light that the coloured parts throw on the table.
  float z = p.z - board.z;
  e += vec3(.10) * spill(p.x, .06 + z) * exp(-abs(z) * 3.6) * .55;
  if (slab.z > 0.) { float r = length(vec2(axisY(), p.z - slab.y * .5)) / slab.z; e += vec3(.13) * spill(p.x, .5 * slab.z * r) / (r * r); }
  return mix(c, e, exp(-far * .5));
}
vec3 over(vec4 a, vec3 b) { return a.rgb + b * (1. - a.a); }
// Everything behind a thing on the table.
vec3 rear(vec3 o, vec3 d, bool dark) {
  vec3 c = dark ? vec3(0) : ground(o, d);
  float t = (board.z - o.z) / d.z;
  return t > 0. && (d.y >= 0. || t < -o.y / d.y) ? over(graph(o + d * t, max(t, distance(eye, o + d * t)) * pix), c) : c;
}
// Metal, brushed along the wave.
vec3 steel(vec3 p, vec3 n, vec3 d) {
  float grain = bits(uvec2(ivec2(floor(vec2(p.y * 900., p.z * 900. + 31. * n.x) + 4096.)))), long_ = bits(uvec2(ivec2(floor(vec2(p.x * 40. + 7. * grain, p.y * 900.) + 4096.))));
  vec3 c = vec3(.105, .110, .120) * (lamp * max(dot(n, key), 0.) * .62 + vec3(.30, .33, .37) * (.62 + .38 * n.y));
  vec3 across = normalize(cross(n, vec3(1., 0., 0.)) + vec3(0., 0., 1e-4)), r = vec3(0);
  for (int i = -2; i <= 2; i++) r += lamps(normalize(reflect(d, normalize(n + across * float(i) * .16)))) / 5.;
  return (c + min(r, vec3(3.)) * vec3(.052, .055, .060)) * (.80 + .40 * mix(grain, long_, .6));
}
// What is drawn on a coloured surface at one place along the wave.
vec3 drawn(vec3 c, float x, float w, float strength) {
  float d = 1e3;
  if (tied > 0) {
    int a = 0, b = tied; // the carried lines are in order
    while (b - a > 1) { int m = (a + b) / 2; if (ties[m] <= x) a = m; else b = m; }
    d = min(abs(x - ties[a]), b < tied ? abs(ties[b] - x) : 1e3);
  }
  c = mix(c, mix(c, vec3(1.), .8), strength * smoothstep(1.3, .35, d / w));
  d = 1e3;
  for (int i = 0; i < fronted; i++) d = min(d, abs(x - fronts[i]));
  return mix(c + vec3(.35, .5, .6) * strength * exp(-d * d / (w * w * 40.)) * .6, vec3(1.5, 1.6, 1.7), strength * smoothstep(2.2, .7, d / w));
}
vec3 lid(vec3 p, float w) { return drawn(tone(probe(p.x, 1. - p.z / slab.y).r), p.x, w, .62); }
// The table under the slab, lit through it.
vec3 below(vec3 p, float w) {
  float x = (p.x - rule.x) / rule.y, line = smoothstep(1.4, .3, abs(fract(x + .5) - .5) * rule.y / w);
  return vec3(.050, .054, .060) * (1. + 1.6 * line) + tone(probe(clamp(p.x, 0., 1.), 1. - p.z / slab.y).r) * .05;
}
// The path of light through the slab: mist in the gas, water, and metal. Mist
// and water glow in the tone of the value there. The mist is as thick as the
// gas is dense. Light bends at the water, as it does at a flat pane.
vec3 block(vec3 o, vec3 d, float t, vec3 n, bool dark) {
  vec3 p = o + d * t, size = vec3(1., slab.xy), p0 = p;
  float w = max(t, distance(eye, p)) * pix;
  if (covered && n.y > .5) return lid(p, w);
  int r = n.x < -.5 ? 0 : n.x > .5 ? count - 1 : region(p.x);
  if (kinds[r] > 2.5) return drawn(steel(p, n, d) + tone(probe(p.x, 1. - p.z / slab.y).r) * .20 * (n.y > .5 ? 1. : .6), p.x, w, .34);
  vec3 seen = lamps(reflect(d, n)) * schlick(-dot(n, d), .04) * (kinds[r] > 1.5 ? .8 : .35);
  vec3 dir = kinds[r] > 1.5 ? refract(d, n, 1. / 1.33) : d, clear = vec3(1), glow = vec3(0), end = vec3(0);
  for (int i = 0; i < 12; i++) {
    vec3 f = (step(vec3(0), dir) * size - p) / dir;
    float side = ((dir.x > 0. ? cuts[r + 1] : cuts[r]) - p.x) / dir.x, face = min(f.y, f.z), run = max(min(side, face), 0.), ds = run / 5.;
    bool water = kinds[r] > 1.5;
    for (int j = 0; j < 5; j++) {
      vec3 q = p + dir * run * (float(j) + .5) / 5.;
      vec2 v = probe(clamp(q.x, cuts[r] + 1e-5, cuts[r + 1] - 1e-5), 1. - q.z / slab.y);
      vec3 c = tone(v.r) * (.55 + .45 * q.y / slab.x);
      if (water) { vec3 a = vec3(4.6, 1.5, .85) * ds; glow += clear * (c * 1.5 + vec3(.004, .022, .030)) * (1. - exp(-1.6 * ds)); clear *= exp(-a); }
      else { float a = 1. - exp(-2.6 * v.g * ds); glow += clear * (c * 1.35 + vec3(.020)) * a; clear *= 1. - a; }
    }
    p += dir * run;
    if (face < side) {
      if (f.y < f.z && dir.y < 0.) { end = below(p, w); break; }
      vec3 m = f.y < f.z ? vec3(0., -1., 0.) : vec3(0., 0., -sign(dir.z)), away = water ? refract(dir, m, 1.33) : dir;
      if (covered && m.y < -.5) { end = tone(probe(p.x, 1. - p.z / slab.y).r) * .8; break; }
      if (away == vec3(0)) { dir = reflect(dir, m); p += dir * 1e-5; continue; }
      end = rear(p, away, dark);
      break;
    }
    int next = r + (dir.x > 0. ? 1 : -1);
    if (next < 0 || next >= count) { end = rear(p, dir, dark); break; }
    float slope = 1. - abs(dir.x);
    if (kinds[next] != kinds[r]) {
      vec3 m = vec3(-sign(dir.x), 0., 0.);
      if (kinds[next] > 2.5) { end = steel(p, m, dir) + tone(probe(p.x, 1. - p.z / slab.y).r) * .2; break; }
      vec3 bent = refract(dir, m, water ? 1.33 : 1. / 1.33);
      if (bent == vec3(0)) { dir = reflect(dir, m); p += dir * 1e-5; continue; }
      glow += clear * (lamps(reflect(dir, m)) * schlick(abs(dir.x), .02) * .5 + vec3(.05, .10, .12) * slope * slope);
      dir = bent;
    } else if (sharp[dir.x > 0. ? next : r] > .5) glow += clear * vec3(.55, .78, 1.) * (.10 + .42 * slope * slope);
    r = next;
  }
  vec3 c = seen + glow + clear * end;
  vec3 e = min(p0, size - p0) + abs(n) * 9.;
  c += vec3(.34, .44, .50) * .5 * smoothstep(1.9, .4, min(e.x, min(e.y, e.z)) / w);
  if (abs(n.x) < .5) for (int i = 1; i < count; i++) if (kinds[i] != kinds[i - 1]) c += vec3(.45, .62, .68) * .7 * smoothstep(1.9, .4, abs(p0.x - cuts[i]) / w);
  return abs(n.x) > .5 ? c : drawn(c, p0.x, w, n.y > .5 ? .42 : .26);
}
// First point of a round bar along the wave.
bool barrel(vec3 o, vec3 d, float r, float x0, float x1, out float t, out vec3 n) {
  vec2 q = o.yz - vec2(axisY(), slab.y * .5);
  float A = dot(d.yz, d.yz), B = dot(q, d.yz), C = dot(q, q) - r * r, h = B * B - A * C;
  t = 1e9; n = vec3(0);
  if (h > 0.) { float s = (-B - sqrt(h)) / A, x = o.x + d.x * s; if (s > 0. && x > x0 && x < x1) { t = s; n = vec3(0., (q + d.yz * s) / r); } }
  float s = ((d.x > 0. ? x0 : x1) - o.x) / d.x;
  vec2 e = q + d.yz * s;
  if (s > 0. && s < t && dot(e, e) < r * r) { t = s; n = vec3(-sign(d.x), 0., 0.); }
  return t < 1e8;
}
vec3 pipe(vec3 o, vec3 d, float t, vec3 n, bool dark) {
  vec3 p = o + d * t, m;
  float w = max(t, distance(eye, p)) * pix, c = -dot(n, d), s;
  vec3 seen = lamps(reflect(d, n)) * schlick(c, .04) * 1.25 + vec3(.16, .24, .26) * pow(1. - clamp(c / max(length(d.yz), .2), 0., 1.), 3.);
  if (!barrel(o, d, slab.z * .84, 0., 1., s, m)) return seen + rear(p, d, dark) * .8;
  vec3 q = o + d * s;
  float face = abs(m.x) > .5 ? 1. : clamp(-dot(m.yz, normalize(d.yz)), 0., 1.);
  vec3 gas = tone(probe(q.x, .5).r) * mix(.22, 1., pow(face, .8));
  return seen + drawn(gas, q.x, w, .5);
}
vec3 scene(vec3 o, vec3 d, bool dark, out float near) {
  float tb = (board.z - o.z) / d.z, t = 1e9, s;
  vec3 n = vec3(0), m;
  int what = 0;
  if (slab.z > 0.) {
    if (barrel(o, d, slab.z, 0., 1., t, n)) what = 1;
    // Flanges at the closed ends and a clamp where the two gases were parted.
    for (int i = 0; i < 3; i++) {
      float at = i == 0 ? -.008 : i == 1 ? 1.008 : middle, half_ = i == 2 ? .0045 : .010;
      if (barrel(o, d, slab.z * (i == 2 ? 1.10 : 1.24), at - half_, at + half_, s, m) && s < t) { t = s; n = m; what = 2; }
    }
  } else {
    vec3 e = -o / d, f = (vec3(1., slab.xy) - o) / d, a = min(e, f), b = max(e, f);
    float t0 = max(a.x, max(a.y, a.z)), t1 = min(b.x, min(b.y, b.z));
    if (t0 < t1 && t0 > 0.) { t = t0; what = 3; n = -sign(d) * step(vec3(t0 - 1e-6), a); }
  }
  near = t;
  if (what == 0) return rear(o, d, dark);
  vec3 c = what == 1 ? pipe(o, d, t, n, dark) : what == 2 ? steel(o + d * t, n, d) : block(o, d, t, n, dark);
  // From behind, the graph stands in front of the thing.
  if (tb > 0. && tb < t) c = over(graph(o + d * tb, max(tb, distance(eye, o + d * tb)) * pix), c);
  return c;
}
void main() {
  vec4 a = back * vec4(uv * 2. - 1. + shift, -1., 1.), b = back * vec4(uv * 2. - 1. + shift, 1., 1.);
  vec3 o = eye, d = normalize(b.xyz / b.w - a.xyz / a.w);
  float near, skip;
  vec3 c = scene(o, d, false, near);
  float t = d.y < 0. ? -o.y / d.y : 1e9, wallAt = (board.z - o.z) / d.z;
  if (t < near && o.y > 0. && t < 1e8 && !(wallAt > 0. && wallAt < t && o.y + d.y * wallAt < board.y)) {
    vec3 p = o + d * t;
    vec2 q = p.xz - vec2(.5, .5 * slab.y);
    c += scene(p + vec3(0., 1e-4, 0.), reflect(d, vec3(0., 1., 0.)), true, skip) * schlick(-d.y, .05) * exp(-dot(q, q) * .35) * .9;
  }
  color = vec4(c, 1.);
}`,
];
export const fog = [
  screen,
  room +
    cloud.replace(/vec3 decode[^\n]*\n/, '') +
    `uniform mat3 pose; uniform mat4 back; uniform sampler2D lut, depth; uniform float amount, level, twoSided, turn; uniform bool iso, haze;
uniform vec3 eye; uniform vec2 shift; in vec2 uv; out vec4 color;
float hash(vec2 p) { return fract(52.9829189 * fract(dot(p, vec2(.06711056, .00583715)))); }
float unit(float v) { return clamp((v - window.x) / (window.y - window.x), 0., 1.); }
vec3 paint(float t) { return decode(texture(lut, vec2((t * 255. + .5) / 256., .5)).rgb); }
vec3 spot(float z) { vec4 p = back * vec4(uv * 2. - 1. + shift, z * 2. - 1., 1.); return p.xyz / p.w; }
void main() {
  vec3 a = spot(0.), b = spot(texelFetch(depth, ivec2(gl_FragCoord.xy), 0).r), d = b - a;
  vec3 p = (low - a) / d, q = (high - a) / d, mn = min(p, q), mx = max(p, q);
  float s = max(max(mn.x, mn.y), max(mn.z, 0.)), e = min(min(mx.x, mx.y), min(mx.z, 1.));
  if (e <= s) discard;
  const int N = 150;
  float dt = (e - s) / float(N), t = s + dt * fract(hash(gl_FragCoord.xy) + turn), len = length(d) * dt / length(high - low) * 2.;
  vec3 sum = vec3(0); float clear = 1., last = 0.; bool had = false;
  for (int k = 0; k < N && clear > .02; k++, t += dt) {
    vec3 at = a + d * t; vec2 v = probe(at);
    if (duct.z > 0.) { float r = length(at.yz - duct.xy); if (r > duct.z || r < duct.w) v.g = 0.; }
    if (v.g < .5) { had = false; continue; }
    if (iso && had && (last - level) * (v.r - level) < 0.) {
      vec3 h = a + d * (t - dt * (v.r - level) / (v.r - last)), g = 1. / vec3(textureSize(cloud, 0)) * (high - low);
      vec3 n = vec3(probe(h + vec3(g.x, 0, 0)).r - probe(h - vec3(g.x, 0, 0)).r, probe(h + vec3(0, g.y, 0)).r - probe(h - vec3(0, g.y, 0)).r,
        probe(h + vec3(0, 0, g.z)).r - probe(h - vec3(0, 0, g.z)).r) / g;
      n = pose * (length(n) > 0. ? normalize(n) : vec3(0, 1, 0));
      vec3 w = pose * normalize(h - eye);
      if (dot(n, w) > 0.) n = -n;
      float rim = pow(1. + dot(n, w), 2.), o = .34 + .42 * rim;
      vec3 c = paint(unit(level)) * (lamp * .6 * max(dot(n, key), 0.) + .34) + lamps(reflect(w, n)) * schlick(-dot(n, w), .04) * .8;
      sum += clear * o * c; clear *= 1. - o;
    }
    last = v.r; had = true;
    if (haze) {
      float u = unit(v.r), k2 = twoSided > .5 ? abs(u * 2. - 1.) : u, o = 1. - exp(-amount * k2 * k2 * k2 * len * 14.);
      sum += clear * o * paint(u); clear *= 1. - o;
    }
  }
  color = vec4(sum, 1. - clear);
}`,
];

// ---- values over a plane as a solid model ---------------------------------
// Heights and slopes from a cubic spline over the saved points.
export const bed = [
  screen,
  field +
    `uniform vec4 box; uniform float scale; in vec2 uv; out vec4 color;
vec3 row(ivec2 i, vec4 w, vec4 e) {
  vec2 a = tap(i + ivec2(-1, 0)), b = tap(i), c = tap(i + ivec2(1, 0)), d = tap(i + ivec2(2, 0));
  vec4 m = vec4(a.g, b.g, c.g, d.g), v = vec4(a.r, b.r, c.r, d.r) * m;
  return vec3(dot(w, v), dot(w, m), dot(e, v)) + vec3(0);
}
float hold(ivec2 i, vec4 e) { return dot(e, vec4(tap(i + ivec2(-1, 0)).g, tap(i).g, tap(i + ivec2(1, 0)).g, tap(i + ivec2(2, 0)).g)); }
vec4 weigh(float f) { float g = 1. - f; return vec4(g * g * g, 4. - 6. * f * f + 3. * f * f * f, 4. - 6. * g * g + 3. * g * g * g, f * f * f) / 6.; }
vec4 lean(float f) { float g = 1. - f; return vec4(-g * g, 3. * f * f - 4. * f, 1. + 2. * f - 3. * f * f, f * f) / 2.; }
void main() {
  vec2 q = (box.xy + uv * box.zw - frame.xy) * frame.zw, b = floor(q), f = q - b; ivec2 i = ivec2(b);
  vec4 wx = weigh(f.x), wy = weigh(f.y), ex = lean(f.x), ey = lean(f.y);
  vec3 r0 = row(i + ivec2(0, -1), wx, ex), r1 = row(i, wx, ex), r2 = row(i + ivec2(0, 1), wx, ex), r3 = row(i + ivec2(0, 2), wx, ex);
  vec4 values = vec4(r0.x, r1.x, r2.x, r3.x), masks = vec4(r0.y, r1.y, r2.y, r3.y);
  float M = max(dot(wy, masks), 1e-4), v = dot(wy, values) / M;
  float mx = dot(wy, vec4(hold(i + ivec2(0, -1), ex), hold(i, ex), hold(i + ivec2(0, 1), ex), hold(i + ivec2(0, 2), ex)));
  vec2 g = vec2(dot(wy, vec4(r0.z, r1.z, r2.z, r3.z)) - v * mx, dot(ey, values) - v * dot(ey, masks)) / M * frame.zw;
  float s = 1. / max(range.y - range.x, 1e-30), t = (v - range.x) * s;
  color = vec4(clamp(t, 0., 1.), M, g * vec2(1., -1.) * s / scale * step(0., t) * step(t, 1.));
}`,
];
// A front that crosses the grid at an angle comes with small steps, one per
// cell. `weft` finds the direction of equal values around every point and
// `comb` takes the mean along it. A value that is constant along that
// direction stays what it is; only the steps go.
export const weft = [
  screen,
  `uniform sampler2D bed; uniform vec2 cell; in vec2 uv; out vec4 color;
void main() {
  vec3 j = vec3(0);
  for (int k = 0; k < 49; k++) {
    vec2 o = (vec2(k % 7, k / 7) - 3.) * 1.9; vec4 b = textureLod(bed, uv + o * cell, 0.);
    j += vec3(b.z * b.z, b.z * b.w, b.w * b.w) / (1. + length(b.zw)) * min(b.g, 1.) * exp(-.055 * dot(o, o));
  }
  color = vec4(j, 1.);
}`,
];
export const comb = [
  screen,
  `uniform sampler2D bed, weft; uniform vec2 plane; uniform float cell; in vec2 uv; out vec4 color;
vec3 along(vec2 q) {
  vec3 j = textureLod(weft, q, 0.).xyz; float a = .5 * atan(2. * j.y, j.x - j.z), r = length(vec2(j.x - j.z, 2. * j.y));
  return vec3(-sin(a), cos(a), smoothstep(.35, .8, r / max(j.x + j.z, 1e-6)));
}
void main() {
  vec4 b = textureLod(bed, uv, 0.), sum = b; float all = 1.; vec3 first = along(uv);
  for (int way = -1; way < 2; way += 2) {
    vec2 q = uv, was = first.xy * float(way);
    for (int k = 1; k < 13; k++) {
      vec3 v = along(q); if (dot(v.xy, was) < 0.) v.xy = -v.xy;
      was = v.xy; q += v.xy * vec2(1., -1.) * .8 * cell / plane;
      if (min(q.x, q.y) < 0. || max(q.x, q.y) > 1.) break;
      vec4 s = textureLod(bed, q, 0.); float w = first.z * exp(-.02 * float(k * k)) * step(.05, s.g);
      sum += s * w; all += w;
    }
  }
  color = sum / all;
}`,
];
// Distance to the outline of the solids, negative inside them.
export const edge = [
  screen,
  `uniform sampler2D rim; uniform int edges; uniform vec4 box; uniform float scale; in vec2 uv; out vec4 color;
void main() {
  vec2 p = box.xy + uv * box.zw; float d = 1e18; bool within = false;
  for (int i = 0; i < edges; i++) {
    vec4 e = texelFetch(rim, ivec2(i & 511, i >> 9), 0);
    vec2 u = e.zw - e.xy, q = p - e.xy, m = q - u * clamp(dot(q, u) / dot(u, u), 0., 1.);
    d = min(d, dot(m, m));
    if ((e.y > p.y) != (e.w > p.y) && q.x < q.y * u.x / u.y) within = !within;
  }
  color = vec4(sqrt(d) * scale * (within ? -1. : 1.), 0, 0, 1);
}`,
];
// The model stands on the table. Height is the value, and so is the colour of
// the side walls at each height. A flat, open place has the colour of the
// scale; slopes turn brighter or darker with the lamp.
export const relief = [
  screen,
  field +
    room +
    `uniform mat4 back, view; uniform vec3 eye, size; uniform vec2 shift, tiles, rule; uniform vec4 box, ring, origin;
uniform float base, lid, turn, step1, pix; uniform bool solids, squared; uniform sampler2D bed, edge; in vec2 uv; out vec4 color;
vec2 plan(vec3 p) { return vec2(p.x / size.x, 1. - p.z / size.z); }
float body(vec2 q) { return solids ? textureLod(edge, q, 0.).r : 1.; }
float land(vec3 p) {
  float r = ring.z > 0. ? length(p.xz - ring.xy) : 0.;
  return ring.z > 0. ? min(ring.z - r, r - ring.w) : min(min(p.x, size.x - p.x), min(p.z, size.z - p.z));
}
float ground(vec3 p) {
  if (land(p) <= 0.) return -base;
  vec2 q = plan(p);
  return body(q) < 0. ? lid : textureLod(bed, q, 0.).r * size.y;
}
bool full(vec3 p) { return p.y < ground(p); }
// First point of the model along a ray, or -1.
float march(vec3 o, vec3 d, float most) {
  vec3 a = (vec3(0, -base, 0) - o) / d, b = (vec3(size.x, solids ? lid : size.y, size.z) + 1e-5 - o) / d, m = min(a, b), n = max(a, b);
  float t0 = max(max(m.x, max(m.y, m.z)), 0.) + 1e-5, t1 = min(n.x, min(n.y, n.z));
  if (t1 <= t0) return -1.;
  if (full(o + d * t0)) return t0;
  float count = clamp(ceil((t1 - t0) * max(length(d.xz), .1) / step1), 6., most), dt = (t1 - t0) / count, last = t0;
  for (float k = 0.; k <= count; k++) {
    float t = min(t0 + dt * (k + turn), t1);
    if (full(o + d * t)) {
      for (int j = 0; j < 9; j++) { float c = .5 * (last + t); if (full(o + d * c)) t = c; else last = c; }
      return t;
    }
    last = t;
  }
  return -1.;
}
// Part of the key light that arrives at a point.
float sun(vec3 p, float count) {
  float far = ((solids ? lid : size.y) - p.y) / key.y, lit = 1.;
  for (float k = 0.; k < count; k++) {
    float s = (k + .3 + .7 * turn) / count, t = far * s * mix(s, 1., .4) + .002;
    vec3 q = p + key * t;
    lit = min(lit, .5 + .5 * (q.y - ground(q)) / (t * .075 + .0015));
  }
  return smoothstep(0., 1., lit);
}
// Part of the sky that a point sees.
float sky(vec3 p) {
  float sum = 0.;
  for (int i = 0; i < 6; i++) {
    float a = 1.0472 * (float(i) + turn), h = 0.;
    for (int j = 1; j < 4; j++) {
      float r = .021 * float(j * j);
      h = max(h, (ground(p + vec3(cos(a), 0, sin(a)) * r) - p.y) / length(vec2(r, max(0., ground(p + vec3(cos(a), 0, sin(a)) * r) - p.y))));
    }
    sum += 1. - h * h;
  }
  return sum / 6.;
}
float ruled(float x, float w) { return smoothstep(1.25 * w, .35 * w, x); }
vec3 surface(vec3 p, vec3 d, float w, bool fine) {
  vec2 q = plan(p), at = box.xy + q * box.zw; vec4 b = textureLod(bed, q, 0.);
  vec3 n = normalize(vec3(-b.z * size.y, 1., -b.w * size.y));
  vec3 c = decode(tint(b.r));
  if (bands > 0.) {
    float s = max(length(b.zw), 1e-4) * bands, f = abs(fract(b.r * bands - .5) - .5) / s;
    c = mix(c, c * .22, .75 * ruled(f, w) * smoothstep(4. * w, 9. * w, 1. / s));
  }
  if (squared) {
    vec2 g = (at - origin.xy) / tiles, l = abs(fract(g - .5) - .5) * tiles * origin.z;
    c = mix(c, mix(c, vec3(1), .55), .26 * max(ruled(l.x, w), ruled(l.y, w)));
  }
  float lit = fine ? sun(p + n * .003, 26.) : 1., open = fine ? sky(p + n * .002) : 1.;
  vec3 sum = vec3(1.03, 1., .95) * .66 * lit * max(dot(n, key), 0.) / key.y + vec3(.94, 1., 1.10) * .34 * open * (.55 + .45 * n.y);
  // The lamps shine on slopes only, so a flat place keeps the colour of the scale.
  vec3 shine = max(lamps(reflect(d, n)) - lamps(vec3(d.x, -d.y, d.z)), 0.);
  return c * sum + shine * min(schlick(-dot(d, n), .035), .3) * .42 * (.3 + .7 * lit) * open;
}
vec3 wallAt(vec3 p, vec3 d, vec3 n, float w) {
  float high = ground(p - n * .002), t = p.y / size.y;
  vec3 c = p.y < 0. ? vec3(.030, .032, .037) : decode(tint(clamp(t, 0., 1.)));
  float face = .30 + .34 * max(dot(n, normalize(vec3(-.25, .3, 1.))), 0.) + .30 * max(dot(n, key), 0.);
  c *= face * mix(.55, 1., smoothstep(-base, .16, p.y)) * (p.y < 0. ? 1.5 : 1.);
  if (p.y > .5 * w) {
    float l = abs(fract((t - rule.x) / rule.y - .5) - .5) * rule.y * size.y;
    c = mix(c, c * .45, .65 * ruled(l, w));
  }
  c += lamps(reflect(d, n)) * schlick(-dot(d, n), .04) * .22;
  c = mix(c, vec3(.86, .9, .95), .85 * smoothstep(2.1 * w, .7 * w, high - p.y));
  return mix(c, vec3(.45, .48, .52), .5 * ruled(abs(p.y), w));
}
vec3 metal(vec3 p, vec3 d, vec3 n, float w) {
  float lit = sun(p + n * .004, 14.);
  vec3 c = vec3(.27, .28, .30) * (lamp * max(dot(n, key), 0.) * lit * .66 + vec3(.34, .37, .41) * (.55 + .45 * n.y));
  c += lamps(reflect(d, n)) * schlick(-dot(d, n), .06) * .5;
  return n.y > .5 ? mix(c, vec3(.9), .5 * smoothstep(2. * w, .6 * w, -body(plan(p)))) : c;
}
vec3 shown(vec3 p, vec3 d, float w, bool fine) {
  vec3 a = p - d * 4e-4;
  if (land(a) <= 0.) {
    vec3 n;
    if (ring.z > 0.) { vec2 r = a.xz - ring.xy; n = vec3(normalize(r), 0.).xzy * (length(r) > .5 * (ring.z + max(ring.w, 0.)) ? 1. : -1.); }
    else n = a.x <= 0. ? vec3(-1, 0, 0) : a.x >= size.x ? vec3(1, 0, 0) : a.z <= 0. ? vec3(0, 0, -1) : vec3(0, 0, 1);
    vec2 q = plan(p - n * .002);
    return body(q) < 0. ? metal(p, d, n, w) : wallAt(p, d, n, w);
  }
  vec2 q = plan(p - d * vec3(1, 0, 1) * -2e-4);
  if (body(q) < 0.) {
    if (a.y >= lid) return metal(p, d, vec3(0, 1, 0), w);
    vec2 e = 1.5 / vec2(textureSize(edge, 0));
    vec2 g = vec2(body(q + vec2(e.x, 0)) - body(q - vec2(e.x, 0)), body(q + vec2(0, e.y)) - body(q - vec2(0, e.y))) / (e * size.xz);
    return metal(p, d, normalize(vec3(g.x, 0, -g.y) + 1e-6), w);
  }
  return surface(p, d, w, fine);
}
void main() {
  vec4 a = back * vec4(uv * 2. - 1. + shift, -1., 1.), b = back * vec4(uv * 2. - 1. + shift, 1., 1.);
  vec3 o = eye, d = normalize(b.xyz / b.w - a.xyz / a.w), c = wall(d);
  float t = march(o, d, 260.), floor_ = d.y < 0. ? (-base - o.y) / d.y : -1.;
  gl_FragDepth = 1.;
  if (t > 0. && (floor_ < 0. || t < floor_)) {
    vec3 p = o + d * t; vec4 s = view * vec4(p, 1.);
    c = shown(p, d, t * pix, true);
    gl_FragDepth = .5 * s.z / s.w + .5;
  } else if (floor_ > 0.) {
    vec3 p = o + d * floor_; vec4 s = view * vec4(p, 1.);
    vec2 half2 = .5 * size.xz, q = p.xz - half2; float big = length(size), far = dot(q, q) / (big * big), w = floor_ * pix / max(-d.y, .1);
    float lit = sun(p + vec3(0, 1e-4, 0), 40.);
    vec3 e = vec3(.030, .032, .036) * (lamp * key.y * lit * exp(-far * 2.2) + vec3(.10, .12, .15) * exp(-far));
    if (ring.z <= 0.) {
      vec2 gap = max(abs(q) - half2, 0.), near = smoothstep(vec2(.055), vec2(0.), gap);
      e *= .35 + .65 * smoothstep(0., .07, length(gap));
    }
    vec3 r = vec3(d.x, -d.y, d.z) + .012 * vec3(cos(turn * 43.), 0., sin(turn * 43.));
    r = normalize(r);
    float m = march(p + vec3(0, 1e-4, 0), r, 90.);
    vec3 seen = m > 0. ? shown(p + r * m, r, (floor_ + m) * pix, false) : vec3(0);
    c = mix(c, e, exp(-far * .5)) + seen * schlick(-d.y, .05) * exp(-far * .6);
    gl_FragDepth = .5 * s.z / s.w + .5;
  }
  color = vec4(c, 1.);
}`,
];

// ---- the way to the screen ------------------------------------------------
// The mean over all samples so far. Bright points weigh less, so that edges
// against a lamp stay smooth.
export const gather = [
  screen,
  `uniform sampler2D fresh, kept; uniform float share; in vec2 uv; out vec4 color;
void main() {
  vec4 c = texelFetch(fresh, ivec2(gl_FragCoord.xy), 0);
  c.rgb /= 1. + max(c.r, max(c.g, c.b));
  color = share >= 1. ? c : mix(texelFetch(kept, ivec2(gl_FragCoord.xy), 0), c, share);
}`,
];
export const shrink = [
  screen,
  `uniform sampler2D map; uniform bool bright; in vec2 uv; out vec4 color;
vec3 tap(vec2 p) {
  vec4 s = textureLod(map, p, 0.);
  if (!bright) return s.rgb;
  vec3 c = s.rgb / max(1. - max(s.r, max(s.g, s.b)), 1e-3) * s.a;
  float m = max(c.r, max(c.g, c.b));
  return c * smoothstep(1., 2.2, m) * min(1., 6. / max(m, 1e-3));
}
void main() {
  vec2 e = 1. / vec2(textureSize(map, 0));
  vec3 c = tap(uv) * .25 + (tap(uv + e * vec2(1.5, .5)) + tap(uv + e * vec2(-.5, 1.5)) + tap(uv + e * vec2(-1.5, -.5)) + tap(uv + e * vec2(.5, -1.5))) * .1875;
  color = vec4(c, 1.);
}`,
];
export const grow = [
  screen,
  `uniform sampler2D map; uniform float amount; in vec2 uv; out vec4 color;
void main() {
  vec2 e = 1. / vec2(textureSize(map, 0));
  vec3 c = texture(map, uv).rgb * .25;
  for (int k = 0; k < 4; k++) c += texture(map, uv + e * vec2(k < 2 ? -1 : 1, (k & 1) * 2 - 1)).rgb * .125 + texture(map, uv + e * (k < 2 ? vec2(k * 2 - 1, 0) : vec2(0, k * 2 - 5)) * 1.4).rgb * .0625;
  color = vec4(c * amount, 1.);
}`,
];
// Light up to `knee` passes unchanged, so colours that carry values stay
// equal to their scale. Brighter light bends towards white.
export const finish = [
  screen,
  `uniform sampler2D map, glow; uniform sampler2D depth; uniform float bloom, corner, seed, knee; uniform bool deep; in vec2 uv; out vec4 color;
vec3 tone(vec3 c) {
  float m = max(c.r, max(c.g, c.b));
  if (m <= knee) return min(c, 1.);
  float r = 1. - knee, to = 1. - r * r / (m - knee + r);
  return mix(c * to / m, vec3(to), 1. - 1. / (.15 * (m - to) + 1.));
}
float grain(vec2 p) { return fract(52.9829189 * fract(dot(p, vec2(.06711056, .00583715)))); }
void main() {
  vec4 s = texelFetch(map, ivec2(gl_FragCoord.xy), 0);
  vec3 c = s.rgb / max(1. - max(s.r, max(s.g, s.b)), 1e-3);
  c += texture(glow, uv).rgb * bloom;
  vec2 q = uv - .5;
  c *= 1. - corner * smoothstep(.16, .62, dot(q, q));
  c = tone(c);
  c = mix(c * 12.92, 1.055 * pow(c, vec3(1. / 2.4)) - .055, step(.0031308, c));
  color = vec4(c + (grain(gl_FragCoord.xy + seed) - .5) / 255., 1.);
  gl_FragDepth = deep ? texelFetch(depth, ivec2(gl_FragCoord.xy), 0).r : 1.;
}`,
];
