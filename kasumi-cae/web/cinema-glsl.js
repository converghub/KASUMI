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
vec3 decode(vec3 c) { return mix(c / 12.92, pow((c + .055) / 1.055, vec3(2.4)), step(.04045, c)); }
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
// Values up to .8 pass unchanged, so colours that carry values stay equal to
// their scale. Brighter light bends towards white.
export const finish = [
  screen,
  `uniform sampler2D map, glow; uniform float bloom, corner, seed; in vec2 uv; out vec4 color;
vec3 tone(vec3 c) {
  float m = max(c.r, max(c.g, c.b));
  if (m <= .8) return c;
  float to = 1. - .04 / (m - .6);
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
  color = vec4(c + (grain(gl_FragCoord.xy + seed) - .5) / 255., 1.) * s.a;
}`,
];
