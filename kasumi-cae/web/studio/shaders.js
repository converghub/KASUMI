// GLSL sources. Colours leave every shader premultiplied by alpha.
export const field = `
uniform sampler2D field, lut;
uniform vec4 frame;      // origin and inverse spacing of the samples
uniform vec2 cells, range;
uniform float bands;     // number of contour intervals, 0 for none
uniform vec4 disc;       // centre, outer and inner radius of a round duct
vec2 tap(ivec2 p) { return texelFetch(field, clamp(p, ivec2(0), ivec2(cells) - 1), 0).rg; }
vec4 cubic(float t) {
  float s = t * t, c = s * t;
  return .5 * vec4(-c + 2. * s - t, 3. * c - 5. * s + 2., -3. * c + 4. * s + t, c - s);
}
// Interpolates the samples exactly and never leaves their local range.
// Written without indexing by a loop counter: with blending on, one GPU
// compiler returned wrong sums for that form (tests/ui.py compares both).
float value(vec2 p, out float inside) {
  vec2 q = (p - frame.xy) * frame.zw, b = floor(q), f = q - b;
  ivec2 i = ivec2(b);
  vec4 wx = cubic(f.x), wy = cubic(f.y);
  vec2 a = tap(i), c = tap(i + ivec2(1, 0)), d = tap(i + ivec2(0, 1)), e = tap(i + 1);
  vec4 sums = vec4(
    dot(wx, vec4(tap(i + ivec2(-1, -1)).r, tap(i + ivec2(0, -1)).r, tap(i + ivec2(1, -1)).r, tap(i + ivec2(2, -1)).r)),
    dot(wx, vec4(tap(i + ivec2(-1, 0)).r, a.r, c.r, tap(i + ivec2(2, 0)).r)),
    dot(wx, vec4(tap(i + ivec2(-1, 1)).r, d.r, e.r, tap(i + ivec2(2, 1)).r)),
    dot(wx, vec4(tap(i + ivec2(-1, 2)).r, tap(i + ivec2(0, 2)).r, tap(i + ivec2(1, 2)).r, tap(i + 2).r)));
  inside = mix(mix(a.g, c.g, f.x), mix(d.g, e.g, f.x), f.y);
  return clamp(dot(wy, sums), min(min(a.r, c.r), min(d.r, e.r)), max(max(a.r, c.r), max(d.r, e.r)));
}
float unit(float v) { return range.y > range.x ? clamp((v - range.x) / (range.y - range.x), 0., 1.) : .5; }
vec3 tint(float t) { return texture(lut, vec2((t * 255. + .5) / 256., .5)).rgb; }
float bandLine(float t) {
  if (bands < 1.) return 0.;
  float c = t * bands, w = fwidth(c);
  float d = abs(fract(c - .5) - .5) / max(w, 1e-6);
  return (1. - smoothstep(.35, 1.25, d)) * (1. - smoothstep(.25, .6, w));
}
float round2(vec2 p) {
  if (disc.z <= 0.) return 1.;
  float r = length(p - disc.xy), e = fwidth(r);
  return smoothstep(disc.z + .5 * e, disc.z - .5 * e, r) * smoothstep(disc.w - .5 * e, disc.w + .5 * e, r);
}
`;

export const flat = [
  `uniform mat4 view; uniform vec4 box; out vec2 at;
void main() {
  at = box.xy + vec2(gl_VertexID & 1, gl_VertexID >> 1) * box.zw;
  gl_Position = view * vec4(at, 0., 1.);
}`,
  field +
    `uniform float dim; in vec2 at; out vec4 color;
// Fine streaks along the flow: random dots, averaged along the path of the
// gas. The mean slides with it, and the streaks are longer where it is fast.
uniform sampler2D wind, dots; uniform bool silk; uniform float reach, phase, dotSize; uniform int fine;
float streaks(vec2 p) {
  float sum = 0., all = 0.;
  for (int way = -1; way < 2; way += 2) {
    vec2 q = p;
    for (int k = way > 0 ? 0 : 1; k < fine; k++) {
      float s = float(k * way) / float(fine), w = (1. - s * s) * (1. - s * s) * (.5 + .5 * cos(6.2832 * (2. * s - phase)));
      sum += w * texture(dots, q / dotSize).r; all += w;
      vec2 a = texture(wind, ((q - frame.xy) * frame.zw + .5) / cells).rg;
      vec2 b = texture(wind, ((q + a * float(way) * reach * .5 - frame.xy) * frame.zw + .5) / cells).rg;
      q += b * float(way) * reach;
    }
  }
  return sum / max(all, 1e-4) - .5;
}
void main() {
  float inside; float v = value(at, inside);
  if (inside < .5) discard;
  float t = unit(v), l = bandLine(t);
  vec3 c = tint(t);
  if (silk) {
    float pace = length(texture(wind, ((at - frame.xy) * frame.zw + .5) / cells).rg);
    c *= 1. + clamp(1.35 * streaks(at), -.24, .24) * smoothstep(.0, .12, pace);
  }
  c = mix(c, dot(c, vec3(.3, .6, .1)) > .42 ? c * .45 : c * 1.2 + .22, .62 * l);
  float a = round2(at);
  color = vec4(c * dim, 1.) * a;
}`,
];

// Screen-space derivatives exist only in fragment shaders.
export const plain = field.replace('fwidth(c)', '1.').replace('fwidth(r)', '1.');
export const comet = [
  `uniform sampler2D trail; uniform mat4 view; uniform vec2 screen;
uniform int tail, head; uniform float width, top;
layout(location = 0) in float fade;
out float side, along, pace, strength;
vec4 past(int k) { return texelFetch(trail, ivec2((head - clamp(k, 0, tail - 1) + tail) % tail, gl_InstanceID), 0); }
vec2 px(vec4 c) { return c.xy / c.w * screen * .5; }
void main() {
  int k = gl_VertexID / 2;
  side = float(gl_VertexID % 2) * 2. - 1.;
  vec4 a = past(k), c = view * vec4(a.xyz, 1.);
  vec2 d = px(view * vec4(past(k - 1).xyz, 1.)) - px(view * vec4(past(k + 1).xyz, 1.));
  d = length(d) > .01 ? normalize(d) : vec2(1, 0);
  along = 1. - float(k) / float(tail - 1);
  float w = width * mix(.45, 1., along) * .5 + 1.;
  vec2 push = vec2(-d.y, d.x) * side * w;
  if (k == 0) push += d * w * .6;
  if (k == tail - 1) push -= d * w * .6;
  c.xy += push * 2. / screen * c.w;
  c.z -= 1e-4 * c.w;
  float run = length(px(view * vec4(past(0).xyz, 1.)) - px(view * vec4(past(tail - 1).xyz, 1.)));
  // Nearly still particles would read as noise: keep them faint.
  side *= w; pace = clamp(past(0).w / top, 0., 1.); strength = fade * mix(.12, 1., smoothstep(2., 26., run));
  gl_Position = c;
}`,
  `uniform float width, alpha; uniform sampler2D lut; uniform bool tinted;
in float side, along, pace, strength; out vec4 color;
void main() {
  float r = width * mix(.45, 1., along) * .5;
  float core = 1. - smoothstep(r - .5, r + .5, abs(side));
  float halo = (1. - smoothstep(r - .2, r + 1.2, abs(side))) * .42;
  float a = strength * alpha * pow(along, 1.4);
  vec3 c = tinted ? mix(texture(lut, vec2(pace, .5)).rgb, vec3(1), .3) : vec3(1);
  color = vec4(c * core, core + halo * (1. - core)) * a;
}`,
];

// Lines that the gas carries. Each row of the texture is one line at one time.
export const net = [
  `uniform sampler2D paths, bed; uniform mat4 view; uniform vec4 box; uniform vec2 screen; uniform int points, rowA, rowB;
uniform float blend, width; uniform bool raised; out float side; out vec2 spot;
vec2 one(int k) {
  ivec2 at = ivec2(clamp(k, 0, points - 1), gl_InstanceID);
  return mix(texelFetch(paths, at + ivec2(0, rowA), 0).rg, texelFetch(paths, at + ivec2(0, rowB), 0).rg, blend);
}
vec4 place(vec2 p) { return view * vec4(p, raised ? textureLod(bed, clamp((p - box.xy) / box.zw, 0., 1.), 0.).r + .004 : 0., 1.); }
void main() {
  int k = gl_VertexID / 2; vec2 p = one(k);
  vec4 a = place(one(k - 1)), b = place(one(k + 1)), c = place(p);
  vec2 d = (b.xy / b.w - a.xy / a.w) * screen;
  d = length(d) > 1e-6 ? normalize(d) : vec2(1, 0);
  float w = width * .5 + 1.;
  side = (float(gl_VertexID % 2) * 2. - 1.) * w; spot = (p - box.xy) / box.zw;
  c.xy += vec2(-d.y, d.x) * side * 2. / screen * c.w;
  c.z -= 1.2e-4 * c.w;
  gl_Position = c;
}`,
  `uniform float width, alpha; in float side; in vec2 spot; out vec4 color;
void main() {
  if (min(spot.x, spot.y) < 0. || max(spot.x, spot.y) > 1.) discard;
  color = vec4((1. - smoothstep(width * .5 - .5, width * .5 + .5, abs(side))) * alpha);
}`,
];

export const ribbon = [
  `uniform mat4 view; uniform vec2 screen; uniform vec3 eye; uniform float width; uniform bool tube;
layout(location = 0) in vec3 at; layout(location = 1) in vec3 dir; layout(location = 2) in vec4 data;
out float side, time, pace, ends; out vec3 normal, across, spot;
void main() {
  side = data.x; time = data.y; pace = data.z; ends = data.w; spot = at;
  if (tube) {
    vec3 w = normalize(eye - at);
    across = normalize(cross(dir, w)); normal = normalize(cross(across, dir));
    gl_Position = view * vec4(at + across * side * width, 1.);
    return;
  }
  vec4 a = view * vec4(at, 1.), b = view * vec4(at + dir * 1e-3, 1.);
  vec2 d = (b.xy / b.w - a.xy / a.w) * screen;
  d = length(d) > 1e-9 ? normalize(d) : vec2(1, 0);
  float w = width * .5 + 1.;
  a.xy += vec2(-d.y, d.x) * side * w * 2. / screen * a.w;
  a.z -= 6e-5 * a.w;
  side *= w; normal = vec3(0); across = vec3(0);
  gl_Position = a;
}`,
  `uniform float width, clock, period, rest, alpha; uniform bool tube, tinted; uniform vec3 paint, light;
uniform sampler2D lut; in float side, time, pace, ends; in vec3 normal, across; out vec4 color;
void main() {
  vec3 c = tinted ? texture(lut, vec2(clamp(pace, .002, .998), .5)).rgb : paint;
  float beat = period > 0. ? pow(fract(time / period - clock), 5.) : 0.;
  if (tube) {
    float s = clamp(side, -1., 1.);
    vec3 n = normalize(across * s + normal * sqrt(max(0., 1. - s * s)));
    float d = max(dot(n, light), 0.);
    c = c * (.38 + .7 * d) + vec3(.22) * pow(max(dot(n, normalize(light + normal)), 0.), 24.);
    c = mix(c, vec3(1), .55 * beat);
    if (ends < .02) discard;
    color = vec4(c, 1.);
    return;
  }
  float cover = 1. - smoothstep(width * .5 - .5, width * .5 + .5, abs(side));
  float a = cover * alpha * mix(rest, 1., beat) * smoothstep(0., .12, ends);
  color = vec4(mix(c, vec3(1), .4 * beat), 1.) * a;
}`,
];

const cloud = `
uniform sampler3D cloud; uniform vec3 low, high; uniform vec2 window;
// Red holds value × mask and green the mask, so walls do not bleed.
vec2 probe(vec3 p) {
  vec3 n = vec3(textureSize(cloud, 0));
  vec2 s = texture(cloud, ((p - low) / (high - low) * (n - 1.) + .5) / n).rg;
  return vec2(s.g > 0. ? s.r / s.g : 0., s.g);
}`;

export const slice = [
  `uniform mat4 view; uniform vec3 corner, right, up; out vec3 at;
void main() {
  at = corner + right * float(gl_VertexID & 1) + up * float(gl_VertexID >> 1);
  gl_Position = view * vec4(at, 1.);
}`,
  cloud +
    `uniform sampler2D lut; uniform float bands, alpha, shade; uniform vec4 duct; in vec3 at; out vec4 color;
void main() {
  vec2 s = probe(at);
  if (s.g < .34) discard;
  if (duct.z > 0.) { float r = length(at.yz - duct.xy); if (r > duct.z || r < duct.w) discard; }
  float t = clamp((s.r - window.x) / (window.y - window.x), 0., 1.);
  vec3 c = texture(lut, vec2((t * 255. + .5) / 256., .5)).rgb;
  if (bands > 0.) {
    float q = t * bands, w = fwidth(q), d = abs(fract(q - .5) - .5) / max(w, 1e-6);
    c = mix(c, c * .5, .55 * (1. - smoothstep(.35, 1.25, d)));
  }
  color = vec4(c * shade, 1.) * alpha;
}`,
];

const screen = `out vec2 uv;
void main() { uv = vec2((gl_VertexID << 1) & 2, gl_VertexID & 2); gl_Position = vec4(uv * 2. - 1., 0., 1.); }`;

export const haze = [
  screen,
  cloud +
    `uniform mat4 back; uniform sampler2D lut, depth; uniform float amount, level, twoSided; uniform bool iso, fog;
uniform vec3 eye, light, stretch; uniform vec4 duct; in vec2 uv; out vec4 color;
vec3 spot(float z) { vec4 p = back * vec4(uv * 2. - 1., z * 2. - 1., 1.); return p.xyz / p.w; }
float noise(vec2 p) { return fract(52.9829189 * fract(dot(p, vec2(.06711056, .00583715)))); }
float unit(float v) { return clamp((v - window.x) / (window.y - window.x), 0., 1.); }
vec3 paint(float t) { return texture(lut, vec2((t * 255. + .5) / 256., .5)).rgb; }
void main() {
  vec3 a = spot(0.), b = spot(texture(depth, uv).r), d = b - a;
  vec3 p = (low - a) / d, q = (high - a) / d;
  vec3 mn = min(p, q), mx = max(p, q);
  float s = max(max(mn.x, mn.y), max(mn.z, 0.)), e = min(min(mx.x, mx.y), min(mx.z, 1.));
  if (e <= s) discard;
  const int N = 150;
  float dt = (e - s) / float(N), t = s + dt * noise(gl_FragCoord.xy);
  float len = length(d * dt * stretch);
  vec3 sum = vec3(0); float clear = 1., last = 0.; bool had = false;
  for (int k = 0; k < N && clear > .02; k++, t += dt) {
    vec3 at = a + d * t;
    vec2 v = probe(at);
    if (duct.z > 0.) { float r = length(at.yz - duct.xy); if (r > duct.z || r < duct.w) v.g = 0.; }
    if (v.g < .5) { had = false; continue; }
    if (iso && had && (last - level) * (v.r - level) < 0.) {
      float x = t - dt * (v.r - level) / (v.r - last);
      vec3 h = a + d * x, g = 1. / vec3(textureSize(cloud, 0)) * (high - low);
      vec3 n = vec3(probe(h + vec3(g.x, 0, 0)).r - probe(h - vec3(g.x, 0, 0)).r,
        probe(h + vec3(0, g.y, 0)).r - probe(h - vec3(0, g.y, 0)).r,
        probe(h + vec3(0, 0, g.z)).r - probe(h - vec3(0, 0, g.z)).r) / g / stretch;
      n = length(n) > 0. ? normalize(n) : vec3(0, 1, 0);
      vec3 w = normalize((eye - h) * stretch);
      if (dot(n, w) < 0.) n = -n;
      float rim = pow(1. - max(dot(n, w), 0.), 2.);
      vec3 c = paint(unit(level)) * (.35 + .75 * max(dot(n, light), 0.)) + .3 * pow(max(dot(n, normalize(w + light)), 0.), 40.) + .25 * rim;
      float o = .36 + .4 * rim;
      sum += clear * o * c; clear *= 1. - o;
    }
    last = v.r; had = true;
    if (fog) {
      float u = unit(v.r), k2 = twoSided > .5 ? abs(u * 2. - 1.) : u;
      float o = 1. - exp(-amount * k2 * k2 * k2 * len * 14.);
      sum += clear * o * paint(u); clear *= 1. - o;
    }
  }
  color = vec4(sum, 1. - clear);
}`,
];

export const depthOnly = [
  `uniform mat4 view; layout(location = 0) in vec3 at; void main() { gl_Position = view * vec4(at, 1.); }`,
  `out vec4 color; void main() { color = vec4(0); }`,
];
