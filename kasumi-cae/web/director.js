// A guided look at one result: a few slow moves of the camera with a sentence
// each. A number in a sentence comes from the report. A sentence that the
// result does not bear out is left out.
import { clamp, fmt } from './util.js';
import { bodyNames, celsius, headline, length, pace, plain, si, weight } from './guide.js';

const still = matchMedia('(prefers-reduced-motion: reduce)');
const metrics = (data) => Object.fromEntries(data.metrics.map((m) => [m[0], m[3]]));
const middle = (a, b, k = 0.5) => a.map((v, i) => v + k * (b[i] - v));
const extent = (points) =>
  [Math.min, Math.max].map((pick) => [0, 1, 2].map((i) => pick(...points.map((p) => p[i]))));

// Where the flow is fastest, if that is beside the body.
function quickest(space, [a, b]) {
  const { axes, channels, n } = space.grid,
    size = b[1] - a[1];
  let top = 0,
    at = null;
  for (let j = 0; j < n[1]; j++)
    for (let i = 0; i < n[0]; i++) {
      const s = i + n[0] * j,
        v = Math.hypot(channels[0][s], channels[1][s]);
      if (v > top) [top, at] = [v, [axes[0][i], axes[1][j], space.hi[2]]];
    }
  return at && at[0] > a[0] - size && at[0] < b[0] + size ? { at, top } : null;
}
// The front of the body, if the pressure is highest there.
function stem(body, [a, b]) {
  let best = -1;
  body.pressure.forEach((v, i) => {
    if (v > -1e29 && (best < 0 || v > body.pressure[best])) best = i;
  });
  const at = Array.from(body.xyz.slice(3 * best, 3 * best + 3));
  return best >= 0 && at[0] < a[0] + 0.25 * (b[0] - a[0]) ? at : null;
}
const corners = ({ xyz }) => extent(Array.from({ length: xyz.length / 3 }, (_, i) => xyz.slice(3 * i, 3 * i + 3)));

// ---- the scenes -----------------------------------------------------------
function around({ stage, source, data }, m) {
  const { space } = stage,
    { p } = source,
    heat = source.model === 'thermal',
    name = bodyNames[p.shape] || '物体',
    ends = corners(space.body),
    list = [
      {
        words: heat ? '白い筋は流した煙、奥の色は温度です' : pace(p.speed) + ' の流れに、白い煙を流しました',
        cam: { yaw: -0.98, pitch: 0.13, zoom: 1.08 },
        hold: 5,
        smoke: true,
      },
    ];
  if (heat) {
    const warm = m.heat >= 0;
    list.push({
      words: '触れた流れが' + (warm ? '温まり、暖かい' : '冷え、冷たい') + '帯になって後ろへのびます',
      cam: { yaw: -0.2, pitch: 0.16, zoom: 1.7 },
      near: [ends[1][0], (ends[0][1] + ends[1][1]) / 2, space.hi[2]],
    });
  } else if (data.dim === 2) {
    const fast = quickest(space, ends);
    if (fast)
      list.push({
        words: name + 'をよける所で速くなり、いちばん速い所は ' + pace(fast.top) + ' です',
        cam: { yaw: -0.3, pitch: 0.24, zoom: 1.75 },
        near: middle(fast.at, middle(...ends), 0.35),
      });
  } else {
    const at = stem(space.body, ends);
    if (at)
      list.push({
        words: '正面で流れがせき止められ、表面の圧力がいちばん高くなります',
        cam: { yaw: -1.02, pitch: 0.2, zoom: 1.9 },
        near: middle(at, middle(...ends), 0.4),
      });
  }
  if (space.eddies?.upright.length) {
    // The eddies of a plate lie under it. Seen along the plate, nothing
    // stands in front of them.
    const low = data.dim === 2 && p.shape !== 'circle';
    list.push({
      words: 'すぐ後ろには、流れが輪になって回り続ける所があります',
      cam: { yaw: low ? -0.04 : data.dim === 2 ? 0.12 : 0.34, pitch: low ? 0.01 : 0.17, zoom: low ? 2.4 : 2 },
      near: () => stage.eddyCore(),
    });
  }
  return list;
}
function through({ stage, source, data }, m) {
  const { space } = stage,
    { p } = source,
    heat = source.model === 'thermal',
    ends = [space.lo, space.hi],
    gap = p.shape === 'annular' ? 'すき間の真ん中' : '真ん中',
    list = [];
  if (stage.layers.smoke)
    list.push(
      {
        words: '白い層は、同じ時に入れた染料です',
        cam: { yaw: -0.86, pitch: 0.24, zoom: 1.12 },
        hold: 5,
        smoke: true,
      },
      {
        words: '壁ぎわは遅く、' + gap + 'ほど先へ進みます',
        cam: { yaw: -0.62, pitch: 0.12, zoom: 1.6 },
        near: middle(...ends, 0.4),
      },
    );
  if (!stage.layers.smoke)
    list.push({
      words: '流体は ' + fmt(celsius(p.Tin), 4) + ' ℃ で左から入ります。色は温度です',
      cam: { yaw: -0.9, pitch: 0.24, zoom: 1.2 },
    });
  if (heat)
    list.push({
      words:
        p.heating === 'developed'
          ? 'こすれで出た熱は壁から逃げ、壁から離れた所に熱が残ります'
          : m.heat >= 0
            ? '壁の熱が、奥へ進むほど流れの中まで届きます'
            : '壁へ熱が逃げ、奥へ進むほど冷えていきます',
      cam: { yaw: 0.24, pitch: 0.14, zoom: 1.35 },
      near: middle(...ends, 0.62),
    });
  if (!stage.layers.smoke && p.heating !== 'developed')
    list.push({
      words: '入った流体は、出口までに混ぜた平均で ' + plain(Math.abs(m.tout - p.Tin), 2) + ' ℃ ' + (m.tout > p.Tin ? '温まります' : '冷えます'),
      cam: { yaw: -0.5, pitch: 0.2, zoom: 1.5 },
      near: middle(...ends, 0.8),
    });
  if (data.dim === 2) for (const s of list) s.cam.pitch += 0.06;
  return list;
}
function wedge({ stage, source }, m) {
  const { space } = stage,
    { front } = space,
    at = middle(front[0], front.at(-1), 0.55);
  return [
    {
      words: '音速の ' + fmt(source.p.mach, 3) + ' 倍の流れが、左から来ます',
      cam: { yaw: -0.92, pitch: 0.14, zoom: 1.1 },
      hold: 4.5,
      smoke: true,
    },
    {
      words: '斜めの光る面が衝撃波。ここを通った瞬間に、圧力が ' + fmt(m.wall_ratio, 3) + ' 倍になります',
      cam: { yaw: -0.26, pitch: 0.2, zoom: 1.7 },
      near: [at[0], at[1], space.hi[2]],
      hold: 6,
    },
    {
      words: '流れは向きを変え、くさびの面に沿って進みます',
      cam: { yaw: 0.42, pitch: 0.24, zoom: 1.5 },
      near: [at[0] + 0.12 * (space.hi[0] - space.lo[0]), at[1], space.hi[2]],
    },
  ];
}
function water({ stage, source }, m) {
  const { p } = source,
    [L, H] = stage.tank.box,
    yaw = stage.tank.yaw ?? -0.62,
    late = m.peak_time > 0.995 * p.duration,
    round = p.mode === 'cylinder',
    peak = clamp(m.peak_time / p.duration, 0, 1),
    first = {
      column: '支えのなくなった水の柱が、崩れて広がります',
      gate: 'せき止めていた板がなくなり、水が乾いた床へ流れ出します',
      wave: '片側へ寄せた水が、行ったり来たりし始めます',
      cylinder: '隅に立てた水の柱が、扇の形に広がります',
      still: '水は動きません。それでも深さの分だけ、壁を押します',
    }[p.mode];
  if (p.mode === 'still')
    return [
      { words: first, cam: { yaw: -0.8, pitch: 0.16, zoom: 1.15 }, time: [0, 0.5] },
      {
        words: '深い所ほど、強く押します',
        cam: { yaw: -0.3, pitch: 0.06, zoom: 1.7 },
        near: [L, 0.35 * H, 0.5 * L],
        time: [0.5, 1],
      },
    ];
  const split = late ? 0.55 : clamp(0.62 * peak, 0.18, 0.7),
    list = [
      {
        words: first,
        cam: { yaw: yaw - 0.3, pitch: round ? 0.34 : 0.2, zoom: round ? 1.4 : 1.22 },
        near: round && [0.26 * L, 0.12 * H, 0.26 * L],
        time: [0, split],
        hold: 5.5,
      },
      {
        words:
          (late ? '計算の終わりに' : fmt(m.peak_time, 3) + ' 秒後') + '、' + (round ? '矢印' : '右') + 'の壁を押す力が最大の ' + si(m.wall_peak, 'N') + ' になります',
        cam: { yaw: yaw + 0.42, pitch: 0.13, zoom: 1.55 },
        near: [0.86 * L, 0.3 * H, 0.5 * L],
        time: [split, late ? 1 : Math.min(1, peak + 0.02)],
        hold: 6,
      },
    ];
  if (p.count && !late && peak < 0.9)
    list.push({
      words: '浮かぶ物は、波に押されて流されていきます',
      cam: { yaw: yaw + 0.1, pitch: 0.34, zoom: 1.8 },
      near: () => {
        const { place, count } = stage.moment();
        return count ? [0, 1, 2].map((c) => [...Array(count)].reduce((sum, _, i) => sum + place[3 * i + c], 0) / count) : null;
      },
      time: [Math.min(1, peak + 0.02), 1],
    });
  return list;
}
function tube({ stage, source }, m) {
  const { lane } = stage,
    { film, board } = lane,
    ratio = 1 / source.p.ratio_p,
    // The front leads from the middle to where it is at the end.
    ahead = () => {
      const names = film.fronts(lane.now),
        x = names.length ? names.at(-1).x : (film.lo + film.hi) / 2;
      return [0.5 * (x - film.lo) / (film.hi - film.lo) + 0.25, 0.5 * board[1], 0];
    };
  return [
    {
      words: '仕切りの左の気体は、右の ' + fmt(ratio, 3) + ' 倍の圧力です',
      cam: { yaw: -0.5, pitch: 0.2, zoom: 1.12 },
      time: [0, 0.02],
      hold: 4.5,
    },
    {
      words: '仕切りが破れると、衝撃波が秒速 ' + plain(m.shock_speed, 3) + ' m で右へ走ります',
      cam: { yaw: -0.3, pitch: 0.18, zoom: 1.34 },
      near: ahead,
      time: [0.02, 0.62],
      hold: 6.5,
    },
    {
      words: '白い輪は気体と一緒に動く目印。詰まった所ほど、押し縮められています',
      cam: { yaw: 0.16, pitch: 0.36, zoom: 1.5 },
      near: [0.6, 0.3 * board[1], 0],
      time: [0.62, 1],
      hold: 5.5,
    },
  ];
}
function impact({ stage }) {
  const { film, slab, board } = stage.lane,
    { rows } = film,
    span = rows.at(-1).time - rows[0].time,
    share = (stage_) => (rows.find((r) => r.stage === stage_).time - rows[0].time) / span,
    [hit, out] = [share(1), share(2)],
    front = (last) => () => {
      const list = film.fronts(stage.lane.now);
      const x = list.length ? (last ? list.at(-1) : list[0]).x : 0;
      return [0.6 * (x - film.lo) / (film.hi - film.lo) + 0.2, 0.42 * board[1], slab[1] / 2];
    };
  return [
    {
      words: '左から、気体・液体・固体の層です。衝撃波が左から来ます',
      cam: { yaw: -0.6, pitch: 0.3, zoom: 1.12 },
      time: [0, hit],
      hold: 5,
    },
    {
      words: '衝撃波が液体へ入りました。光る面が、波のいる所です',
      cam: { yaw: -0.24, pitch: 0.26, zoom: 1.36 },
      near: front(true),
      time: [hit, out],
      hold: 6,
    },
    {
      words: '波は固体へ抜けます。白い線が詰まった所ほど、押し縮められています',
      cam: { yaw: 0.22, pitch: 0.46, zoom: 1.3 },
      near: front(true),
      time: [out, 1],
      hold: 6,
    },
  ];
}
function curved({ stage }) {
  const { film, slab, board, long } = stage.stack,
    curve = (film.layers[0][1] - film.lo) / long;
  return [
    {
      words: '左から、液体・気体・液体・固体。左の境目は曲がっています',
      cam: { yaw: -0.86, pitch: 0.24, zoom: 1.35 },
      near: [curve, 0.5 * slab[0], slab[1] / 2],
      time: [0, 0.2],
      hold: 5,
    },
    {
      words: '光る面が衝撃波です。4つの層を、同時に横切っていきます',
      cam: { yaw: -0.36, pitch: 0.5, zoom: 1.5 },
      time: [0.2, 0.75],
      hold: 6.5,
    },
    {
      words: '奥のグラフの2本の線は、波が通る前と、通った後の値です',
      cam: { yaw: -0.16, pitch: 0.16, zoom: 1.6 },
      near: [0.5, 0.62 * board[1], board[2]],
      time: [0.75, 1],
      hold: 5.5,
    },
  ];
}
function vortex({ stage, source }, m) {
  const { film } = stage.reel,
    { p } = source,
    [t0, t1] = [film.time[0], film.time.at(-1)],
    front = 0.5 * p.length,
    // The moment at which the vortex reaches the front.
    meet = clamp(((film.time.find((t) => film.core(t)[0] >= front) ?? (t0 + t1) / 2) - t0) / (t1 - t0), 0.15, 0.85),
    core = () => [...film.core(stage.reel.now), 0.5];
  return [
    {
      words: '高さと色は圧力です。段になった所に、衝撃波が立っています',
      cam: { yaw: -0.72, pitch: 0.4, zoom: 1.15 },
      time: [0, 0.6 * meet],
      hold: 5,
    },
    {
      words: '流されてきた渦が衝撃波にぶつかり、波の面がゆがみます',
      cam: { yaw: -0.3, pitch: 0.46, zoom: 1.75 },
      near: core,
      time: [0.6 * meet, meet + 0.4 * (1 - meet)],
      hold: 7,
    },
    {
      words: '渦が抜けた後も、まわりの圧力は揺れ続けます',
      cam: { yaw: 0.2, pitch: 0.6, zoom: 1.4 },
      near: core,
      time: [meet + 0.4 * (1 - meet), 1],
      hold: 5.5,
    },
  ];
}

export function shots(viewer) {
  const { stage, source, data, row } = viewer,
    m = metrics(data),
    { mode, space } = stage;
  const make =
    mode === 'tank'
      ? water
      : mode === 'lane'
        ? stage.lane.film.solid
          ? impact
          : tube
        : mode === 'stack'
          ? curved
          : mode === 'relief' && stage.reel
            ? vortex
            : mode === 'space'
              ? space.front
                ? wedge
                : space.body && !space.duct
                  ? around
                  : through
              : null;
  if (!make) return [];
  const words = headline(row, data),
    list = make(viewer, m);
  // The answer closes the tour. If a sentence said it already, say what it
  // amounts to.
  const said =
    source.model === 'water' && source.p.mode !== 'still'
      ? 'その力は、' + weight(m.wall_peak) + 'と同じです'
      : make === tube
        ? '波が通った後の気体は、秒速 ' + plain(m.u2, 3) + ' m で動きます'
        : make === wedge
          ? '通った後の気体は、' + fmt(celsius(source.p.T0), 3) + ' ℃ から ' + fmt(celsius(m.T2), 3) + ' ℃ まで熱くなります'
          : words.title;
  return [...list, { words: said, cam: { zoom: 1 }, hold: 5, last: true }];
}

// ---- the camera -----------------------------------------------------------
const KEYS = ['yaw', 'pitch', 'zoom', 'px', 'py'];
const QUICK = 1.9; // of the spring that carries the camera, per second

export class Director {
  constructor(viewer, list, done) {
    const { stage } = viewer;
    Object.assign(this, { viewer, stage, list, done, k: -1, t: 0, seconds: 0 });
    this.home = { ...stage.goal };
    this.speed = Object.fromEntries(KEYS.map((k) => [k, 0]));
    const { reel } = stage;
    if (reel) {
      this.kept = { rate: reel.rate, loop: reel.loop };
      this.span = [reel.time[0], reel.time.at(-1) - reel.time[0]];
      reel.loop = false;
    }
    this.next();
  }
  get length() {
    return this.list.reduce((sum, s) => sum + (s.hold || 5), 0);
  }
  next() {
    const shot = this.list[++this.k];
    this.t = 0;
    if (!shot) return this.stop();
    const { stage } = this,
      { reel } = stage;
    if (shot.smoke && stage.space) stage.space.born = null;
    if (!reel) return;
    const [start, span] = this.span,
      [a, b] = shot.time || [1, 1];
    if (this.k === 0) reel.now = start + a * span;
    this.until = start + b * span;
    reel.rate = Math.max(1e-30, (this.until - reel.now) / ((shot.hold || 5) - 0.4));
    reel.playing = this.until > reel.now;
  }
  // One picture later. The camera follows its goal like a weight on a spring,
  // so that it starts and stops softly.
  step(dt) {
    const { stage, speed } = this,
      shot = this.list[this.k],
      { reel, cam } = stage;
    this.t += dt;
    this.seconds += dt;
    if (reel?.playing && reel.now >= this.until) reel.playing = false;
    const goal = { ...this.home, ...shot.cam, px: 0, py: 0 };
    goal.yaw += shot.last ? 0 : 0.028 * this.t;
    const near = typeof shot.near === 'function' ? shot.near() : shot.near;
    if (near && near.every(Number.isFinite)) Object.assign(goal, stage.aim(near, cam));
    if (stage.mode === 'lane' || stage.mode === 'stack') stage.within(goal);
    for (const k of KEYS) {
      if (still.matches) cam[k] = goal[k];
      else {
        speed[k] += dt * (QUICK * QUICK * (goal[k] - cam[k]) - 2 * QUICK * speed[k]);
        cam[k] += dt * speed[k];
      }
    }
    Object.assign(stage.goal, cam);
    const late = reel?.playing && this.t < (shot.hold || 5) + 4;
    if (this.t >= (shot.hold || 5) && !late) this.next();
  }
  // stay: leave the camera where it is, for a hand that takes over.
  stop(stay = false) {
    if (this.over) return;
    this.over = true;
    const { reel, goal } = this.stage;
    if (reel && this.kept) Object.assign(reel, this.kept, { rest: 0 });
    if (!stay) Object.assign(goal, this.home);
    this.done();
  }
  // The sentence of this shot, over a darker foot of the picture.
  subtitle(c, w, h) {
    const shot = this.list[this.k];
    if (!shot) return;
    const hold = shot.hold || 5,
      soft = (x) => x * x * (3 - 2 * x),
      seen = soft(clamp((this.t - 0.35) / 0.6, 0, 1)) * (shot.last ? 1 : soft(clamp((hold - this.t) / 0.4, 0, 1)));
    c.save();
    const shade = c.createLinearGradient(0, h - 190, 0, h);
    shade.addColorStop(0, 'rgba(8,8,10,0)');
    shade.addColorStop(0.55, 'rgba(8,8,10,.62)');
    shade.addColorStop(1, 'rgba(8,8,10,.86)');
    c.fillStyle = shade;
    c.fillRect(0, h - 190, w, 190);
    const size = w > 900 ? 25 : w > 560 ? 21 : 18,
      room = Math.min(w - 40, 980);
    c.font = '600 ' + size + 'px -apple-system, "Hiragino Sans", system-ui, sans-serif';
    c.textAlign = 'center';
    c.textBaseline = 'middle';
    // Two lines at most, broken after a mark near the middle.
    let lines = [shot.words];
    if (c.measureText(shot.words).width > room) {
      const half = shot.words.length / 2,
        cuts = [...shot.words].map((ch, i) => ('、。 '.includes(ch) ? i + 1 : 0)).filter(Boolean),
        cut = cuts.length ? cuts.reduce((a, b) => (Math.abs(b - half) < Math.abs(a - half) ? b : a)) : Math.ceil(half);
      lines = [shot.words.slice(0, cut).trim(), shot.words.slice(cut).trim()];
    }
    c.globalAlpha = seen;
    c.fillStyle = '#fff';
    c.shadowColor = 'rgba(0,0,0,.7)';
    c.shadowBlur = 12;
    const foot = h - 78 - (still.matches ? 0 : 7 * (seen - 1));
    lines.forEach((line, i) => c.fillText(line, w / 2, foot - (lines.length - 1 - i) * size * 1.5));
    c.restore();
  }
  // How far the tour is, one bar per sentence. It is not part of a film.
  bars(c, w, h) {
    const n = this.list.length,
      wide = Math.min(38, (w - 60) / n),
      left = w / 2 - (n * (wide + 6) - 6) / 2;
    c.save();
    for (let i = 0; i < n; i++) {
      const share = i < this.k ? 1 : i > this.k ? 0 : clamp(this.t / (this.list[i].hold || 5), 0, 1);
      for (const [tone, part] of [
        ['rgba(255,255,255,.26)', 1],
        ['#fff', share],
      ]) {
        if (!part) continue;
        c.fillStyle = tone;
        c.beginPath();
        c.roundRect(left + i * (wide + 6), h - 24, wide * part, 4, 2);
        c.fill();
      }
    }
    c.restore();
  }
}
