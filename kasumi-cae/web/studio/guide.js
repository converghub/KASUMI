// Plain-language layer: example cards, simple inputs, readings in words.
// Sentences only restate saved metrics. No number is estimated here except
// everyday comparisons, which are marked with 約.
import { fmt, boundText, modelDim, isBody } from './util.js';

export const G = 9.80665;
export const celsius = (k) => k - 273.15;
const sig = (x, n = 3) => Number(x.toPrecision(n));
export const plain = (x, n = 3) => {
  const v = sig(x, n);
  return Math.abs(v) >= 1e4 ? v.toLocaleString('ja-JP') : fmt(v, n);
};
// 1234 N → 1.23 kN, 0.0112 N → 11.2 mN.
export function si(x, unit, n = 3) {
  if (!Number.isFinite(x)) return '—';
  if (x === 0) return '0 ' + unit;
  const a = Math.abs(x);
  for (const [k, p] of [
    [1e9, 'G'],
    [1e6, 'M'],
    [1e3, 'k'],
    [1, ''],
    [1e-3, 'm'],
    [1e-6, 'µ'],
    [1e-9, 'n'],
  ])
    if (a >= k * 0.9995) return String(sig(x / k, n)) + ' ' + p + unit;
  return fmt(x, n) + ' ' + unit;
}
export const length = (m) =>
  m < 0.01 ? sig(m * 1000) + ' mm' : m < 1 ? sig(m * 100) + ' cm' : sig(m) + ' m';
export const pace = (v) =>
  v < 0.01 ? sig(v * 1000) + ' mm/秒' : v < 1 ? sig(v * 100) + ' cm/秒' : sig(v) + ' m/秒';
// A force as the weight of an everyday mass.
export function weight(newton) {
  const kg = Math.abs(newton) / G;
  if (kg >= 1000) return '約 ' + plain(kg / 1000, 2) + ' トンの重さ';
  if (kg >= 1) return '約 ' + plain(kg, 2) + ' kg の重さ';
  if (kg >= 1e-3) return '約 ' + plain(kg * 1000, 2) + ' g の重さ（1円玉 約 ' + plain(kg * 1000, 2) + ' 枚分）';
  if (kg >= 1e-6) return '約 ' + plain(kg * 1e6, 2) + ' mg の重さ';
  return null;
}

// ---- first screen ---------------------------------------------------------
// The question of each kind, and what can be chosen in it.
export const topics = {
  aero: ['流れが物を押す力', '棒・板・球・箱、自分の形'],
  pipe: ['管に流すための圧力', '丸い管・四角い管・二重の管'],
  thermal: ['流れが運ぶ熱', '冷やす・温める・摩擦の熱'],
  water: ['水の波とゆれ', 'ダム・水槽・浮かぶ物'],
  shock: ['音より速い流れ', 'くさび・渦・管の中の波'],
  impact: ['気体から固体へ進む衝撃', '平らに重なった三つの層'],
  arc: ['曲がった境目を通る衝撃', '三つの層を立体のまま'],
  thermo: ['測定値から加熱を絞る', '物性の表だけで範囲を出す'],
};
// [preset, title, description, what the colours of its picture show, needs a file]
export const cards = {
  aero: [
    [0, '丸い棒を流れが押す', '水路に立てた棒が受ける力と、後ろにできる渦を調べます。', '白い筋は流した煙。奥の色は明るいほど速い'],
    [1, '傾けた板にかかる力', '15° 傾けた板が、流れからどの向きにどれだけ押されるかを調べます。', '白い筋は流した煙。奥の色は明るいほど速い'],
    [2, '球のまわりの流れ', '流れが球を包み、後ろに渦を閉じ込めて、また合流する様子を見ます。', '白い筋は流した煙、赤紫は後ろの渦。球の色は圧力'],
    [3, '角のある箱を細かく', '箱の角の近くを細かく計算します。2〜3分かかります。', '白い筋は流した煙。箱の色は圧力'],
    [4, '自分の輪郭で', '輪郭の点を並べた CSV を読み込んで、その断面にかかる力を調べます。', '白い筋は流した煙。奥の色は明るいほど速い', 'file'],
    [5, '自分の立体で', 'STEP・STL・OBJ のファイルを読み込んで、その形にかかる力を調べます。', '白い筋は流した煙。物の色は圧力', 'file'],
  ],
  pipe: [
    [0, '丸い管に流す', '流し続けるのに要る圧力の差と、ポンプの動力を出します。', '白い層は染料。先へ出た所ほど流れが速い'],
    [2, '四角い管に流す', '角の近くで流れが遅くなる様子と、要る圧力の差を出します。', '白い層は染料。先へ出た所ほど流れが速い'],
    [3, '二重の管のすき間', '外の管と内の管のすき間に流すときの圧力の差を出します。', '白い層は染料。先へ出た所ほど流れが速い'],
    [1, '2枚の板のあいだ', '紙の上で解ける答えと、計算がぴったり合うかを確かめます。', '白い層は染料。奥の色は明るいほど圧力が高い'],
  ],
  thermal: [
    [0, '熱い棒を流れで冷やす', '流れが奪う熱の量と、下流へのびる暖かい帯を調べます。', '白い筋は流した煙。明るいほど温度が高い'],
    [2, '管の外から温める', '温めながら流すと、出口で何度になるかを出します。', '明るいほど温度が高い'],
    [1, '上下の壁で温める', '壁の近くから暖まっていく様子を見ます。', '白い層は染料。明るいほど温度が高い'],
    [3, '流れの摩擦で出る熱', 'とろみの強い液体が、流れるだけで温まる様子を見ます。', '白い層は染料。明るいほど温度が高い'],
  ],
  water: [
    [0, '水の柱が崩れる', '崩れた水の波と、浮かぶ2つの物の動きを再生します。', '計算した水面をそのまま描いた絵'],
    [3, 'ダムが切れる', '乾いた床に水が広がる速さを、実験の記録と比べます。', '計算した水面をそのまま描いた絵'],
    [2, '水槽がゆれる', '水が行ったり来たりする時間を、理論の値と比べます。', '計算した水面をそのまま描いた絵'],
    [4, '丸い水の柱が広がる', '隅に立てた水の柱が、扇の形に広がる様子を再生します。', '計算した水面をそのまま描いた絵'],
    [1, '静かな水が壁を押す', '水の深さだけで決まる、壁を押す力を出します。', '計算した水面をそのまま描いた絵'],
  ],
  shock: [
    [0, '音速の2.5倍でくさびへ', '斜めに立つ衝撃波の角度と、通り抜けた気体の熱さを出します。', '光る面が衝撃波。奥の色は明るいほど圧力が高い'],
    [2, '衝撃波が渦とぶつかる', '波がゆがみ、渦がつぶれる様子を再生します。', '高いほど圧力が高い。白い線は空気と一緒に動く'],
    [1, '仕切りを破ると走る波', '管の中を進む衝撃波の速さを、理論の値と比べます。', '奥のグラフと管の色は圧力'],
  ],
  impact: [
    [0, '跳ね返らずに伝わる', '気体から液体、固体へ、跳ね返りなしで伝わる衝撃を見ます。', '奥のグラフと色は動きの速さ'],
    [1, '同じ圧力でも違う加熱', '圧力の測定だけでは見分けられない、二つの材料を比べます。', '奥のグラフと色は温度'],
    [2, '波が扇のように広がる', '軟らかい材料へ抜けた衝撃が、広がって弱まる様子を見ます。', '奥のグラフと色は動きの速さ'],
    [3, '強い衝撃と跳ね返り', '硬い材料に当たって、衝撃が強まる様子を見ます。', '奥のグラフと色は圧力'],
  ],
  arc: [
    [0, '曲がった境目を衝撃が通る', '気体・液体・固体を立体のまま追って、熱くなる所を見ます。', '奥のグラフと色は温度'],
    [1, '同じに見えて違う加熱', '圧力も温度も同じで、固体の中の発熱だけが違う例です。', '奥のグラフと色は固体の中の発熱'],
    [3, '音速の6倍の衝撃', '強く押しつぶされて熱くなる様子を見ます。', '奥のグラフと色は温度'],
    [2, 'ゆっくりした波と逆回りの渦', '音速をわずかに超える波が、気体の渦を通り抜けます。', '奥のグラフと色は渦の強さ'],
    [4, '固体の粘りが消えるまで', '固体の粘りがなくなる瞬間まで追い続けます。', '奥のグラフと色は固体のゆがみ'],
  ],
  thermo: [
    ['sensor', '2点と温度の下限', '2点の測定だけから、衝撃による加熱が必ず入る範囲を出します。', '青は熱を出さない仕事、橙は加熱、縞は決まらない幅'],
    ['double', '3点と温度の下限', '測定を1点ふやすと、範囲がどれだけ狭くなるかを見ます。', '青は熱を出さない仕事、橙は加熱、縞は決まらない幅'],
    ['lens', '8点となめらかさの上限', '急に変わらない材料だと分かっていれば、さらに絞れます。', '青は熱を出さない仕事、橙は加熱、縞は決まらない幅'],
    ['planes', '6点だけ', 'ほかの手がかりを使わずに、6点の測定だけで絞ります。', '青は熱を出さない仕事、橙は加熱、縞は決まらない幅'],
    ['known', '答えの点も測ってある', 'その点まで測ってあれば、加熱は1つに決まります。', '青は熱を出さない仕事、橙は衝撃による加熱'],
    ['conflict', '条件が食い違う例', '両立しない条件を見つけて知らせます。', '測った点の並び'],
  ],
};
// One name everywhere: on the card, over the result and in the history.
export const titleOf = (kind, index) => cards[kind]?.find((c) => c[0] === index)?.[1];
export const kindTexts = {
  aero: '流れの中に置いた物が、どちらへどれだけ押されるかを調べます。',
  pipe: '管やダクトに流すとき、どれだけの圧力とポンプの力がいるかを調べます。',
  thermal: '流れが熱をどれだけ運ぶか、どこが熱くなるかを調べます。',
  water: '水槽の水が崩れたり揺れたりするとき、壁にかかる力や浮いた物の動きを調べます。',
  shock: '音より速い流れや、管の中を走る圧力の波を調べます。',
  impact: '気体・液体・固体を続けて伝わる衝撃と、そのときの加熱を調べます。値はすべて無次元です。',
  arc: '曲がった境目を通り抜ける衝撃と、そのときの加熱を調べます。圧力や温度の測定だけで、どこまで加熱を言い当てられるかが分かります。値はすべて無次元です。',
};

// ---- simple inputs --------------------------------------------------------
export const fluids = [
  { id: 'water', name: '水', note: '20 ℃', rho: 998.2, nu: 1.004e-6, cp: 4184, conductivity: 0.598 },
  { id: 'air', name: '空気', note: '20 ℃', rho: 1.204, nu: 1.516e-5, cp: 1007, conductivity: 0.0257 },
  { id: 'oil', name: '機械油', note: '40 ℃ 相当', rho: 860, nu: 4.6e-5, cp: 1970, conductivity: 0.135 },
  { id: 'glycerin', name: 'グリセリン', note: '20 ℃', rho: 1261, nu: 1.12e-3, cp: 2400, conductivity: 0.285 },
];
export function fluidOf(p, key) {
  const same = (a, b) => Math.abs(a - b) <= 1e-9 * Math.abs(b);
  return fluids.find(
    (f) =>
      same(p.rho, f.rho) &&
      same(p.nu, f.nu) &&
      (key !== 'thermal' || (same(p.cp, f.cp) && same(p.conductivity, f.conductivity))),
  );
}
const round = (p) => ['round', 'annular'].includes(p.shape);
// Reynolds number with the length used by the usual flow-regime tables.
export function reynolds(p) {
  const d = isBody(p)
    ? p.size
    : p.shape === 'channel'
      ? 2 * p.height
      : p.shape === 'duct'
        ? (2 * p.height * p.width) / (p.height + p.width)
        : p.shape === 'annular'
          ? p.height - p.bore
          : p.height;
  return { re: (p.speed * d) / p.nu, d };
}
// Where the steady laminar model stops describing a real flow.
export function regime(key, p) {
  if (!['aero', 'pipe', 'thermal'].includes(key)) return null;
  const { re, d } = reynolds(p);
  const limit = isBody(p) ? (modelDim(key, p) === 3 ? 200 : 45) : 2000;
  const aim = isBody(p) ? 20 : 100;
  const inside = re <= limit;
  let text;
  if (!Number.isFinite(re)) text = '速さ・寸法・動粘度を入れてください。';
  else if (inside && re < 1) text = 'とてもゆっくりした、なめらかな流れです。この計算の対象です。';
  else if (inside)
    text = isBody(p)
      ? '時間がたっても形の変わらない流れです。この計算の対象です。'
      : 'なめらかに流れる範囲です。この計算の対象です。';
  else
    text = isBody(p)
      ? '実際には後ろの渦が揺れ始める速さです。この計算は時間で変わらない流れだけを扱うので、答えが出ないか、現実と違うことがあります。'
      : '実際には乱れ始める速さです。この計算はなめらかな流れだけを扱うので、答えが出ないか、現実と違うことがあります。';
  return { re, limit, inside, text, speed: (aim * p.nu) / d, aim };
}
export const qualityLevels = {
  aero: [5, 8, 12],
  pipe: [4, 6, 9],
  thermal: [6, 10, 14],
  water: [2, 4, 5],
  shock: [96, 192, 384],
  impact: [16, 64, 256],
  arc: [16, 32, 64],
};

// ---- readings in words ----------------------------------------------------
export const bodyNames = {
  circle: '棒',
  plate: '板',
  profile: 'この断面',
  sphere: '球',
  cuboid: '箱',
  solid: 'この立体',
};
const get = (data) => Object.fromEntries(data.metrics.map((m) => [m[0], m[3]]));
export function headline(row, data) {
  const p = row.case.parameters,
    m = get(data),
    model = row.case.model;
  const deep = data.dim === 3;
  if (model === 'aero') {
    const f = deep ? Math.hypot(m.fx, m.fy, m.fz) : Math.hypot(m.fx, m.fy);
    const per = deep ? '' : '奥行 1 m あたり ';
    const unit = deep ? 'N' : 'N/m';
    const share = m.pdrag / (m.pdrag + m.vdrag);
    const lift = Math.abs(m.fy) / Math.abs(m.fx);
    const words = [];
    const w = weight(f),
      slant = lift >= 0.02;
    // The arrow in the figure is the whole force, the title its part along
    // the flow. Name both where they differ.
    if (slant)
      words.push(
        (m.fy > 0 ? '上' : '下') + '向きにも ' + si(Math.abs(m.fy), unit) + ' の力がかかり、合わせると ' + si(f, unit) + ' です（図の矢印）。',
      );
    if (w) words.push((slant ? 'これは' : '力の大きさは') + (deep ? '' : '、奥行 1 m で') + w + 'と同じくらいです。');
    if (share > 0 && share < 1)
      words.push(
        '押す力のうち ' + Math.round(share * 100) + '% は前後の圧力の差、' + Math.round((1 - share) * 100) + '% は表面のこすれです。',
      );
    if (!slant) words.push('上下に動かす力はほとんどありません。');
    return {
      title: (bodyNames[p.shape] || '物体') + 'は流れに' + (per ? '、' + per : ' ') + si(m.fx, 'N') + ' で押されます',
      text: words.join(''),
    };
  }
  if (model === 'pipe') {
    const head = m.dp / (p.rho * G);
    const parts = [
      'この流体の柱にすると高さ ' + length(head) + ' 分の圧力です。',
      '流し続けるのに要る動力は ' + si(m.pump, deep ? 'W' : 'W/m') + '。',
    ];
    if (Number.isFinite(m.dp_gap))
      parts.push(m.dp_gap < 1e-6 ? '理論値とは丸め誤差の範囲で一致します。' : '理論値との差は ' + fmt(m.dp_gap, 2) + '% です。');
    return {
      title: '長さ ' + length(p.length) + ' を流すのに ' + si(m.dp, 'Pa') + ' の圧力差が要ります',
      text: parts.join(''),
    };
  }
  if (model === 'thermal') {
    const unit = deep ? 'W' : 'W/m',
      rise = m.tout - p.Tin;
    const what = isBody(p) ? bodyNames[p.shape] || '物体' : '壁';
    if (p.heating === 'developed')
      return {
        title: '流れの摩擦だけで ' + si(m.qvisc, unit) + ' の熱が出ます',
        text:
          '出た熱は壁から逃げ、壁を ' +
          fmt(celsius(p.Tin), 4) +
          ' ℃ に保ちます。流体のいちばん熱い所は ' +
          fmt(celsius(m.max_P2 ?? m.hot), 5) +
          ' ℃ です。',
      };
    return {
      title:
        (m.heat >= 0 ? what + 'から流れへ ' : '流れから' + what + 'へ ') + si(Math.abs(m.heat), unit) + ' の熱が移ります',
      text:
        '流体は ' +
        fmt(celsius(p.Tin), 4) +
        ' ℃ で入り、混ぜた平均で ' +
        fmt(celsius(m.tout), 4) +
        ' ℃ になって出ます（' +
        (rise >= 0 ? '+' : '−') +
        plain(Math.abs(rise), 2) +
        ' ℃）。いちばん熱い所は ' +
        fmt(celsius(m.max_P2 ?? m.hot), 4) +
        ' ℃ です。',
    };
  }
  if (model === 'water') {
    const w = weight(m.wall_peak);
    if (p.mode === 'still')
      return {
        title: '右の壁は ' + si(m.wall_peak, 'N') + ' で押され続けます',
        text: (w ? w + 'と同じ力です。' : '') + '水が動かないときの力は、深さと壁の幅だけで決まります。',
      };
    return {
      title: '右の壁を押す力は最大 ' + si(m.wall_peak, 'N') + ' です',
      text:
        (w ? w + 'と同じ力です。' : '') +
        (m.peak_time > 0.995 * p.duration
          ? '計算の終わり（' + fmt(p.duration, 3) + ' 秒）が最大なので、その先でさらに増えることがあります。'
          : '最大になるのは ' + fmt(m.peak_time, 3) + ' 秒後です。') +
        '計測点の水位は最高 ' +
        length(m.level_peak) +
        ' まで上がります。',
    };
  }
  if (model === 'shock') {
    if (p.case === 'wedge')
      return {
        title: 'くさびの表面の圧力は、手前の ' + fmt(m.wall_ratio, 3) + ' 倍になります',
        text:
          '衝撃波の角度は ' +
          fmt(m.beta, 4) +
          '°（理論 ' +
          fmt(m.beta_ref, 4) +
          '°）。気体は ' +
          fmt(celsius(p.T0), 3) +
          ' ℃ から ' +
          fmt(celsius(m.T2), 3) +
          ' ℃ まで熱くなります。',
      };
    if (p.case === 'tube') {
      return {
        title: '圧力の波は秒速 ' + plain(m.shock_speed, 3) + ' m で右へ走りました',
        text:
          (Number.isFinite(m.mach_tof) ? '波が届く前の気体の音速の ' + fmt(m.mach_tof, 3) + ' 倍です。' : '') +
          '波が通ったあとの気体は秒速 ' +
          plain(m.u2, 3) +
          ' m で動きます。',
      };
    }
    return {
      title: '衝撃波と渦が重なると、圧力が最大 ' + si(m.dp, 'Pa') + ' ずれます',
      text:
        '衝撃波だけ、渦だけを別々に計算して足した場合と比べた差です。最も高い圧力は ' + si(m.pmax, 'Pa') + ' です。',
    };
  }
  const parts = [
    ['衝撃波', m.shock],
    [model === 'arc' ? '混ざった二成分のこすれ' : '二成分のこすれ', m.drag],
    ['液体の粘り', m.viscous],
    ['固体の粘り', m.solid],
    ['境目の滑り', m.slip],
  ].sort((a, b) => b[1] - a[1]);
  if (model === 'arc')
    return {
      title:
        '加熱の合計は ' + boundText(m.total_lower, false, 4) + ' 〜 ' + boundText(m.total_upper, true, 4) + ' のどこかです',
      text:
        '圧力・温度・流れを測っても、これ以上は絞れません。固体の中の発熱だけが違う材料があり得るためです。真ん中の ' +
        fmt(m.total_center, 5) +
        ' を答えにすれば、誤差は ' +
        boundText(m.total_radius + Math.abs(m.total_center - Number(m.total_center.toPrecision(5))), true, 3) +
        ' を超えません。いちばん大きい原因は' +
        parts[0][0] +
        'で、約 ' +
        fmt((100 * parts[0][1]) / m.total, 3) +
        '% です。値は無次元です。',
    };
  return {
    title: '加熱の合計は ' + fmt(m.total, 5) + '、最大の原因は' + parts[0][0] + 'です',
    text:
      parts[0][0] +
      'が全体の約 ' +
      fmt((100 * parts[0][1]) / m.total, 3) +
      '% を占めます。計算の読みは ' +
      fmt(m.measured, 5) +
      ' で、誤差は ' +
      boundText(m.error_cap, true, 4) +
      ' を超えません。値は無次元です。',
  };
}

// The computed force, drawn as an arrow from the body.
export function forceOf(row, data) {
  if (row.case.model !== 'aero') return null;
  const m = get(data),
    p = row.case.parameters,
    deep = data.dim === 3;
  return {
    at: [p.cx, p.cy, deep ? p.cz : 0],
    vector: [m.fx, m.fy, deep ? m.fz : 0],
    label: (Math.abs(m.fy) >= 0.02 * Math.abs(m.fx) ? '合わせた力 ' : '力 ') + si(Math.hypot(m.fx, m.fy, deep ? m.fz : 0), deep ? 'N' : 'N/m'),
  };
}

// ---- terms ----------------------------------------------------------------
export const terms = {
  cd: '抗力係数。形の「押されやすさ」を、速さや大きさによらない数で表したもの。小さいほど流れを受け流します。',
  cl: '揚力係数。流れと直角の向きに押す力を、速さや大きさによらない数で表したもの。',
  fx: '抗力。流れの向きに物体を押す力です。',
  fy: '揚力。流れと直角の向きに押す力です。',
  fz: '奥行方向に押す力です。',
  tap: '物体の前と後ろの圧力の差。抗力の大きな原因です。',
  dp: '入口と出口の圧力の差。流し続けるために必要な圧力です。',
  flow: '1秒間に流れる量です。',
  pump: '圧力差 × 流量。ポンプが流体に渡す必要のある仕事率で、ポンプの効率は含みません。',
  dp_gap: '式で解ける理論値と、計算した圧力差のずれです。',
  darcy: '管の摩擦の大きさを表す数です。圧力損失の計算に使います。',
  re: 'レイノルズ数。速さ・大きさと粘りの比。大きいほど流れは乱れやすくなります。',
  heat: '物体や壁から流体へ移る熱の量です。',
  tout: '出口を通る流体をよく混ぜたときの温度です。',
  max_P2: '格子点の間も含めた、流体のいちばん高い温度です。',
  qvisc: '流れの内部のこすれで生じる熱です。',
  cells: '計算のために領域を分けた数。多いほど細かく、時間がかかります。',
  wall_peak: '右の壁を水が押す力の、時間を通した最大値です。',
  peak_time: '壁の力が最大になった時刻です。',
  level_peak: '計測点の圧力を、静かな水の深さに置き換えた値の最大です。',
  probe_peak: '計測点の圧力の最大値。大気圧からの差です。',
  beta: '衝撃波が立つ角度です。',
  p2: '衝撃波を通ったあとの圧力です。',
  T2: '衝撃波を通ったあとの温度です。',
  shock_speed: '衝撃波が進む速さです。',
  p_peak: '圧力計が記録した最高の圧力です。',
  front: '計算の終わりに波がいる位置です。',
  interaction: '衝撃波と渦が重なったことで増えた加熱です。',
  load: '表面を垂直に押す力の合計です。',
  total: '5つの原因による加熱の合計です。',
  measured: '数値計算の手順を通して読み取った値です。誤差を含みます。',
  shock: '衝撃波そのものによる加熱です。',
  error: '読み取った値と、真の加熱との差です。',
  total_center: '測定から決まる範囲の真ん中です。どちらの端が正しくても、誤差がいちばん小さくなります。',
  total_radius: '真ん中の値を答えにしたとき、誤差がこれを超えないことを確かめてあります。',
  work_center: '衝撃波が押し縮めるのに使った仕事です。加熱が増えた分だけ減ります。',
  entropy: '元に戻せない変化の量です。0 なら完全に元に戻せます。',
  analytic_cap: '誤差がこの値を超えないことを確かめてあります。',
};
const heatTerm = '元に戻せる圧縮だけなら増えないはずの内部エネルギー。衝撃波がどれだけ余分に熱したかを表します。';
// Names short enough for the four boxes under the figure.
const shortNames = {
  fx: '流れの向きに押す力',
  fy: '横向きに押す力',
  fz: '奥行の向きに押す力',
  cd: '抗力係数|押されやすさ',
  cl: '揚力係数|横への押されやすさ',
  tap: '前と後ろの圧力の差',
  heat: '移る熱の量',
  max_P2: 'いちばん熱い所（上限）',
  tout: '出口の平均温度',
  qvisc: '摩擦で出る熱',
  dp: '入口と出口の圧力の差',
  flow: '流れる量',
  pump: '流すのに要る動力',
  dp_gap: '理論値との差',
  wall_peak: '壁を押す力（最大）',
  peak_time: '最大になった時刻',
  level_peak: '計測点の水位（最高）',
  probe_peak: '計測点の圧力（最大）',
  total_center: '加熱の合計|範囲の真ん中',
  total_radius: '合計の誤差の上限',
  work_center: '圧縮の仕事|範囲の真ん中',
  entropy: 'エントロピーの増加',
};
const ownNames = {
  shock: {
    heat: '衝撃波による加熱',
    beta: '衝撃波の角度',
    p2: 'くさびの表面の圧力',
    T2: '波の後ろの温度',
    shock_speed: '波の速さ',
    p_peak: '圧力計が見た最大の圧力',
    front: '終わりの波の位置',
    interaction: '重なりで増えた加熱',
    pmax: 'いちばん高い圧力',
    dp: '重なりで生じた圧力の差',
  },
  impact: {
    total: '加熱の合計|5つの原因',
    shock: '衝撃波による加熱',
    error: '計算の読みのずれ',
    analytic_cap: 'ずれの上限',
  },
};
// A name may carry a side note after a bar, shown where there is room.
export const shortName = (model, id, name) => ownNames[model]?.[id] || (model === 'impact' ? name : shortNames[id] || name);
export const termOf = (model, id) => (model === 'shock' && id === 'heat' ? heatTerm : terms[id]);
export const fieldTexts = {
  speed: '流れの速さ',
  pressure: '押す力の強さ。青は低く、橙は高い所',
  vorticity: '渦の強さと回る向き',
  dissipation: 'こすれで熱に変わる量',
  temperature: '温度の分布',
  liquid: '水のある割合。1 が水、0 が空気',
  material: '1 が気体、2 が液体、3 が固体',
};
// Plain names for the fields. The saved name is the one in every exported file.
const plainFields = {
  静圧: '圧力',
  静温: '温度',
  局所全圧: 'せき止めたときの圧力',
  等エントロピー基準温度: '元に戻せる圧縮での温度',
  超過内部エネルギー: '余分に熱くなった量',
  移流基準からの比エントロピー差: 'エントロピーの増加',
  圧力の二重差: '重なりで生じた圧力の差',
  渦度: '渦の強さ',
  '渦度 z': '渦の強さ',
  渦度の大きさ: '渦の強さ',
  粘性発熱密度: 'こすれで出る熱',
  壁面方向速度: '壁に沿う速さ',
  壁面法線速度: '壁から離れる速さ',
  液体体積率: '水の割合',
  ゲージ圧: '圧力（大気圧との差）',
  局所静水圧: '深さだけで決まる圧力',
  非静水圧: '動きで増えた圧力',
  '動圧 ½ρ|u|²': '流れの勢い（動圧）',
  法線圧縮応力: '押し合う圧力',
  '気体 1・液体 2・固体 3': '気体・液体・固体',
  '密度（1成分）': '密度',
  比内部エネルギー: 'エネルギー',
  '渦度 y（波面以外）': '渦の強さ y',
  '渦度 x（滑り面以外）': '渦の強さ x',
  軸方向速度: '進む向きの速さ',
  '速度 z（成分＋）': '速度 z',
  '速度 z（成分−）': '速度 z（もう一方の成分）',
  '速さ（成分＋）': '速さ',
  '抵抗発熱密度（1成分）': '二成分のこすれの熱',
  '液体粘性発熱密度（1成分）': '液体の粘りの熱',
  '固体粘性発熱密度（1成分）': '固体の粘りの熱',
  '熱流束 y（1成分）': '熱の流れ y',
  '固体のせん断変形 F₃₂': '固体のゆがみ',
  '密度比 ρ₀/ρ': '縮みぐあい',
};
export const fieldName = (key, name, arc) => (arc && arcFields[key]) || plainFields[name] || name;
// Temperatures are saved in kelvins and shown in degrees Celsius.
export const shown = (value, unit) => (unit === 'K' ? [value - 273.15, '℃'] : [value, unit]);
const arcFields = {
  pressure: '圧力',
  material: '気体・液体・固体',
  temperature: '温度',
  temp_minus: '温度（もう一方の成分）',
  density: '密度',
  energy: 'エネルギー',
  vorticity: '渦の強さ z',
  curl_x: '渦の強さ x',
  ux: '速度 x',
  uy: '速度 y',
  uz: '速度 z',
  uz_minus: '速度 z（もう一方の成分）',
  speed: '速さ',
  drag: '二成分のこすれの熱',
  viscous: '液体の粘りの熱',
  solid: '固体の粘りの熱',
  flux: '熱の流れ y',
  flux_minus: '熱の流れ y（もう一方の成分）',
  strain: '固体のゆがみ',
  compression: '押し縮められた割合',
  stored: '固体にたまった弾性エネルギー',
  shear: 'ずれの応力 yz',
  normal: '垂直応力 zz',
};
// What to try when a check misses its limit.
export function advice(model, missed) {
  const s = missed.join(' ');
  if (/弱形式|面積差|体積差|DFG|理論|解析解/.test(s))
    return '格子を細かくすると、この差は小さくなるのがふつうです。';
  if (/残差|収支/.test(s)) return '流れが速すぎるか、格子が粗い可能性があります。速さを下げるか、格子を細かくしてください。';
  if (/逆流/.test(s)) return '出口に渦がかかっています。流路を長くしてください。';
  return '条件と格子を見直して、計算し直してください。';
}

// ---- checks and graphs in plain words -------------------------------------
// Three kinds of check: against a known answer, whether what goes in and out
// agrees, and whether the assumptions hold. The exact name stays in the hint.
export const checkGroups = {
  truth: ['答え合わせ', '理論・実験・基準の答えとの差'],
  balance: ['つり合い', '量・力・熱の出入りが合うか'],
  basis: ['計算の前提', '前提がくずれていないか'],
};
const truth = {
  'DFG 基準値との差 · 抗力係数': '抗力係数（研究者が決めた基準の値）',
  'DFG 基準値との差 · 揚力係数': '揚力係数（研究者が決めた基準の値）',
  'DFG 基準値との差 · 圧力差': '前後の圧力の差（研究者が決めた基準の値）',
  '弱形式と表面積分の力の差': '物体を押す力（別の求め方）',
  '圧力損失と層流解析解の差': '入口と出口の圧力差（理論）',
  '解析温度との二乗平均平方根誤差': '温度の分布（理論）',
  '衝撃波のみの正味超過の理論値との差': '衝撃波だけのときの加熱（理論）',
  '衝撃波のみの静圧分布の相対 L1 差': '衝撃波だけのときの圧力の分布（理論）',
  '渦のみの静圧分布の相対 L1 差': '渦だけのときの圧力の分布（理論）',
  下流圧力の理論値との差: '波が通った後の圧力（理論）',
  波面位置の理論値との差: '波のいる位置（理論）',
  到達時刻差の波面移動距離: '波が届く時刻の差（理論）',
  通過時刻による波速の理論値との差: '波の速さ（理論）',
  '静圧分布の相対 L1 差': '圧力の分布（理論）',
  '密度分布の相対 L1 差': '密度の分布（理論）',
  正味超過の理論値との差: '衝撃波による加熱（理論）',
  下流平均による超過推定の差: '下流の平均から求めた加熱（別の求め方）',
  壁面平均静圧の理論値との差: '壁の圧力（理論）',
  衝撃波角の理論値との差: '衝撃波の角度（理論）',
  観測した実験評価点の数: '実験と比べられた点の数',
  先端到達時間と実験の差: '水の先端が届く時間（実験）',
  周期の線形理論差: 'ゆれの周期（理論）',
  静水荷重の理論差: '静かな水が壁を押す力（理論）',
  セル下側に寄せた静水荷重の理論差: '同じ力の細かい計算（理論）',
  '最終圧力補正の荷重誤差上限（荷重の 0.5 %）': '終わりの時刻に壁を押す力',
  '最大荷重の圧力補正誤差上限（最大の 0.5 %）': 'いちばん強く壁を押す力',
  符号付き誤差の絶対値: '数値計算で読み取った加熱（正確な値）',
};
const balance = {
  温度方程式の相対残差: '温度の計算が落ち着いたか',
  熱収支の相対残差: '入った熱と出た熱',
  非線形運動量残差: '流れの計算が落ち着いたか',
  '要素の最大流量残差 / 入口流量': '小さな区画ごとの流れの出入り',
  流量収支: '入った量と出た量',
  離散運動量収支: '力のつり合い',
  離散仕事率の恒等式: '仕事のつり合い',
  '質量・運動量・全エネルギー・移流量の最大保存残差': '質量・勢い・エネルギーの量',
  内部エネルギーと超過の最大収支残差: '内部エネルギーと加熱の量',
  液体体積の最大相対変化: '水の量が変わっていないか',
  '最大発散 × 出力間隔': '記録の間に水が湧いたり消えたりしないか',
  '圧力補正の最大残差 / 許容残差': '圧力の計算が落ち着いたか',
  '各更新の最大発散 × その刻み幅': '1回の更新で水が湧いたり消えたりしないか',
  内部エネルギーの端点差と積分値の照合: '内部エネルギーの変化（2通りの計算）',
  境界流出と可逆仕事を含む熱収支: '外へ出た量と仕事を合わせた熱',
  五つの加熱と三つの誤差の照合: '5つの加熱と3つの誤差',
  移動前後の内部エネルギーの照合残差上限: '動く前と後の内部エネルギー',
  四領域での衝撃加熱の積分の照合残差上限: '4つの部分で足し合わせた衝撃の加熱',
  軸方向の流出と圧縮仕事・衝撃加熱の照合残差上限: '前後へ出た量と、仕事・衝撃の加熱',
  上面の熱流出と抵抗・粘性・滑り加熱の照合残差上限: '上へ逃げた熱と、こすれ・粘り・滑りの加熱',
  全境界の流出と内部変化・仕事・五つの加熱の照合残差上限: '外へ出たすべてと、仕事・5つの加熱',
  熱流束と全量から復元した八項の照合: '熱の流れから復元した8つの量',
};
const basis = {
  '出口の逆流割合 · 上限': '出口で逆流していないか',
  入口速度の規格化による変化: '入口の速さを整えた分',
  要素内の絶対ヤコビアン比下限: '格子の形がつぶれていないか',
  '下限温度を下回る量（二次要素全体・表示点）': '温度が下がりすぎていないか',
  輪郭と格子の物体面積差: '物体の面積（元の形と格子）',
  'CAD と格子の物体体積差': '物体の体積（元の形と格子）',
  出口静圧の初期値からの変化: '出口の圧力が動いていないか',
  最終平均の上下限超過: '終わりの値が行き過ぎていないか',
  二セル平均の上下限超過: '途中の値が行き過ぎていないか',
  全段の最小圧力: '圧力がずっと正か',
  全段の最小密度: '密度がずっと正か',
  圧力計間の格子間隔数: '2つの圧力計のあいだの格子の数',
  外縁の静圧変化: '外側の縁の圧力が動いていないか',
  壁面方向の最小マッハ数: '壁に沿ってずっと音速以上か',
  '入力の最大流出 Courant 数': '1回の更新で水が動きすぎないか',
  制限前の体積率逸脱: '水の割合が 0〜1 に収まるか',
  検出した物体間の最大貫入: '浮かぶ物どうしが重なっていないか',
  五つの加熱がすべて正: '5つの加熱がすべて正か',
  五つの加熱の正値性を確認: '5つの加熱がすべて正か',
  入射音速と変形後の体積比が正: '音速と、変形した後の体積が正か',
  圧力補正で仕事が減少: '圧力を直すと仕事が減るか',
  仮定した加熱率と標準式が開区間の内部: '仮定した発熱が、とり得る範囲の中か',
  各成分の体積・衝撃・滑りのエントロピー生成が正: 'どの成分でも、元に戻せない変化が正か',
  観測期間全体で強楕円性の十分条件を満たす: '見ている時間を通して固体が安定か',
  補強設計の下限以上の係数を使用: '固体の補強が、要る強さ以上か',
  変形とエントロピーの混合強楕円性の下限が正: 'ゆがみと熱を合わせても固体が安定か',
  固体の体積比が正: '固体の体積が正か',
  時間誤差と反復誤差が負: '時間と反復の誤差の向き',
  圧力測定に整合し得る比熱比の候補: '圧力の測定に合う材料があるか',
  両方の圧力を同じ物性で説明できることを確認: '2つの圧力を、同じ材料で説明できるか',
  熱流束の誤差範囲で正値条件を確認: '測定に誤差があっても加熱が正か',
};
export const checkName = (label) =>
  truth[label] ? ['truth', truth[label]] : balance[label] ? ['balance', balance[label]] : ['basis', basis[label] || label];

const graphNames = {
  非線形残差: '計算が落ち着くまで',
  出口断面の流速: '出口の流れの速さ',
  出口中央断面の流速: '出口の流れの速さ',
  右壁の圧力荷重: '壁を押す力',
  プローブの等価水位: '計測点の水位',
  プローブのゲージ圧: '計測点の圧力',
  非静水圧の成分: '動きで増えた圧力',
  終了時の水面断面: '終わりの水面の形',
  右壁の幅平均圧力: '壁の高さごとの圧力',
  一次モードの振幅: 'ゆれの大きさ',
  '乾床の先端（底層液体率 0.5）': '水の先端の位置',
  '等価水深 1 mm の位置': '深さ 1 mm の位置',
  '物体 1 の鉛直運動': '物体1の高さ',
  '物体 2 の鉛直運動': '物体2の高さ',
  '第 1 物体の x 座標': '物体1の左右の位置',
  '第 1 物体の z 座標': '物体1の奥行の位置',
  超過の二重差: '重なりで増えた加熱',
  衝撃波と渦の干渉: '加熱の移り変わり',
  中心線付近の静圧: '真ん中の線の圧力',
  圧力計の時刻歴: '圧力計の記録',
  管内圧力: '管の中の圧力',
  圧力半値線: '衝撃波の高さ',
  壁面圧力: '壁の圧力',
  出口断面: '出口の圧力',
  累積衝撃加熱: '衝撃波の加熱',
  累積抵抗加熱: 'こすれの加熱',
  気液面の移動: '気体と液体の境目の位置',
  液固面の移動: '液体と固体の境目の位置',
  '累積量 · 五項合計（仮定）': '加熱の合計',
  '累積量 · 五項合計の中点': '合計の範囲の真ん中',
  '累積量 · 識別区間の半幅': '範囲の半分の幅',
  '累積量 · 衝撃加熱（指定した仮定）': '衝撃波の加熱',
  '累積量 · 成分間の抵抗加熱': '二成分のこすれの加熱',
  '累積量 · 液体の粘性加熱': '液体の粘りの加熱',
  '累積量 · 固体の粘性加熱': '固体の粘りの加熱',
  '累積量 · 液固面の滑り加熱': '境目の滑りの加熱',
  '累積量 · 圧縮仕事（指定した仮定）': '圧縮の仕事',
};
export const graphName = (title) => graphNames[title] || title;
const axisNames = {
  反復: '計算のくり返し（回）',
  相対残差: 'まだ動いている大きさ',
  'uₓ (m/s)': '流れの速さ (m/s)',
  'y (m)': '下からの高さ (m)',
  'x (m)': '左からの位置 (m)',
  '高さ y (m)': '床からの高さ (m)',
  時刻: '時刻（無次元）',
  '時刻 (s)': '時刻 (秒)',
  無次元量: '大きさ（無次元）',
  加熱量: '加熱（無次元）',
  '位置 x': '位置 x（無次元）',
  '静圧 (Pa)': '圧力 (Pa)',
  '正味超過 (J/m)': '加熱 (J/m)',
  '正味超過の二重差 (J/m)': '重なりで増えた加熱 (J/m)',
  '軸方向位置 (m)': '管に沿う位置 (m)',
  '荷重 (N)': '力 (N)',
  '等価水位 (m)': '水位 (m)',
  '振幅 (m)': 'ゆれの大きさ (m)',
  '平均半径 (m)': '中心からの距離 (m)',
  '重心 x (m)': '左右の位置 (m)',
  '重心 y (m)': '高さ (m)',
  '重心 z (m)': '奥行の位置 (m)',
};
export const axisName = (text) => axisNames[text] || text;
// The graph worth seeing first is not the one about the iterations.
export const firstGraph = (curves) => Math.max(0, curves.findIndex((c) => c.title !== '非線形残差'));

// ---- progress -------------------------------------------------------------
// What a solver reports, as [what it is doing, how far it is].
const steps = [
  [/^速度・圧力 (\d+) 回/, (m) => ['流れを、つり合う形へ近づけています', m[1] + ' 回目の見直し']],
  [/^気液と力積交換 (\d+) \/ (\d+)/, (m) => ['水の動きを少しずつ進めています', m[1] + ' / ' + m[2] + ' 歩目']],
  [/^KASUMI 水槽 (.+)/, (m) => ['水槽を小さな区画に分けています', m[1] + ' 区画']],
  [/^曲面格子を検査　(.+) 要素/, (m) => ['形に合わせて、計算の目を作りました', m[1] + ' 個の要素']],
  [/^流路と境界を作成/, () => ['流れの通り道を作っています']],
  [/^温度と熱流束を計算/, () => ['熱の移り方を計算しています']],
  [/誤差を検査|検査中/, () => ['答えが正しいかを確かめています']],
  [/^水圧と水面を復元/, () => ['水圧と水面をまとめています']],
  [/^曲面内の表示点|保存/, () => ['図のもとになる値を書き出しています']],
  [/^気体の状態/, () => ['気体の状態を確かめています']],
  [/区間を求めて|区間を計算して/, () => ['加熱が入る範囲を計算しています']],
  [/完了|終了/, () => ['結果をまとめています']],
];
export function plainStep(message = '') {
  for (const [pattern, words] of steps) {
    const m = message.match(pattern);
    if (m) return words(m);
  }
  return ['計算しています', message];
}
