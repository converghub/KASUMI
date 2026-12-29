// Plain-language layer: example cards, simple inputs, readings in words.
// Sentences only restate saved metrics. No number is estimated here except
// everyday comparisons, which are marked with 約.
import { fmt, boundText, modelDim, isBody } from './util.js';

export const G = 9.80665;
export const celsius = (k) => k - 273.15;
const sig = (x, n = 3) => Number(x.toPrecision(n));
const plain = (x, n = 3) => {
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
function weight(newton) {
  const kg = Math.abs(newton) / G;
  if (kg >= 1000) return '約 ' + plain(kg / 1000, 2) + ' トンの重さ';
  if (kg >= 1) return '約 ' + plain(kg, 2) + ' kg の重さ';
  if (kg >= 1e-3) return '約 ' + plain(kg * 1000, 2) + ' g の重さ（1円玉 約 ' + plain(kg * 1000, 2) + ' 枚分）';
  if (kg >= 1e-6) return '約 ' + plain(kg * 1e6, 2) + ' mg の重さ';
  return null;
}

// ---- example cards --------------------------------------------------------
// [preset index, title, description, group shown on the first screen]
export const cards = {
  aero: [
    [0, '丸い棒を流れが押す', '水路に立てた棒が受ける力と、後ろの渦'],
    [1, '傾けた板にかかる力', '15° 傾けた板の抗力と揚力'],
    [2, '球のまわりの流れ', '立体。流れが球を包んで合流する様子'],
    [3, '角のある箱を細かく', '立体。稜線の近くを細かく解く（約2〜3分）'],
    [4, '自分の輪郭で', 'CSV の x,y を読み込んで断面を調べる', 'file'],
    [5, '自分の立体で', 'STEP・STL・OBJ を読み込んで調べる', 'file'],
  ],
  pipe: [
    [0, '丸い管に流す', '必要な圧力差とポンプの動力'],
    [2, '四角いダクト', '角で流れが遅くなる様子'],
    [3, '二重の管', '外管と内管のすき間を流れる'],
    [1, '2枚の板のあいだ', '理論とぴったり合うか確かめる'],
  ],
  thermal: [
    [0, '熱い棒を流れで冷やす', '奪われる熱と、下流にのびる暖かい帯'],
    [2, '管の外から温める', '出口で何度になるか'],
    [1, '上下の壁で温める', '壁ぎわから暖まる様子'],
    [3, '流れの摩擦で出る熱', 'とろみの強い液体が自分で温まる'],
  ],
  water: [
    [0, '水の柱が崩れる', '波と、浮かぶ2つの物体の動き'],
    [3, 'ダムが切れる', '乾いた床に広がる水。実験と同じ寸法'],
    [2, '水槽がゆれる', '行ったり来たりする波'],
    [4, '丸い水の柱が広がる', '隅から扇形に広がる'],
    [1, '静かな水が壁を押す', '深さで決まる力'],
  ],
  shock: [
    [0, '音速の2.5倍でくさびへ', '斜めに立つ衝撃波と加熱'],
    [2, '衝撃波が渦とぶつかる', '波がゆがみ、渦がつぶれる様子'],
    [1, '仕切りを破ると走る波', '管の中を進む衝撃波'],
  ],
  impact: [
    [0, '気体から液体、固体へ', '跳ね返らずに伝わる衝撃'],
    [1, '同じ圧力でも違う加熱', '圧力だけでは見分けられない二つの物性'],
    [2, '波が扇のように広がる', '軟らかい側へ抜ける衝撃'],
    [3, '強い衝撃と跳ね返り', '硬い側で強まる衝撃'],
  ],
  arc: [
    [0, '曲がった境目を衝撃が通る', '気体・液体・固体を立体のまま追う'],
    [1, '同じに見えて違う加熱', '圧力も温度も同じで、固体の発熱だけが違う'],
    [3, '音速の6倍の衝撃', '強く押しつぶされて熱くなる様子'],
    [2, 'ゆっくりした波と逆回りの渦', '音速をわずかに超える波が渦を通る'],
    [4, '固体の粘りが消えるまで', '粘りがなくなる瞬間まで追い続ける'],
  ],
};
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
      ? '後ろの渦が落ち着いた流れです。この計算の対象です。'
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
const bodyNames = {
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
    const w = weight(f);
    if (w) words.push('力の大きさは' + (deep ? '' : '、奥行 1 m で') + w + 'と同じくらいです。');
    if (share > 0 && share < 1)
      words.push(
        '押す力のうち ' + Math.round(share * 100) + '% は前後の圧力の差、' + Math.round((1 - share) * 100) + '% は表面のこすれです。',
      );
    words.push(
      lift < 0.02
        ? '上下に動かす力はほとんどありません。'
        : (m.fy > 0 ? '上' : '下') + '向きにも ' + si(Math.abs(m.fy), unit) + ' の力がかかります。',
    );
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
    [model === 'arc' ? '混ざった二成分のこすれ' : '気体の中の抵抗', m.drag],
    ['液体の粘り', m.viscous],
    ['固体の粘り', m.solid],
    ['境目の滑り', m.slip],
  ].sort((a, b) => b[1] - a[1]);
  if (model === 'arc')
    return {
      title:
        '加熱の合計は ' + boundText(m.total_lower, false, 4) + ' 〜 ' + boundText(m.total_upper, true, 4) + ' のどこかです',
      text:
        '圧力・温度・流れを測っても、これ以上は絞れません。それらが同じまま、固体の中の発熱だけが違う材料があり得るためです。真ん中の ' +
        fmt(m.total_center, 5) +
        ' を答えにすれば、誤差は ' +
        boundText(m.total_radius, true, 3) +
        ' を超えません。最大の原因は' +
        parts[0][0] +
        'で、約 ' +
        fmt((100 * parts[0][1]) / m.total, 3) +
        '% を占めます。値は無次元です。',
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
    label: '力 ' + si(Math.hypot(m.fx, m.fy, deep ? m.fz : 0), deep ? 'N' : 'N/m'),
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
export const shortNames = {
  max_P2: '最高温度の上限',
  tout: '出口の平均温度',
  dp: '入口と出口の圧力差',
  pump: '流すのに要る動力',
  dp_gap: '理論値との差',
  tap: '物体の前後の圧力差',
  qvisc: '摩擦で出る熱',
  shock_speed: '波の速さ',
  total_center: '加熱の合計（範囲の真ん中）',
  total_radius: '合計の誤差の上限',
  work_center: '圧縮の仕事（範囲の真ん中）',
  entropy: 'エントロピーの増加',
};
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
// Shorter names for the fields of the curved-interface model. The saved name
// is shown as a hint, and is the one used in every exported file.
export const arcFields = {
  pressure: '圧力',
  material: '気体・液体・固体',
  temperature: '温度',
  temp_minus: '温度（もう一方の成分）',
  density: '密度',
  energy: 'エネルギー',
  vorticity: '渦度 z',
  curl_x: '渦度 x',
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
