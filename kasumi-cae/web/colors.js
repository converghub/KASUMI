// Colour scales for fields. Every scale except 虹 rises steadily in
// lightness, so equal steps in a value look like equal steps on screen and
// survive greyscale printing and colour-vision differences.
const clamp01 = (x) => Math.min(1, Math.max(0, x));
const toLinear = (c) => (c <= 0.04045 ? c / 12.92 : ((c + 0.055) / 1.055) ** 2.4);
const toGamma = (c) => (c <= 0.0031308 ? 12.92 * c : 1.055 * c ** (1 / 2.4) - 0.055);

function oklab(hex) {
  const [r, g, b] = [1, 3, 5].map((i) => toLinear(parseInt(hex.slice(i, i + 2), 16) / 255));
  const l = Math.cbrt(0.4122214708 * r + 0.5363325363 * g + 0.0514459929 * b);
  const m = Math.cbrt(0.2119034982 * r + 0.6806995451 * g + 0.1073969566 * b);
  const s = Math.cbrt(0.0883024619 * r + 0.2817188376 * g + 0.6299787005 * b);
  return [
    0.2104542553 * l + 0.793617785 * m - 0.0040720468 * s,
    1.9779984951 * l - 2.428592205 * m + 0.4505937099 * s,
    0.0259040371 * l + 0.7827717662 * m - 0.808675766 * s,
  ];
}
function srgb([L, a, b]) {
  const l = (L + 0.3963377774 * a + 0.2158037573 * b) ** 3;
  const m = (L - 0.1055613458 * a - 0.0638541728 * b) ** 3;
  const s = (L - 0.0894841775 * a - 1.291485548 * b) ** 3;
  return [
    4.0767416621 * l - 3.3077115913 * m + 0.2309699292 * s,
    -1.2684380046 * l + 2.6097574011 * m - 0.3413193965 * s,
    -0.0041960863 * l - 0.7034186147 * m + 1.707614701 * s,
  ].map((c) => clamp01(toGamma(clamp01(c))));
}

export const scales = {
  mist: {
    name: '霞',
    note: '標準。暗い青から明るい砂色へ',
    stops: ['#15173a', '#1f3b78', '#1f6b9e', '#1c9aa8', '#58c1a0', '#aadc9a', '#f3efae'],
    even: true,
  },
  heat: {
    name: '熱',
    note: '温度・発熱向き',
    stops: ['#170f2e', '#4b1f6a', '#92296f', '#d3445a', '#f3793c', '#fbb74f', '#fff3c4'],
    even: true,
  },
  water: {
    name: '水',
    note: '液体の割合向き',
    stops: ['#0d1a2b', '#123f63', '#1b6d99', '#3a9fc4', '#86cfe0', '#e2f7f4'],
    even: true,
  },
  split: {
    name: '寒暖',
    note: 'ゼロを境に正負を分ける',
    dark: ['#a9d6ff', '#4b97e6', '#23518c', '#232327', '#8d4022', '#ea7a3b', '#ffd2a8'],
    light: ['#143c74', '#3f83cc', '#a5cbec', '#f1f1ef', '#f3bd93', '#d9652a', '#7d2c0c'],
  },
  press: {
    name: '青橙',
    note: '立体の表面向き。低い所は青、高い所は橙',
    stops: ['#1c4f9c', '#4f92d2', '#a9cde6', '#e9e8e2', '#f2b483', '#e2713a', '#a93a17'],
  },
  rainbow: {
    name: '虹',
    note: 'CAE でよく見る色。差を大きく見せる癖があります',
    stops: ['#30308f', '#2f6fe0', '#22b5d6', '#35d39a', '#a9e14b', '#f4cf3a', '#f58a2c', '#c72a22'],
  },
  gray: {
    name: '灰',
    note: '白黒の印刷向き',
    stops: ['#161618', '#f4f4f2'],
    even: true,
  },
};

const cache = new Map();
// 256 RGBA entries. Even scales are resampled to constant lightness steps.
export function lut(key, theme = 'dark') {
  const id = key + theme;
  if (cache.has(id)) return cache.get(id);
  const def = scales[key];
  const labs = (def.stops || def[theme]).map(oklab);
  const at = (t) => {
    const x = clamp01(t) * (labs.length - 1),
      i = Math.min(labs.length - 2, Math.floor(x)),
      f = x - i;
    return labs[i].map((v, k) => v + f * (labs[i + 1][k] - v));
  };
  const out = new Uint8Array(1024);
  const first = labs[0][0],
    last = labs.at(-1)[0];
  for (let i = 0, t = 0; i < 256; i++) {
    let lab;
    if (def.even) {
      const goal = first + ((last - first) * i) / 255;
      let lo = t,
        hi = 1;
      for (let k = 0; k < 22; k++) {
        const mid = (lo + hi) / 2;
        if (at(mid)[0] < goal) lo = mid;
        else hi = mid;
      }
      t = lo;
      lab = at(hi);
    } else lab = at(i / 255);
    const rgb = srgb(lab);
    for (let k = 0; k < 3; k++) out[4 * i + k] = Math.round(rgb[k] * 255);
    out[4 * i + 3] = 255;
  }
  cache.set(id, out);
  return out;
}

export function gradient(key, theme) {
  const table = lut(key, theme),
    parts = [];
  for (let i = 0; i <= 16; i++) {
    const k = 4 * Math.round((i * 255) / 16);
    parts.push('rgb(' + table[k] + ',' + table[k + 1] + ',' + table[k + 2] + ')');
  }
  return 'linear-gradient(90deg,' + parts.join(',') + ')';
}

const signedFields = ['vorticity', 'pressure', 'nonhydrostatic', 'ux', 'uy', 'uz', 'excess', 'interaction', 'curl_x', 'normal', 'uz_minus'];
export function pickScale(field, lo, hi) {
  // A slight undershoot does not make a field two-sided.
  if (lo < -0.04 * hi && hi > -0.04 * lo && signedFields.includes(field)) return 'split';
  if (field === 'liquid') return 'water';
  if (/^temp|dissipat|heat|entropy|excess|energy|drag|viscous|solid|stored/.test(field)) return 'heat';
  return 'mist';
}

// Finite range of a field, symmetric around zero for signed scales.
export function rangeOf(field, values) {
  let lo = Infinity,
    hi = -Infinity;
  for (const v of values)
    if (Number.isFinite(v)) {
      if (v < lo) lo = v;
      if (v > hi) hi = v;
    }
  if (lo > hi) return null;
  const scale = pickScale(field, lo, hi);
  if (scale === 'split') {
    hi = Math.max(-lo, hi);
    lo = -hi;
  }
  if (field === 'liquid') {
    lo = Math.min(0, lo);
    hi = Math.max(1, hi);
  }
  // A transverse cut can contain just one material. Keep its colour equal
  // to the same region of the longitudinal cut.
  if (field === 'material') {
    lo = 1;
    hi = 3;
  }
  return { lo, hi, scale };
}
