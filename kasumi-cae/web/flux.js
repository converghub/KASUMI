import { $, el, h, request, setText, show } from './util.js';

const dialog = $('flux');
const form = $('fxForm');
const preset = $('fxPreset');
const save = $('fxSave');
const examples = {
  known: ['7/5', '1', '1', '2', '', '32'],
  open: ['7/5', '6/5', '100', '', '', '32'],
  inverse: ['7/5', '6/5', '100', '', '300000', '32'],
  exact: ['2', '1', '1', '2', '', '32'],
};
const fields = ['fxGamma', 'fxRho', 'fxDrop', 'fxMach', 'fxHeat', 'fxTerms'].map($);
let version = 0;

function settings() {
  const [gamma, rho, drop, mach, heat, terms] = fields.map((f) => f.value.trim());
  if (!gamma || !rho || !drop) throw Error('比熱比、上流密度、法線速度の低下量を入力してください。');
  if (!/^[0-9]{1,3}$/.test(terms) || Number(terms) > 256)
    throw Error('評価次数は 0〜256 の整数で指定してください。');
  if ([gamma, rho, drop, mach, heat].some((s) => s.length > 160))
    throw Error('各入力は160文字以内で指定してください。');
  return JSON.stringify({ gamma, rho, drop, mach: mach || null, heat: heat || null, terms: Number(terms) });
}

// Preserve the server's outward decimal strings, including exponents and tiny gaps.
function interval([lo, hi], label = '') {
  const [a, exp] = lo.split('e');
  const [b, other] = hi.split('e');
  let digit = 0;
  if (exp === other && a.indexOf('.') === b.indexOf('.') && a.includes('.')) {
    while (digit < a.length && a[digit] === b[digit]) digit++;
  }
  const mark = digit >= 3 && digit < Math.min(a.length, b.length);
  const row = (name, text) => {
    const [mantissa, exponent] = text.split('e');
    const code = el('code');
    if (mark) {
      const first = el('u', mantissa[digit]);
      first.title = '上下限で最初に異なる桁';
      code.append(mantissa.slice(0, digit), first, mantissa.slice(digit + 1));
    } else code.textContent = mantissa;
    if (exponent) code.append(el('wbr'), el('b', 'e' + exponent));
    return h('div', el('span', label + name), code);
  };
  return lo === hi ? [row(label ? '' : '値', lo)] : [row('下限', lo), row('上限', hi)];
}

function pairs(id, rows) {
  $(id).replaceChildren(...rows.map(([name, text]) => h('div', el('dt', name), el('dd', text))));
}

// Only the ruler uses screen coordinates. The server makes all physical decisions.
function ruler(r) {
  const [left, right] = r.correction.map((c) => (Number(c) - 1) * 50);
  const band = $('fxBand');
  band.classList.toggle('fx-open', r.open);
  band.style.left = left + '%';
  band.style.width = right - left + '%';
  const pin = $('fxPin');
  pin.hidden = true;
  let label = '';
  if (r.input.heat != null) {
    const parts = (text) => text.split('/').map(BigInt);
    const [q, d = 1n] = parts(r.input.heat);
    const [b, c = 1n] = parts(r.baseline);
    const x = q * c - b * d;
    const span = 2n * b * d;
    if (x < 0n) label = '測定値 q / B は 1 未満';
    else if (x > span) label = '測定値 q / B は 3 超';
    else {
      label = '◆ 測定値 q / B';
      pin.style.left = Number((100000n * x) / span) / 1000 + '%';
      pin.hidden = false;
    }
  }
  setText('fxMeasured', label);
  $('fxChart').setAttribute(
    'aria-label',
    '補正係数の目盛 1 から 3。' + $('fxKind').textContent + '。' + label,
  );
}

function verdict(r) {
  const status = r.compatibility;
  show('fxVerdict', status !== 'unchecked');
  if (status === 'unchecked') return;
  const [title, note] = {
    compatible: [
      '測定値と両立します',
      r.open ? '測定熱流束を実現する N が一つに決まります。' : '計算した熱流束と測定値は厳密に一致します。',
    ],
    excluded: [
      '測定値と両立しません',
      r.open
        ? '測定値は B 以下または 3B 以上です。両端の値も実現できません。'
        : '測定値は指定した N の評価範囲から外れます。',
    ],
    undetermined: [
      '両立するかは未確定です',
      '測定値は評価区間に入りますが、真の熱流束と一致するかは判定できません。',
    ],
  }[status];
  $('fxVerdict').dataset.state = status;
  $('fxVerdict').replaceChildren(el('strong', title), el('p', note));
}

function render(r) {
  const { input, state, minimax } = r;
  setText('fxKind', r.open ? '開区間' : r.exact ? '厳密に一点' : '閉区間で評価');
  setText(
    'fxExplanation',
    r.open
      ? 'N が未知のとき、実現できるのは B < q < 3B の全範囲です。両端は含みません。'
      : r.exact
        ? '丸め前の上下限が一致します。'
        : '真の熱流束を両端を含む区間で挟みます。',
  );
  $('fxRange').replaceChildren(...interval(r.heat));
  $('fxCorrection').replaceChildren(...interval(r.correction, 'C '));
  setText('fxBaseline', r.baseline);
  ruler(r);
  verdict(r);
  show('fxInversion', !!r.inverse_mach);
  if (r.inverse_mach) {
    $('fxInverse').replaceChildren(...interval(r.inverse_mach, 'N '), ...interval(r.inverse_w, 'w '));
  }
  if (state) {
    setText('fxStateTitle', '復元した衝撃波の状態');
    pairs('fxState', [
      ['圧縮比　下流密度 / 上流密度', state.compression],
      ['w = 1 − 1/N²', state.w],
      ['圧力上昇 Δp　Pa', state.pressure_rise],
      ['上流の有効圧力 p + p∞　Pa', state.effective_pressure],
    ]);
  } else {
    setText('fxStateTitle', '測定値を使わずに最悪誤差を最小にする推定');
    pairs('fxState', [
      ['推定値 2B　W/m²', minimax.estimate],
      ['絶対誤差の上限 B　W/m²', minimax.abs_error],
    ]);
  }
  pairs('fxInputs', [
    ['比熱比 γ', input.gamma],
    ['上流密度 ρ　kg/m³', input.rho],
    ['法線速度の低下量 Δu　m/s', input.drop],
    ['上流の法線マッハ数 N', input.mach ?? '未知'],
    ['測定熱流束 q　W/m²', input.heat ?? '測定なし'],
    ['評価次数 n', input.terms],
  ]);
  $('fxDetails').open = false;
  show('fxResults');
}

function invalidate(message = '入力を変更しました。もう一度計算してください。') {
  version++;
  show('fxError', false);
  show('fxSave', false);
  save.removeAttribute('href');
  save.removeAttribute('aria-disabled');
  save.onclick = null;
  show('fxResults', false);
  setText('fxStatus', message);
}

function allowSave(body, report, label, ticket) {
  const active = () => dialog.open && version === ticket;
  save.href = report.download;
  // The eight most recent bundles are shared by all tabs. Request a fresh
  // one and confirm it describes the very same result before opening a save panel.
  save.onclick = async (ev) => {
    ev.preventDefault();
    if (!active() || save.hasAttribute('aria-disabled')) return;
    save.setAttribute('aria-disabled', 'true');
    setText('fxStatus', '保存する結果を照合中…');
    try {
      const fresh = await request('flux', body);
      if (!active()) return;
      if (!fresh.download || JSON.stringify(fresh.result) !== JSON.stringify(report.result))
        throw Error('表示中の結果と一致しません。再計算してください。');
      const link = el('a');
      link.download = 'KASUMI-flux.zip';
      link.href = fresh.download;
      link.hidden = true;
      dialog.append(link);
      link.click();
      link.remove();
      setText('fxStatus', label);
    } catch (e) {
      if (active()) setText('fxStatus', '保存できません。' + e.message);
    } finally {
      if (active()) save.removeAttribute('aria-disabled');
    }
  };
  show('fxSave');
}

async function calculate(scroll) {
  invalidate('有理数で熱流束を計算中…');
  const ticket = version;
  try {
    const body = settings();
    const report = await request('flux', body);
    if (version !== ticket || !dialog.open) return;
    const result = report.result;
    const label = result.inverse_mach
      ? 'マッハ数を逆算しました'
      : result.open
        ? '実現範囲を求めました'
        : '熱流束を計算しました';
    render(result);
    setText('fxStatus', label);
    allowSave(body, report, label, ticket);
    $('fxPane').scrollTop = 0;
    if (scroll && window.matchMedia('(max-width:800px)').matches)
      $('fxPane').scrollIntoView({ block: 'start' });
  } catch (e) {
    if (version !== ticket || !dialog.open) return;
    invalidate('計算できませんでした');
    setText('fxError', e.message);
    show('fxError');
    if (scroll) $('fxError').scrollIntoView({ block: 'nearest' });
  }
}

function loadExample() {
  const example = examples[preset.value];
  if (!example) return;
  fields.forEach((f, i) => (f.value = example[i]));
}

loadExample();
$('openFlux').onclick = () => {
  dialog.showModal();
  $('fxBody').scrollTop = 0;
  calculate(false);
};
$('fxClose').onclick = () => dialog.close();
dialog.onclose = () => {
  if (dialog.open) return;
  invalidate('');
  $('openFlux').focus({ preventScroll: true });
};
dialog.addEventListener('keydown', (e) => {
  if (e.key === 'Enter' && (e.metaKey || e.ctrlKey)) {
    e.preventDefault();
    form.requestSubmit();
  }
});
form.oninput = (e) => {
  if (e.target !== preset) {
    preset.value = 'custom';
    invalidate();
  }
};
preset.onchange = () => {
  loadExample();
  calculate(false);
};
form.onsubmit = (e) => {
  e.preventDefault();
  calculate(true);
};
