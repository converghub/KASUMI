// A measurement import may describe a different experiment. Imported
// inversions have their own duration, mesh and result. They never reuse
// the original material, reported heats, field samples or slider preview.
import { boundText, el, fmt, h, request } from './util.js';

const labels = {
  shock: '衝撃加熱',
  drag: '成分間の抵抗',
  viscous: '液体の粘性',
  solid: '固体の粘性',
  slip: '界面の滑り',
  space: '空間誤差',
  time: '時間誤差',
  iteration: '反復誤差',
};
const modes = { mixed: '熱積分 2 ＋ 計算 3', thermal: '熱積分 5', stops: '計算 3' };
const protocol = {
  mixed:
    '標準幅と拡幅域の熱積分を、観測用の三つの粗い計算と組み合わせます。格子と反復回数を変えても同じ読みを使えます。',
  thermal:
    '五つの異なる観測域で外向き熱流束の積分から可逆仕事を引きます。各読みの誤差の最大値の 5/3 倍が丸め前の上限です。',
  stops:
    '対象、反復ゼロ、時間刻み半分かつ反復ゼロの三つの増分から、同じ格子の三誤差を復元します。五つの加熱はこの三値だけでは求まりません。',
};
const names = {
  flat: '基準幅',
  wide: '拡幅',
  run: '一段',
  hold: '一段・反復ゼロ',
  replay: '再計算',
  inner: '内側',
  outer: '外側',
  lower: '液層側',
  target: '対象',
  frozen: '反復ゼロ',
  half: '半刻み',
};
const hi = ([, x]) => boundText(x, true, 9);
const lo = ([x]) => boundText(x, false, 9);
const box = (c, ...nodes) => {
  const v = h('div', ...nodes);
  v.className = c;
  return v;
};
const action = (text, fn) => {
  const b = el('button', text);
  b.type = 'button';
  b.onclick = fn;
  return b;
};
// Hand the checked bytes to the browser so there is no second fetch
// between checking the response and starting the download.
async function checkedFile(r, archive) {
  const type = archive ? 'application/zip' : 'text/csv';
  const label = archive ? 'ZIP' : 'CSV';
  if (r.status !== 200) throw Error(label + ' の取得に失敗しました（HTTP ' + r.status + '）。');
  if (r.headers.get('Content-Type')?.split(';')[0].trim().toLowerCase() !== type)
    throw Error('応答が ' + label + ' 形式ではありません。');
  const data = await r.blob();
  if (!data.size) throw Error(label + ' が空です。');
  return data;
}
function save(data, filename) {
  const a = el('a');
  a.href = URL.createObjectURL(data);
  a.download = filename;
  a.click();
  setTimeout(() => URL.revokeObjectURL(a.href), 60000);
}
const badge = (k, s) => box('surveyKey', el('span', k), el('b', s));

function bars(data) {
  const { estimates: e, increment: total } = data;
  const plot = box('surveyPlot');
  const keys = ['space', 'time', 'iteration'];
  const values = keys.map((k) => e[k].value);
  const max = Math.max(...values.map(Math.abs)) || 1;
  for (const k of keys) {
    const v = e[k].value;
    const bar = el('i', null, v < 0 ? 'negative' : 'positive');
    bar.style.width = 49 * Math.abs(v / max) + '%';
    const track = box('surveyTrack', bar);
    track.setAttribute('aria-hidden', 'true');
    const text = el('b', (v > 0 ? '+' : '') + fmt(v, 6));
    plot.append(box('surveyMark', el('span', labels[k]), track, text));
  }
  plot.append(badge('復元した三項の和', '[' + lo(total) + ', ' + hi(total) + ']'));
  return plot;
}

function ledger(data) {
  const tr = box('surveyLine head', el('b', '項目'), el('b', '復元値'), el('b', '絶対誤差上限'));
  const body = box('surveyLines', tr);
  for (const [k, v] of Object.entries(data.estimates)) {
    const b = el('b', hi(v.radius));
    b.title = '入力の不確かさ ≤ ' + hi(v.noise) + '、保存時の丸めなど ≤ ' + hi(v.rounding);
    const row = box(
      'surveyLine' + (k === 'space' ? ' boundary' : ''),
      el('span', labels[k]),
      el('span', String(v.value)),
      b,
    );
    row.dataset.item = k;
    body.append(row);
  }
  return body;
}

// Estimated values use the saved spelling. Bounds are formatted outwards.
function prices(result) {
  const j = result.joint;
  if (result.inconsistent.length) {
    return el(
      'p',
      j.kind === 'excluded'
        ? '観測と加熱条件を同時に満たす解はありません。証明には矛盾を示す重みを収録しました。'
        : '観測と加熱条件が両立しないため、誤差は保証できません。',
      'arcWarning',
    );
  }
  const grid = box(
    'jointRows',
    box(
      'jointLine jointHead',
      ...['項目', '同時推定値', '最悪誤差の下限', '保証上限', '従来比'].map((x) => el('span', x)),
    ),
  );
  const exact = [];
  for (const [key, r] of Object.entries(j.estimates)) {
    if (r.optimal) exact.push(labels[key]);
    const before = result.estimates[key].radius[1];
    const relative = before > 0 ? r.radius / before : null;
    const impact =
      relative == null || !Number.isFinite(relative * 100) ? '—' : fmt(relative * 100, 3) + '%';
    const ratio = el('span', impact, 'jointRatio');
    ratio.title = '従来の誤差上限を100%とした目安';
    if (relative != null && relative < 0.99) ratio.classList.add('improved');
    const row = box(
      'jointLine',
      el('span', labels[key]),
      el('span', r.decimal),
      el('span', r.lower == null ? '未判定' : boundText(r.lower, false, 9)),
      el('b', boundText(r.radius, true, 9)),
      ratio,
    );
    row.dataset.component = key;
    row.title = '許容範囲　[' + lo(r.bounds) + ', ' + hi(r.bounds) + ']';
    grid.append(row);
  }
  const notes = h(
    'details',
    el('summary', '誤差の読み方と保証範囲'),
    el(
      'p',
      '上限は同時推定値と真値の差の保証です。下限は、同じ測定値を使うどの推定法でも最悪の場合に残る誤差です。従来比は上の表の誤差上限を100%とした目安です。',
    ),
    el(
      'p',
      '測定誤差が申告範囲内であることが前提です。下限は材料や駆動条件を調整できる曲面三相流の解族で成立します。物性をすべて固定すると、さらに絞れる場合があります。',
    ),
    el(
      'p',
      'ZIP 内の Proof.lean を Lean で検査できます。画面の計算には有理数を使い、Lean は実行していません。',
    ),
  );
  if (exact.length) notes.append(el('p', '丸め前の最適値を確定できた項目　' + exact.join('、')));
  return box(
    'jointBody',
    el(
      'p',
      j.kind === 'compatible'
        ? '全観測とせん断加熱の比を同時に使いました。下限は、どの推定法でも最悪の場合に残る誤差です。'
        : '観測が両立するかは未判定です。両立を仮定した上限のみを示します。',
    ),
    grid,
    notes,
  );
}

function gridSummary(grid, time) {
  const [m, n, j] = grid;
  return (
    'T = ' +
    time +
    '　｜　' +
    m.toLocaleString('ja-JP') +
    ' 層 × ' +
    n.toLocaleString('ja-JP') +
    ' 段 × ' +
    j +
    ' 反復'
  );
}

export function surveyView(out, arc, params, id) {
  const s = arc.survey;
  const controls = box('surveyControls');
  const cards = box('surveyCards');
  const file = el('input');
  file.type = 'file';
  file.accept = '.csv,text/csv';
  file.hidden = true;
  const text = el('textarea');
  text.spellcheck = false;
  text.wrap = 'off';
  text.rows = 7;
  text.setAttribute('aria-label', '観測 CSV');
  const inputs = ['層数 m', '時間分割 n', '反復 j'].map((label, i) => {
    const fld = el('input');
    Object.assign(fld, {
      type: 'number',
      min: 1,
      max: i === 2 ? 32 : 1000000,
      step: 1,
      value: s.grid[i],
      required: true,
    });
    return fld;
  });
  const apply = el('button', 'この読みで復元');
  apply.type = 'submit';
  const status = el('span', null, 'surveyStatus');
  status.role = 'status';
  const saveNotice = el('span', null, 'surveySave');
  saveNotice.role = 'status';
  const chooser = action('CSV を読込', () => file.click());
  const original = action('保存時の読みに戻す', () => choose(current));
  const download = action('保存時の観測 CSV', () => {
    const name = 'arc-' + current + '.csv';
    downloadTable(download, name, () => id + '/' + name);
  });
  const form = h(
    'form',
    box('surveyFile', chooser, download, original),
    text,
    box(
      'surveyTarget',
      ...inputs.map((input, i) => h('label', ['層数 m', '時間分割 n', '反復 j'][i], input)),
      apply,
    ),
    el(
      'p',
      '読みの値と絶対誤差は十進数か分数で入力します。計算 3 では復元先と target 行の条件を合わせてください。別の観測に差し替えた結果はこの欄だけの試算です。',
    ),
  );
  const info = h('details', el('summary', '観測値と復元先を変更する'), form);
  info.className = 'surveyEdit';
  const joint = box('jointSurvey');
  const sample = action('相殺の例を試す', async () => {
    stale();
    const active = version;
    status.textContent = '例を読み込み中…';
    try {
      const { table } = await request('survey-example');
      if (active !== version || !shell.isConnected) return;
      text.value = table;
      inputs.forEach((x, i) => (x.value = [4, 8, 2][i]));
      form.requestSubmit();
    } catch (err) {
      if (active === version) status.textContent = '読み込めません。' + err.message;
    }
  });
  const calculate = action('この条件で同時推定', () => form.requestSubmit());
  const intro = box(
    'jointIntro',
    el('strong', '同時推定'),
    el('span', '全観測と加熱比の条件で誤差を絞り込む'),
    calculate,
    sample,
  );
  const shell = box('survey', controls, cards, status, saveNotice, intro, joint, info);
  out.append(shell);
  let current = 'mixed',
    version = 0;
  async function downloadTable(button, name, locate, archive = false) {
    const active = version;
    const currentView = () => active === version && button.isConnected;
    button.disabled = true;
    saveNotice.textContent = archive ? 'ZIP を確認中…' : 'CSV を確認中…';
    try {
      const get = async () => fetch(await locate(), { redirect: 'error' });
      let response = await get();
      // Another batch of submissions can evict even the just-issued URL.
      if (response.status === 404 && button !== download && currentView()) response = await get();
      const data = await checkedFile(response, archive);
      if (!currentView()) return;
      save(data, name);
      saveNotice.textContent = '';
    } catch (err) {
      if (!currentView()) return;
      saveNotice.textContent = '保存できません。' + err.message;
    } finally {
      if (button === download || active === version) button.disabled = false;
    }
  }
  function stale() {
    version++;
    intro.hidden = true;
    joint.hidden = true;
    joint.replaceChildren();
    saveNotice.textContent = '';
    apply.disabled = false;
    const download = cards.querySelector('button');
    if (download) download.disabled = true;
    cards.classList.add('surveyStale');
    status.textContent = '入力を変更しました。上の数値は更新前の結果です。';
    status.className = 'surveyStatus failed';
  }
  text.oninput = stale;
  for (const input of inputs) input.oninput = stale;
  function display(mode, result, time, manual, replay) {
    cards.classList.remove('surveyStale');
    for (const b of controls.children)
      b.setAttribute('aria-pressed', String(!manual && b.dataset.mode === mode));
    const left = el('div'),
      right = el('div');
    const meta = el('span', gridSummary(result.grid, time));
    left.append(
      box(
        'surveyHeading',
        el('strong', manual ? '読込・試算結果 · ' + modes[mode] : '保存条件での復元'),
        meta,
      ),
    );
    if (result.inconsistent.length) {
      left.append(
        el(
          'p',
          'モデルと矛盾　' +
            result.inconsistent.join('、') +
            '。下表は形式的な逆算値です。保証対象外です。',
          'arcWarning',
        ),
      );
    }
    left.append(ledger(result));
    const sum = el('strong', mode === 'stops' ? '三誤差の向きと大きさ' : '計算誤差の向きと大きさ');
    right.append(
      box('surveyHeading', sum, el('span', '← 負　 0　 正 →')),
      bars(result),
      ...(result.inconsistent.length ? [] : [badge('保存値の誤差上限の最大値', hi(result.saved_limit))]),
      el('p', protocol[mode]),
    );
    if (!manual) {
      const q = s.budget;
      if (Math.max(Math.abs(q.increment[0]), Math.abs(q.increment[1])) < q.size[0] * 1e-6) {
        right.append(
          el(
            'p',
            '相殺を検出　模擬観測の生成時、三項の絶対値の和は ' +
              lo(q.size) +
              ' 以上ですが、符号付きの和は [' +
              lo(q.increment) +
              ', ' +
              hi(q.increment) +
              '] です。',
            'surveyCancel',
          ),
        );
      }
      const list = el('details');
      list.append(el('summary', '使った読みと許容誤差'));
      for (const row of s.tables[mode].trim().split('\n').slice(1)) {
        const [k, , m, n, j, x, e] = row.split(',');
        list.append(
          badge(
            names[k] + (m ? '　' + m + ' 層 × ' + n + ' 段 × ' + j + ' 反復' : ''),
            x + ' ± ' + boundText(Number(e), true, 9),
          ),
        );
      }
      right.append(list);
    } else {
      if (!result.inconsistent.length) {
        const ok = result.compatibility.kind === 'compatible';
        right.append(
          el(
            'p',
            ok
              ? 'すべての測定区間と加熱条件を同時に満たす値があります。'
              : '係数の丸め幅が判定に影響するため、測定区間が両立するかは未確定です。',
            ok ? 'surveyConsistent' : 'arcWarning',
          ),
          el(
            'p',
            '復元は各読みが申告した誤差内にある場合の結果です。実際の装置への適合には物性と測定精度の確認が必要です。',
          ),
        );
        if (replay) {
          const button = action('復元結果の CSV を保存', () =>
            downloadTable(button, 'KASUMI-recovery.csv', replay),
          );
          right.append(button);
        }
      }
    }
    cards.replaceChildren(left, right);
  }
  function choose(mode) {
    current = mode;
    version++;
    intro.hidden = false;
    joint.hidden = true;
    joint.replaceChildren();
    apply.disabled = false;
    text.value = s.tables[mode];
    status.textContent = '';
    saveNotice.textContent = '';
    inputs.forEach((x, i) => (x.value = s.grid[i]));
    display(mode, { ...s.recovery[mode], grid: s.grid }, String(params.duration), false);
  }
  for (const [key, label] of Object.entries(modes)) {
    const b = action(label, () => choose(key));
    b.dataset.mode = key;
    controls.append(b);
  }
  controls.append(el('span', '比較計算 · 無次元'));
  file.onchange = async () => {
    const src = file.files?.[0];
    file.value = '';
    if (!src) return;
    stale();
    status.textContent = 'CSV を読み込み中…';
    const currentVersion = version;
    try {
      if (src.size > 16384) throw Error('16 KiB 以下の CSV を指定してください。');
      const raw = new TextDecoder('utf-8', { fatal: true }).decode(await src.arrayBuffer());
      if (currentVersion !== version) return;
      text.value = raw;
      stale();
      status.textContent = '読込完了 · 復元先を確認して「この読みで復元」を押してください。';
    } catch (err) {
      if (currentVersion !== version) return;
      status.className = 'surveyStatus failed';
      status.textContent = err.message + '　上の数値は更新前の結果です。';
    }
  };
  form.onsubmit = async (ev) => {
    ev.preventDefault();
    stale();
    apply.disabled = true;
    status.className = 'surveyStatus';
    status.textContent = '復元中…';
    const active = version;
    try {
      const grid = inputs.map((x) => x.valueAsNumber);
      if (!text.value.includes(',') || !/[\r\n]/.test(text.value))
        throw Error('測定 CSV の列名とデータ行を確認してください。');
      if (new TextEncoder().encode(text.value).length > 16384)
        throw Error('16 KiB 以下の CSV を指定してください。');
      const body = JSON.stringify(grid) + '\n' + text.value;
      const { result, time, download: url } = await request('survey', body);
      if (version !== active) return;
      // The server retains eight tables across all tabs. Reissue from the
      // submitted bytes and verify the complete result before acquiring a CSV.
      async function replay(packageFile = false) {
        const fresh = await request('survey', body);
        const endpoint = packageFile ? fresh.bundle : fresh.download;
        if (!endpoint || fresh.time !== time || JSON.stringify(fresh.result) !== JSON.stringify(result))
          throw Error('表示中の結果と一致しません。もう一度復元してください。');
        return endpoint;
      }
      display(result.mode, result, time, true, url && replay);
      const pack = action('CSV と証明を保存 · ZIP', () =>
        downloadTable(pack, 'KASUMI-survey.zip', () => replay(true), true),
      );
      intro.hidden = true;
      joint.hidden = false;
      joint.replaceChildren(
        box('surveyHeading', el('strong', '全観測を使った同時推定'), pack),
        prices(result),
      );
      status.className = 'surveyStatus' + (result.inconsistent.length ? ' failed' : '');
      status.textContent = result.inconsistent.length
        ? '入力した読みがモデルと矛盾しています。'
        : '上の結果を更新しました。';
      cards.scrollIntoView({ block: 'start' });
    } catch (err) {
      if (version !== active) return;
      status.className = 'surveyStatus failed';
      status.textContent = err.message + '　上の数値は更新前の結果です。';
    } finally {
      if (active === version) apply.disabled = false;
    }
  };
  choose('mixed');
  shell.append(
    el(
      'p',
      '表示した誤差上限には入力の不確かさと丸めを含みます。対象は同じ物理収支に合わせた二成分の比較計算で、三次元全場の離散化誤差は含みません。',
    ),
  );
}
