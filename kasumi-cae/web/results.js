import { $, el, h, setText, show, units, fmt, boundText, option, ctx2d, request } from './util.js';

import { visible, labelFor, choice } from './input.js';

import { balanceView, inferenceView, errorView, sensorView } from './impact.js';

import { arcView, arcBounds } from './arc.js';
import { surveyView } from './survey.js';

import { attachGrid, gridDetail } from './coupled.js';

const names = {
  coupled: ['total', 'heat_bound', 'stopped', 'net_error'],
  arc: ['total', 'work', 'total_radius', 'entropy'],
  impact: ['total', 'shock', 'error', 'analytic_cap'],
  aero: ['cd', 'cl', 'tap', 'fx', 'fy', 'fz', 'cells'],
  pipe: ['dp', 'flow', 'pump', 'dp_gap', 'darcy'],
  thermal: ['heat', 'tout', 'max_P2', 'qvisc', 'dp', 'flow', 'cells'],
  shock: [
    'heat',
    'beta',
    'p2',
    'T2',
    'shock_speed',
    'p_peak',
    'front',
    'interaction',
    'load',
    'steps',
  ],
  water: ['wall_peak', 'peak_time', 'level_peak', 'probe_peak', 'wall', 'steps'],
};
function reading(value, label, prec) {
  if (label.includes('上限')) return boundText(value, true, prec);
  if (label.includes('下限')) return boundText(value, false, prec);
  if (
    [
      '識別区間の中点',
      '補正後の読み',
      '数値処理後の読み',
      '入射加熱の推定値',
      '二物性を分離できる誤差',
    ].some((k) => label.includes(k))
  )
    return String(value);
  return fmt(value, prec);
}

const numeric = (value, unit = '', prec = 8, label = '') => {
  const td = el('td', reading(value, label, prec) + units(unit), 'numeric');
  td.title = String(value) + units(unit);
  return td;
};
const tag = (text, style) => el('span', text, 'tag ' + style);
function table(headers, rows) {
  const head = el('tr');
  for (const [title, side] of headers) {
    const th = el('th', title);
    if (side) th.style.textAlign = 'right';
    head.append(th);
  }
  const wrap = h('div', h('table', h('thead', head), h('tbody', ...rows)));
  wrap.className = 'tableWrap';
  return wrap;
}
function measures(metrics) {
  return table(
    [['項目'], ['値', true]],
    metrics.map((row) =>
      h('tr', el('td', row[1], 'metricName'), numeric(row[3], row[2], 10, row[1])),
    ),
  );
}

function checks(data) {
  const rows = data.checks.map(([label, value, op, limit, unit]) => {
    const pass = op === '<=' ? value <= limit : value >= limit;
    const tr = h(
      'tr',
      el('td', label),
      numeric(value, unit, 8, label),
      el('td', (op === '<=' ? '≤ ' : '≥ ') + fmt(limit) + units(unit), 'numeric'),
      h('td', tag(pass ? '達成' : '未達', pass ? 'ok' : 'warn')),
    );
    if (!pass) tr.className = 'miss';
    return tr;
  });
  const q = data.quality;
  const intro = q.passed
    ? 'この例に設定した全検査を通過しました。'
    : data.coupled
      ? '未達の検査があります。反復数、時間分割、微小変形の範囲を確認してください。'
      : data.arc
        ? '未達の検査があります。固体の材料安定性を保証する時間と観測時間を確認してください。'
        : '未達の検査があります。境界条件と格子を見直し、再計算してください。';
  $('panel').append(
    el('p', intro + ' 設計への適用可否は、実験・格子依存性も含めて判断してください。'),
    table([['検査項目'], ['計算値', true], ['基準', true], ['判定']], rows),
  );
}

function bounds(data, model) {
  const out = $('panel');
  if (model === 'arc') {
    arcBounds(out, data.arc);
  } else if (model === 'impact') {
    errorView(out, data.impact);
  } else if (model === 'water') {
    out.append(
      el(
        'p',
        '保存した時間刻みの圧力補正、壁面荷重と計測点の圧力についての検査です。未観測の時刻の最大値や連続解の不確かさは含みません。',
        'scope',
      ),
      measures(
        data.metrics.filter((a) =>
          /error|wall_reorder|centre|moment|peak_combined|lower|upper/.test(a[0]),
        ),
      ),
    );
  } else if (model === 'shock') {
    out.append(
      el(
        'p',
        'この計算での過剰内部エネルギーと、混合・補正操作に帰属する量を分けています。連続解の熱や衝撃波位置の総誤差には上限を付けていません。',
        'scope',
      ),
      measures(
        data.metrics.filter((a) =>
          /heat|edge|merge|flux|blend|coupling|cold|projection|stage|discrete|interaction/.test(
            a[0],
          ),
        ),
      ),
    );
  } else {
    out.append(
      el(
        'p',
        '参照解を使わず、保存した場に対する圧力補正を検査します。格子・物性・非線形反復を含む総誤差は対象外です。',
        'scope',
      ),
      measures(
        data.metrics.filter((a) =>
          /^(projection_bound|energy_lo|energy_hi|p2_input|p2_actual)$/.test(a[0]),
        ),
      ),
    );
    if (data.temperature_range) {
      out.append(
        el('h3', '二次要素内の温度範囲'),
        el(
          'p',
          '格子点間を含む温度分布を検査します。温度上昇と設定温度の和、書出し用の節点温度を使った場の両方が入る区間です。',
        ),
        measures(data.metrics.filter((a) => ['min_P2', 'max_P2'].includes(a[0]))),
      );
    }
    const axes = Object.keys(data.recovered);
    if (axes.length) {
      const rows = [];
      for (const axis of axes)
        for (const [prefix, label] of [
          ['', '保存流量'],
          ['lift_', '差分の丸めを含む'],
          ['p2_', '面積分と差分を含む'],
        ]) {
          const key = prefix + 'force_' + axis;
          const [lo, hi] = data.certificate[key],
            m = data.metrics.find((r) => r[0] === key);
          const s = lo > 0 ? '正' : hi < 0 ? '負' : lo === 0 && hi === 0 ? '零' : '未定';
          const interval = el(
            'td',
            boundText(lo, false, 6) + ' 〜 ' + boundText(hi, true, 6),
            'numeric',
          );
          interval.title = String(lo) + ' 〜 ' + String(hi);
          rows.push(
            h(
              'tr',
              el('td', axis + '  ·  ' + label),
              interval,
              h('td', tag(s, s === '未定' ? 'warn' : 'note')),
              numeric(m[3], m[2], 8, m[1]),
            ),
          );
        }
      out.append(
        el('h3', '圧力補正に由来する反力の差'),
        el(
          'p',
          '符号は適用値から理想値を引いた向きです。最初の2行は保存した面流量、3行目は二次要素の厳密な面積分を基準にします。区間は外側へ、上限は切り上げて表示します。',
        ),
        table(
          [['方向と評価段階'], ['無次元の区間', true], ['符号'], ['絶対誤差の上限', true]],
          rows,
        ),
      );
      out.append(
        el('h3', '理想補正による移流反力の寄与'),
        el(
          'p',
          '二次要素の速度を固定し、補正で加わる一項だけを復元します。区間全体の丸め先が確定した値を表示します。16進数は倍精度値の表現です。',
        ),
        table(
          [['成分'], ['適用した寄与', true], ['理想補正の寄与', true]],
          axes.map((k) => {
            const r = data.recovered[k],
              unit = data.dim === 3 ? 'N' : 'N/m';
            const td = el(
              'td',
              r.ideal_hex ? String(r.value) + ' ' + unit : '丸め先が未確定',
              'numeric',
            );
            if (r.ideal_hex) td.append(el('small', r.ideal_hex));
            return h('tr', el('td', k), el('td', r.written_hex || '未確定', 'numeric'), td);
          }),
        ),
      );
      if (axes.every((k) => data.recovered[k].nearest?.state === 'nearest')) {
        const count = data.recovered[axes[0]].nearest.count;
        out.append(
          el('h3', '中点での丸め方に対する感度'),
          el(
            'p',
            count === 0
              ? '差が隣り合う倍精度値の中点に来る面はありません。各面の最近接値は一意です。'
              : '面流量の差がちょうど中点に来る面は ' +
                  count +
                  ' 面です。保存された選択から、結果が変わる最少の面数を成分別に示します。対象は上の反力寄与だけです。',
          ),
        );
        if (count)
          out.append(
            table(
              [['成分'], ['最終丸め値の変化'], ['理想値に対する誤差の符号反転']],
              axes.map((k) => {
                const z = data.recovered[k].nearest;
                return h(
                  'tr',
                  el('td', k),
                  threshold(z.word, '変化なし'),
                  threshold(z.reversal, '反転なし'),
                );
              }),
            ),
            el(
              'p',
              '各面の最近接値の一方を選び、寄与を正確に足して最後に一度だけ丸めます。符号はこの最後の丸め前に判定します。面番号は結果一式の配列で 0 始まりです。変更例は report.json に保存します。',
            ),
          );
      }
    }
    out.append(
      el(
        'p',
        '結果一式の projection.json と moments.json に再検査用の整数を収録しています。物体がある計算の厳密な復元区間は report.json にあります。',
      ),
    );
  }
}

function threshold(decision, end) {
  if (!decision || decision.state === 'unknown') return el('td', '未確定');
  if (decision.state === 'stable') return el('td', end);
  const ids = decision.faces;
  const td = el('td', decision.minimum + ' 面');
  const preview = ids.slice(0, 5).join('、') + (ids.length > 5 ? ' ほか' : '');
  td.append(el('small', '面番号 ' + preview));
  if (decision.hex) td.title = '変更後　' + decision.hex;
  return td;
}

function drawChart(canvas, item, cursor = null) {
  const { c, w, h } = ctx2d(canvas);
  if (w < 140 || !item?.data.length) return;
  const curves = item.data;
  let min = Infinity,
    max = -Infinity,
    lo = Infinity,
    hi = -Infinity;
  for (const [a, b] of curves) {
    min = Math.min(min, a);
    max = Math.max(max, a);
    lo = Math.min(lo, b);
    hi = Math.max(hi, b);
  }
  const equal = lo === hi;
  if (equal) {
    const pad = Math.abs(lo) * 0.1 || 1;
    lo -= pad;
    hi += pad;
  }
  if (min === max) {
    min--;
    max++;
  }
  const left = 88,
    right = w - 26,
    top = 33,
    bottom = h - 43;
  const X = (a) => left + ((a - min) / (max - min)) * (right - left),
    Y = (b) => bottom - ((b - lo) / (hi - lo)) * (bottom - top);
  c.font = '11px system-ui';
  c.fillStyle = '#516971';
  c.strokeStyle = '#dce5e5';
  c.lineWidth = 1;
  c.textAlign = 'left';
  c.fillText(item.y, 3, 17);
  c.textAlign = 'center';
  c.fillText(item.x, (left + right) / 2, h - 3);
  c.font = '11px Menlo,monospace';
  for (let i = 0; i <= 4; i++) {
    const a = min + ((max - min) * i) / 4,
      b = lo + ((hi - lo) * i) / 4;
    c.textAlign = 'right';
    c.fillText(fmt(b, 4), left - 9, Y(b) + 3);
    c.beginPath();
    c.moveTo(left, Y(b));
    c.lineTo(right, Y(b));
    c.stroke();
    if (w > 430 || i % 2 === 0) {
      c.textAlign = 'center';
      c.fillText(fmt(a, 4), X(a), bottom + 18);
    }
  }
  c.beginPath();
  c.lineWidth = 2;
  c.strokeStyle = '#007d70';
  for (const [a, b] of curves) c.lineTo(X(a), Y(b));
  c.stroke();
  let picked = curves[0],
    distance = Infinity;
  for (const [a, b] of curves) {
    if (curves.length < 35) {
      c.fillStyle = '#007d70';
      c.beginPath();
      c.arc(X(a), Y(b), 2.5, 0, Math.PI * 2);
      c.fill();
    }
    if (cursor !== null && Math.abs(X(a) - cursor) < distance) {
      distance = Math.abs(X(a) - cursor);
      picked = [a, b];
    }
  }
  if (cursor !== null) {
    const [a, b] = picked;
    c.fillStyle = '#c8622d';
    c.beginPath();
    c.arc(X(a), Y(b), 4.5, 0, Math.PI * 2);
    c.fill();
    c.textAlign = 'right';
    c.fillText(fmt(a, 6) + '  •  ' + fmt(b, 7), right, 17);
  }
}

export class Results {
  constructor() {
    this.resize = new ResizeObserver(() => this.chart());
    this.buttons = document.querySelectorAll('#tabs button');
    for (const b of this.buttons) b.onclick = () => this.select(b.dataset.tab);
    $('verify').onclick = async () => {
      const row = this.row;
      setText('verified', 'ファイルと計算記録を照合しています…');
      $('verify').disabled = true;
      try {
        const result = await request(row.id + '/verify');
        if (this.row !== row) return;
        setText(
          'verified',
          result.files +
            ' ファイルが記録と一致' +
            (result.graph ? ' · 2種類の圧力補正を再検査済み' : '') +
            (result.impact || result.arc ? ' · 区間と全時刻の場を再計算済み' : '') +
            (result.coupled ? ' · 三相格子と収支と保存場をCAEで再計算済み' : '') +
            (result.same_sources ? '' : ' · 計算時からソースに変更あり'),
        );
      } catch (err) {
        if (this.row === row) setText('verified', '検証失敗　' + err.message);
      } finally {
        if (this.row === row) $('verify').disabled = false;
      }
    };
  }
  show(row, data, spec) {
    this.row = row;
    this.data = data;
    this.spec = spec;
    const model = row.case.model;
    $('summary').replaceChildren();
    const seen = new Set();
    for (const id of [...names[model], ...data.metrics.map((r) => r[0])]) {
      const m = data.metrics.find((r) => r[0] === id);
      if (!m || seen.has(id)) continue;
      const [, name, unit, value] = m;
      const box = h(
        'div',
        el('span', name),
        h('strong', reading(value, name, 6), el('small', unit)),
      );
      box.className = 'measure';
      box.title = name + '　' + value + units(unit);
      $('summary').append(box);
      seen.add(id);
      if (seen.size === 4) break;
    }
    attachGrid(data);
    const q = data.quality;
    setText('badge', q.passed ? q.count + ' 件達成' : q.missed.length + ' 件未達');
    $('badge').className = q.passed ? 'ok' : 'warn';
    setText('method', data.method);
    setText('verified', '');
    $('verify').disabled = false;
    for (const b of this.buttons) {
      if (['coupled', 'encounter'].includes(b.dataset.tab)) b.hidden = !data.coupled;
      if (b.dataset.tab === 'arc') b.hidden = !data.arc;
      if (b.dataset.tab === 'survey') b.hidden = !data.arc?.survey;
      if (['impact', 'inference', 'sensors'].includes(b.dataset.tab)) b.hidden = !data.impact;
    }
    if (data.coupled) {
      this.select(data.quality.passed ? 'coupled' : 'checks');
      return;
    }
    const tab =
      data.arc && data.quality.passed
        ? 'arc'
        : !data.impact
          ? 'checks'
          : data.quality.passed
            ? 'impact'
            : data.impact.recovery.feasibility !== 'confirmed'
              ? 'inference'
              : data.impact.sensors.status !== 'positive'
                ? 'sensors'
                : 'checks';
    this.select(tab);
  }
  chart(cursor) {
    if (this.canvas?.isConnected) drawChart(this.canvas, this.data.curves[this.pick.value], cursor);
  }
  select(key) {
    const data = this.data,
      model = this.row.case.model,
      out = $('panel');
    this.resize.disconnect();
    for (const b of this.buttons) b.classList.toggle('on', b.dataset.tab === key);
    out.replaceChildren();
    if (key === 'arc') arcView(out, data.arc, this.row.case.parameters);
    if (key === 'survey') surveyView(out, data.arc, this.row.case.parameters, this.row.id);
    if (key === 'impact') balanceView(out, data);
    if (key === 'sensors') sensorView(out, data.impact);
    if (key === 'inference') inferenceView(out, data.impact, this.row.case.parameters);
    if (key === 'metrics') out.append(measures(data.metrics));
    if (key === 'checks') checks(data);
    if (data.coupled && ['coupled', 'bound', 'encounter'].includes(key))
      gridDetail(out, data.coupled, this.row.id, key);
    else if (key === 'bound') bounds(data, model);
    if (key === 'scope') {
      out.append(el('p', data.scope, 'scope'), h('ul', ...data.notes.map((n) => el('li', n))));
      if (data.reference) out.append(el('p', '参照先　' + data.reference));
      out.append(
        el(
          'p',
          (data.arc || data.impact || data.coupled
            ? '色とカーソル値は表示用に倍精度で標本化しています。'
            : '色とカーソル値は表示用の単精度データです。') +
            '各断面・時刻で凡例を更新します。元の場と条件は結果一式に含まれます。',
        ),
      );
    }
    if (key === 'config') {
      const cfg = this.row.case;
      out.append(
        el(
          'p',
          '保存時刻 ' + new Date(cfg.created).toLocaleString('ja-JP') + '　' + (cfg.geometry || ''),
        ),
      );
      out.append(
        table(
          [['計算に使用した項目'], ['設定', true]],
          this.spec.parameters
            .filter(([k]) => visible(cfg.model, k, cfg.parameters))
            .map(([k, label, unit, , lo]) => {
              const v = cfg.parameters[k];
              return h(
                'tr',
                el('td', labelFor(k, label, cfg.parameters)),
                el('td', choice(k, v, lo, unit)),
              );
            }),
        ),
      );
    }
    if (key === 'graphs') {
      if (!data.curves.length) {
        out.append(el('p', 'この解析にはグラフがありません。'));
        return;
      }
      const pick = (this.pick = el('select'));
      pick.setAttribute('aria-label', 'グラフを選択');
      data.curves.forEach((r, i) => option(pick, r.title, i));
      const canvas = (this.canvas = el('canvas'));
      canvas.id = 'curve';
      out.append(pick, canvas);
      this.resize.observe(canvas);
      pick.onchange = () => this.chart();
      canvas.onpointermove = (e) => this.chart(e.offsetX);
      canvas.onpointerleave = () => this.chart();
      this.chart();
    }
  }
}
