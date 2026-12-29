import { $, el, h, setText, show, units, fmt, powers, boundText, request, icon, clamp } from './util.js';
import { term, tabThumb, slide } from './ui.js';
import { visible, labelFor, choice } from './input.js';
import { balanceView, inferenceView, errorView, sensorView } from './impact.js';
import { si, headline, termOf, shortName, advice, celsius, checkGroups, checkName, graphName, axisName, firstGraph } from './guide.js';
import { chart } from './charts.js';
import { arcView, arcBounds } from './arc.js';

const names = {
  arc: ['total_center', 'total_radius', 'work_center', 'entropy'],
  impact: ['total', 'shock', 'error', 'analytic_cap'],
  aero: ['fx', 'tap', 'cd', 'cl', 'fy', 'fz', 'cells'],
  pipe: ['dp', 'flow', 'pump', 'dp_gap', 'darcy'],
  thermal: ['heat', 'tout', 'max_P2', 'dp', 'qvisc', 'flow', 'cells'],
  shock: ['heat', 'beta', 'p2', 'T2', 'shock_speed', 'p_peak', 'front', 'interaction', 'load', 'steps'],
  water: ['wall_peak', 'peak_time', 'level_peak', 'probe_peak', 'wall', 'steps'],
};
function reading(value, label, prec) {
  if (label.includes('上限')) return powers(boundText(value, true, prec));
  if (label.includes('下限')) return powers(boundText(value, false, prec));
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
// The boxes under the figure show four digits and use prefixes in place of
// powers of ten (11.16 mN). The exact value is in the hint and in every file.
const prefixed = /^(N|W|J|Pa|m|s)(\/m²?)?$/;
function friendly(value, label, unit) {
  const text = label.includes('識別区間の中点') ? fmt(value, 4) : reading(value, label, 4),
    size = Math.abs(value);
  if (/[上下]限|補正|推定|分離/.test(label) || !size || !Number.isFinite(value)) return [text, unit];
  if (unit === 'm³/s' && size < 0.1) return friendly(value * 1000, label, 'L/s');
  if (unit === '%' && size < 1e-9) return ['≈0', unit];
  if (prefixed.test(unit) && (size < 0.1 || size >= 1e4)) {
    const s = si(value, unit, 4),
      i = s.lastIndexOf(' ');
    if (!s.includes('×')) return [s.slice(0, i), s.slice(i + 1)];
  }
  return [text, unit];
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
// Every saved quantity as one line. Hovering shows all digits.
function measures(metrics, model) {
  const list = el('div', null, 'values');
  for (const [id, name, unit, value] of metrics) {
    // The plain name first where there is one, then the name in the files.
    const plain = model && shortName(model, id, name).split('|')[0],
      label = el('span', plain || name);
    if (plain && plain !== name) label.append(el('small', name));
    const line = h('div', label, el('b', reading(value, name, 6) + units(unit)));
    line.title = value + units(unit);
    list.append(line);
  }
  return list;
}

// One check: a mark, plain words, how much of the allowance is used, and the
// limit. A yes-or-no check has no number worth reading.
function check([label, value, op, limit, unit]) {
  const [group, name] = checkName(label);
  const pass = op === '<=' ? value <= limit : value >= limit;
  const plain = op === '>=' && limit === 1 && (value === 0 || value === 1);
  const line = h('div', icon(pass ? 'check' : 'info'), el('span', name));
  line.className = 'check' + (pass ? '' : ' miss');
  const digits = pass ? 2 : 3;
  if (plain) line.append(el('b', pass ? '確認できた' : '確認できない'));
  else {
    line.append(
      el('b', (value === 0 ? '0' : fmt(value, digits)) + units(unit)),
      el('small', fmt(limit) + units(unit) + (op === '<=' ? ' 以下' : ' 以上')),
    );
    if (group === 'truth' && op === '<=') {
      const used = el('i');
      used.style.setProperty('--used', clamp((100 * value) / limit, 0, 100) + '%');
      line.append(used);
    }
  }
  line.dataset.tip = label + '　' + String(value) + units(unit);
  return [group, line];
}
function checks(data, model) {
  const q = data.quality,
    out = $('panel');
  const groups = Object.fromEntries(Object.entries(checkGroups).map(([k, [title, sub]]) => {
    const box = h('section', h('h3', title, el('small', sub)));
    return [k, box];
  }));
  for (const row of data.checks) {
    const [group, line] = check(row);
    groups[group].append(line);
  }
  out.append(
    el(
      'p',
      q.passed
        ? q.count + ' 件すべてが基準に収まりました。計算の手続きが正しいことを示すもので、設計に使うときは実験や細かさの違いも確かめてください。'
        : q.missed.length + ' 件が基準に届いていません。' + advice(model, q.missed),
      'lead',
    ),
  );
  const box = el('div', null, 'checks');
  box.append(...Object.values(groups).filter((g) => g.children.length > 1));
  out.append(box);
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
        '保存した時刻での、壁を押す力と計測点の圧力について、計算の残りがどれだけあり得るかを示します。保存していない時刻の最大値や、計算の目の粗さによる誤差は含みません。',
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
        '余分に熱くなった量を、衝撃波によるものと、計算の手続きによるものに分けています。衝撃波の位置など、全体の誤差に上限を付けるものではありません。',
        'scope',
      ),
      measures(
        data.metrics.filter((a) =>
          /heat|edge|merge|flux|blend|coupling|cold|projection|stage|discrete|interaction/.test(a[0]),
        ),
      ),
    );
  } else {
    out.append(
      el(
        'p',
        'ここで上限を保証しているのは、圧力を合わせる計算の残りだけです。計算の目の粗さや、物の性質の違いによる誤差は含みません。',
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
            powers(boundText(lo, false, 6) + ' 〜 ' + boundText(hi, true, 6)),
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
        table([['方向と評価段階'], ['無次元の区間', true], ['符号'], ['絶対誤差の上限', true]], rows),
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

export class Results {
  constructor(hooks = {}) {
    this.hooks = hooks;
    this.resize = new ResizeObserver(() => this.chart());
    this.buttons = document.querySelectorAll('#tabs button');
    for (const b of this.buttons) b.onclick = () => this.select(b.dataset.tab);
    tabThumb($('tabs'));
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
    this.time = null;
    const words = headline(row, data);
    setText('headline', words.title);
    setText('detail', words.text);
    $('summary').replaceChildren();
    const seen = new Set();
    for (const id of [...names[model], ...data.metrics.map((r) => r[0])]) {
      const m = data.metrics.find((r) => r[0] === id);
      if (!m || seen.has(id)) continue;
      const [, name, unit, value] = m,
        note = termOf(model, id);
      const [plain, aside] = shortName(model, id, name).split('|');
      const label = h('span', el('span', plain));
      if (aside) label.append(el('small', aside));
      if (note) label.append(term(note));
      const warm = unit === 'K';
      const [number, as] = warm ? [fmt(celsius(value), 4), '℃'] : friendly(value, name, unit);
      const tail = as === '1' || as === '°' ? '' : (as === 's' ? '秒' : as) + (warm ? '（' + fmt(value, 4) + ' K）' : '');
      const box = h('div', label, h('strong', number + (as === '°' ? as : ''), el('small', tail)));
      box.className = 'measure';
      box.title = name + '　' + value + units(unit);
      $('summary').append(box);
      seen.add(id);
      if (seen.size === 4) break;
    }
    const q = data.quality;
    this.verdict(q, model);
    setText('badge', q.passed ? q.count + ' 件に合格' : q.missed.length + ' 件が未達');
    $('badge').className = q.passed ? 'ok' : 'warn';
    setText('method', data.method);
    setText('verified', '');
    $('verify').disabled = false;
    for (const b of this.buttons) {
      if (b.dataset.tab === 'arc') b.hidden = !data.arc;
      if (['impact', 'inference', 'sensors'].includes(b.dataset.tab)) b.hidden = !data.impact;
    }
    const tab =
      data.arc && data.quality.passed
        ? 'arc'
        : !data.impact
          ? data.quality.passed && data.curves.length
            ? 'graphs'
            : 'checks'
          : data.quality.passed
            ? 'impact'
            : data.impact.recovery.feasibility !== 'confirmed'
              ? 'inference'
              : data.impact.sensors.status !== 'positive'
                ? 'sensors'
                : 'checks';
    this.select(tab);
  }
  // Whether the result met its checks, next to the sentence about it.
  verdict(q, model) {
    const old = $('say').querySelector('.verdict');
    old?.remove();
    const box = h(
      'button',
      icon(q.passed ? 'check' : 'info'),
      el('span', q.passed ? '検査 ' + q.count + ' 件すべてに合格' : '検査 ' + q.missed.length + ' 件が未達'),
    );
    box.className = 'verdict ' + (q.passed ? 'ok' : 'warn');
    box.dataset.tip = q.passed ? '何を確かめたかを見ます' : advice(model, q.missed);
    box.onclick = () => {
      this.select('checks');
      $('tabs').scrollIntoView({ behavior: 'smooth', block: 'start' });
    };
    $('say').append(box);
    const finer = !q.passed && this.hooks.finer?.(this.row);
    show('finer', Boolean(finer));
    if (finer) $('finer').onclick = finer;
  }
  // Follow the time shown in the figure on curves plotted against time.
  follow(t) {
    this.time = t;
    this.chart();
  }
  chart(cursor = null) {
    if (!this.canvas?.isConnected) return;
    const curve = this.data.curves[this.graph],
      item = { ...curve, x: axisName(curve.x), y: axisName(curve.y) };
    chart(this.canvas, item, { cursor, time: /時刻|時間/.test(item.x) ? this.time : null });
  }
  select(key) {
    const data = this.data,
      model = this.row.case.model,
      out = $('panel');
    this.resize.disconnect();
    for (const b of this.buttons) {
      b.classList.toggle('on', b.dataset.tab === key);
      b.setAttribute('aria-selected', String(b.dataset.tab === key));
    }
    slide($('tabs'));
    out.replaceChildren();
    if (key === 'arc') arcView(out, data.arc, this.row.case.parameters);
    if (key === 'impact') balanceView(out, data);
    if (key === 'sensors') sensorView(out, data.impact);
    if (key === 'inference') inferenceView(out, data.impact, this.row.case.parameters);
    if (key === 'metrics') out.append(measures(data.metrics, model));
    if (key === 'checks') checks(data, model);
    if (key === 'bound') bounds(data, model);
    if (key === 'scope') {
      out.append(el('p', data.scope, 'scope'), h('ul', ...data.notes.map((n) => el('li', n))));
      if (data.reference) out.append(el('p', '参照先　' + data.reference));
      out.append(
        el(
          'p',
          (data.arc || data.impact
            ? '図の色と、指した所の値は、表示用に倍精度で標本化しています。'
            : '図の色と、指した所の値は、表示用の単精度データです。') +
            '色の範囲は断面や時刻ごとに変わります。元の場と条件は「結果一式」に入っています。',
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
      this.graph = firstGraph(data.curves);
      const picks = el('div', null, 'picks');
      picks.setAttribute('role', 'group');
      picks.setAttribute('aria-label', 'グラフを選ぶ');
      data.curves.forEach((r, i) => {
        const b = el('button', graphName(r.title));
        b.type = 'button';
        b.dataset.tip = r.title;
        b.setAttribute('aria-pressed', String(i === this.graph));
        b.onclick = () => {
          this.graph = i;
          for (const o of picks.children) o.setAttribute('aria-pressed', String(o === b));
          this.chart();
        };
        picks.append(b);
      });
      const canvas = (this.canvas = el('canvas'));
      canvas.id = 'curve';
      if (data.curves.length > 1) out.append(picks);
      out.append(canvas);
      this.resize.observe(canvas);
      canvas.onpointermove = (e) => this.chart(e.offsetX);
      canvas.onpointerleave = () => this.chart();
      this.chart();
    }
  }
}
