// Interface parts: segmented controls, selects, sliders, popovers, hints.
import { $, el, h, icon, clamp } from './util.js';

// ---- segmented control with a sliding thumb -------------------------------
export function segmented(box, options, value, onpick) {
  const thumb = el('span', null, 'thumb');
  const buttons = options.map(([key, label, mark]) => {
    const b = el('button', null);
    b.type = 'button';
    if (mark) b.append(icon(mark));
    if (label) b.append(el('span', label));
    b.dataset.key = key;
    b.onclick = () => {
      set(key);
      onpick(key);
    };
    return b;
  });
  box.replaceChildren(thumb, ...buttons);
  const set = (key) => {
    for (const b of buttons) b.setAttribute('aria-pressed', String(b.dataset.key === String(key)));
    slide(box);
  };
  set(value);
  watchThumb.observe(box);
  return { set, buttons, box };
}
export function slide(box) {
  const on = box.querySelector('[aria-pressed="true"], .on'),
    thumb = box.querySelector('.thumb');
  if (!thumb) return;
  if (!on || !on.offsetWidth) {
    thumb.style.opacity = 0;
    return;
  }
  thumb.style.opacity = 1;
  thumb.style.width = on.offsetWidth + 'px';
  thumb.style.height = on.offsetHeight + 'px';
  thumb.style.transform = 'translate(' + on.offsetLeft + 'px,' + on.offsetTop + 'px)';
}
const watchThumb = new ResizeObserver((list) => list.forEach((e) => slide(e.target)));
export function tabThumb(box) {
  box.prepend(el('span', null, 'thumb'));
  watchThumb.observe(box);
}

// ---- select: the native element keeps the value and the keyboard ----------
const native = Object.getOwnPropertyDescriptor(HTMLSelectElement.prototype, 'value');
export function pretty(select) {
  if (select.closest('.sel')) return;
  const wrap = el('span', null, 'sel'),
    text = el('span', null, 'selText');
  select.replaceWith(wrap);
  wrap.append(text, icon('chevron'), select);
  const show = () => {
    const pick = select.selectedOptions[0];
    text.textContent = pick ? pick.textContent : '';
    wrap.classList.toggle('off', select.disabled);
  };
  Object.defineProperty(select, 'value', {
    configurable: true,
    get: () => native.get.call(select),
    set: (v) => {
      native.set.call(select, v);
      show();
    },
  });
  select.addEventListener('change', show);
  select.addEventListener('input', show);
  new MutationObserver(show).observe(select, { childList: true, attributes: true, attributeFilter: ['disabled'] });
  const open = () => {
    if (select.disabled) return;
    const list = el('div', null, 'options');
    list.setAttribute('role', 'listbox');
    let at = select.selectedIndex;
    const rows = [...select.options].map((o, i) => {
      const b = el('button', null, 'option');
      b.type = 'button';
      b.setAttribute('role', 'option');
      b.append(el('span', o.textContent), icon('check'));
      b.disabled = o.disabled;
      b.onclick = () => take(i);
      b.onpointermove = () => mark(i);
      list.append(b);
      return b;
    });
    const mark = (i) => {
      at = clamp(i, 0, rows.length - 1);
      rows.forEach((r, k) => {
        r.classList.toggle('at', k === at);
        r.setAttribute('aria-selected', String(k === select.selectedIndex));
      });
      rows[at]?.scrollIntoView({ block: 'nearest' });
    };
    const take = (i) => {
      box.close();
      select.focus();
      if (i === select.selectedIndex) return;
      select.selectedIndex = i;
      show();
      select.dispatchEvent(new Event('input', { bubbles: true }));
      select.dispatchEvent(new Event('change', { bubbles: true }));
    };
    const box = popover(wrap, list, { width: true });
    mark(at);
    let typed = '',
      clear;
    box.keys = (e) => {
      const go = { ArrowDown: at + 1, ArrowUp: at - 1, Home: 0, End: rows.length - 1 }[e.key];
      if (go != null) mark(go);
      else if (e.key === 'Enter' || e.key === ' ') take(at);
      else if (e.key.length === 1) {
        clearTimeout(clear);
        clear = setTimeout(() => (typed = ''), 600);
        typed += e.key;
        const i = [...select.options].findIndex((o) => o.textContent.startsWith(typed));
        if (i >= 0) mark(i);
      } else return;
      e.preventDefault();
      e.stopPropagation();
    };
  };
  wrap.addEventListener('pointerdown', (e) => {
    if (e.button) return;
    e.preventDefault();
    if (current?.anchor === wrap) return current.close();
    open();
  });
  wrap.addEventListener('click', (e) => e.preventDefault());
  select.addEventListener('keydown', (e) => {
    if (current?.anchor === wrap) return;
    if (['ArrowDown', 'ArrowUp', 'Enter', ' '].includes(e.key)) {
      e.preventDefault();
      open();
    }
  });
  show();
}

// ---- popover --------------------------------------------------------------
let current = null;
export function popover(anchor, content, { width = false, side = 'auto' } = {}) {
  current?.close();
  const box = el('div', null, 'pop');
  box.append(content);
  const host = anchor.closest('dialog[open], .full') || document.body;
  host.append(box);
  const place = () => {
    const a = anchor.getBoundingClientRect(),
      W = innerWidth,
      H = innerHeight;
    if (width) box.style.minWidth = a.width + 'px';
    const b = { w: box.offsetWidth, h: box.offsetHeight };
    const below = side !== 'up' && (a.bottom + b.h + 14 < H || a.top < H - a.bottom);
    const x = clamp(a.left + (width ? 0 : a.width / 2 - b.w / 2), 8, Math.max(8, W - b.w - 8));
    box.style.maxHeight = (below ? H - a.bottom - 16 : a.top - 16) + 'px';
    const y = below ? a.bottom + 6 : Math.max(8, a.top - 6 - Math.min(b.h, a.top - 16));
    box.style.left = x + 'px';
    box.style.top = y + 'px';
    box.style.transformOrigin = clamp(a.left + a.width / 2 - x, 0, b.w) + 'px ' + (below ? '0' : '100%');
  };
  place();
  requestAnimationFrame(() => box.classList.add('in'));
  const handle = {
    anchor,
    box,
    place,
    keys: null,
    close() {
      if (current !== handle) return;
      current = null;
      removeEventListener('pointerdown', away, true);
      removeEventListener('keydown', key, true);
      removeEventListener('resize', handle.close);
      box.classList.remove('in');
      setTimeout(() => box.remove(), 170);
      handle.closed?.();
    },
  };
  const away = (e) => {
    if (!box.contains(e.target) && !anchor.contains(e.target)) handle.close();
  };
  const key = (e) => {
    if (e.key === 'Escape') {
      e.preventDefault();
      e.stopPropagation();
      handle.close();
    } else handle.keys?.(e);
  };
  addEventListener('pointerdown', away, true);
  addEventListener('keydown', key, true);
  addEventListener('resize', handle.close);
  current = handle;
  return handle;
}
export function togglePopover(anchor, build, options) {
  if (current?.anchor === anchor) return current.close();
  return popover(anchor, build(), options);
}
export const closePopover = () => current?.close();

export function menu(rows) {
  const list = el('div', null, 'options');
  for (const row of rows) {
    if (typeof row === 'string') {
      list.append(el('p', row, 'optionTitle'));
      continue;
    }
    const b = el('button', null, 'option');
    b.type = 'button';
    if (row.icon) b.append(icon(row.icon));
    b.append(h('span', row.label, ...(row.note ? [el('small', row.note)] : [])));
    if (row.on != null) {
      b.append(icon('check'));
      b.setAttribute('aria-selected', String(row.on));
    }
    b.onclick = () => {
      closePopover();
      row.act();
    };
    list.append(b);
  }
  return list;
}

// ---- slider ---------------------------------------------------------------
// value ↔ position on a linear or logarithmic track, with a typed reading.
export function slider({ label, tip, min, max, value, log = false, format, step = 0, onchange, name }) {
  const range = el('input');
  Object.assign(range, { type: 'range', min: 0, max: 1000, step: 1 });
  range.setAttribute('aria-label', label);
  const out = el('output');
  const head = h('div', el('span', label), out);
  head.className = 'knobHead';
  if (tip) head.firstChild.append(term(tip));
  const box = h('div', head, range);
  box.className = 'knob';
  if (name) box.dataset.knob = name;
  const state = { min, max };
  const to = (v) => {
    const { min: a, max: b } = state;
    return 1000 * (log ? Math.log(v / a) / Math.log(b / a) : (v - a) / (b - a));
  };
  const from = (p) => {
    const { min: a, max: b } = state,
      t = p / 1000;
    let v = log ? a * (b / a) ** t : a + t * (b - a);
    v = step ? Math.round(v / step) * step : Number(v.toPrecision(3));
    return clamp(v, a, b);
  };
  const paint = (v) => {
    out.textContent = format(v);
    range.setAttribute('aria-valuetext', out.textContent);
    range.style.setProperty('--p', clamp(range.value / 10, 0, 100) + '%');
  };
  range.oninput = () => {
    const v = from(+range.value);
    paint(v);
    onchange(v);
  };
  const set = (v, a = state.min, b = state.max) => {
    Object.assign(state, { min: a, max: b });
    range.value = clamp(to(v), 0, 1000);
    paint(v);
  };
  set(value);
  return { box, set, range };
}
// Keep the filled part of any plain range in step with its value.
export function fillRange(input) {
  const { min, max } = input;
  input.style.setProperty('--p', ((input.value - (min || 0)) / ((max || 100) - (min || 0) || 1)) * 100 + '%');
}

// ---- hints ----------------------------------------------------------------
export function term(text) {
  const b = el('button', null, 'term');
  b.type = 'button';
  b.dataset.tip = text;
  b.setAttribute('aria-label', text);
  b.append(icon('info'));
  b.onclick = (e) => {
    e.preventDefault();
    e.stopPropagation();
    hint(b);
  };
  return b;
}
let waiting;
function hint(node) {
  const tip = $('tip');
  const host = node.closest('dialog[open], .full') || document.body;
  if (tip.parentNode !== host) host.append(tip);
  tip.textContent = node.dataset.tip;
  tip.hidden = false;
  const a = node.getBoundingClientRect(),
    w = tip.offsetWidth,
    t = tip.offsetHeight;
  tip.style.left = clamp(a.left + a.width / 2 - w / 2, 6, innerWidth - w - 6) + 'px';
  tip.style.top = (a.bottom + t + 12 < innerHeight ? a.bottom + 7 : a.top - t - 7) + 'px';
}
export function hints() {
  // A press can bring something new under a resting pointer. That is not a
  // question, so wait until the pointer moves.
  let resting = false;
  const over = (e) => {
    clearTimeout(waiting);
    const node = e.target.closest?.('[data-tip]');
    if (!node || resting || e.pointerType === 'touch') return void ($('tip').hidden = true);
    waiting = setTimeout(() => node.isConnected && hint(node), $('tip').hidden ? 420 : 60);
  };
  addEventListener('pointerover', over);
  addEventListener('pointerdown', () => (resting = true), true);
  addEventListener('pointermove', (e) => {
    if (!resting || (!e.movementX && !e.movementY)) return;
    resting = false;
    over(e);
  });
  addEventListener('focusin', (e) => {
    const node = e.target.closest?.('[data-tip]');
    if (node?.matches(':focus-visible')) hint(node);
    else $('tip').hidden = true;
  });
  for (const k of ['pointerdown', 'wheel', 'keydown'])
    addEventListener(
      k,
      (e) => {
        clearTimeout(waiting);
        if (!e.target.closest?.('.term')) $('tip').hidden = true;
      },
      { capture: true, passive: true },
    );
}

let timer;
export function toast(message, action = null) {
  const box = $('toast');
  clearTimeout(timer);
  box.replaceChildren(el('span', message));
  if (action) {
    const b = el('button', action[0]);
    b.onclick = () => {
      box.hidden = true;
      action[1]();
    };
    box.append(b);
  }
  box.hidden = false;
  timer = setTimeout(() => (box.hidden = true), action ? 7000 : 3600);
}

// ---- command menu ---------------------------------------------------------
export function commander(source) {
  const box = $('command'),
    input = $('query'),
    hits = $('hits');
  let rows = [],
    at = 0;
  const fold = (s) => s.normalize('NFKC').toLowerCase();
  const draw = () => {
    const words = fold(input.value).split(/\s+/).filter(Boolean);
    const titled = (r) => words.every((w) => fold(r.label).includes(w));
    hits.replaceChildren();
    rows = [];
    for (const [title, list] of source()) {
      const found = list
        .filter((r) => words.every((w) => fold(r.label + ' ' + (r.words || '')).includes(w)))
        // Names that hold the words come before mere mentions of them.
        .sort((a, b) => titled(b) - titled(a))
        .slice(0, words.length ? 12 : 5);
      if (!found.length) continue;
      hits.append(el('p', title, 'optionTitle'));
      for (const r of found) {
        const b = el('button', null, 'option');
        b.type = 'button';
        b.setAttribute('role', 'option');
        if (r.icon) b.append(icon(r.icon));
        b.append(h('span', r.label));
        if (r.note) b.append(el('small', r.note));
        const i = rows.length;
        b.onpointermove = () => mark(i);
        b.onclick = () => run(i);
        hits.append(b);
        rows.push({ ...r, node: b });
      }
    }
    if (!rows.length) hits.append(el('p', '見つかりませんでした。', 'optionTitle'));
    mark(0);
  };
  const mark = (i) => {
    at = clamp(i, 0, rows.length - 1);
    rows.forEach((r, k) => r.node.classList.toggle('at', k === at));
    rows[at]?.node.scrollIntoView({ block: 'nearest' });
  };
  const run = (i) => {
    box.close();
    rows[i]?.act();
  };
  input.oninput = draw;
  input.onkeydown = (e) => {
    if (e.isComposing) return;
    if (e.key === 'ArrowDown') mark(at + 1);
    else if (e.key === 'ArrowUp') mark(at - 1);
    else if (e.key === 'Enter') run(at);
    else return;
    e.preventDefault();
  };
  dismissable(box);
  return () => {
    if (box.open) return box.close();
    input.value = '';
    box.showModal();
    draw();
  };
}
export function dismissable(dialog) {
  dialog.addEventListener('pointerdown', (e) => {
    if (e.target === dialog) dialog.close();
  });
}
