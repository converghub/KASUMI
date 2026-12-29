'use strict';
// A plain script, so that the guide also works when opened from disk.
const root = document.documentElement;
const recall = (key) => {
  try {
    return localStorage.getItem(key);
  } catch {
    return null;
  }
};
const system = matchMedia('(prefers-color-scheme: light)');
const paint = (name) => (root.dataset.theme = name);
const asked = /[?&]tone=(dark|light)\b/.exec(location.search);
if (asked) {
  // KASUMI CAE opens the guide with its own look.
  try {
    localStorage.setItem('kasumi-guide-tone', asked[1]);
  } catch {}
  history.replaceState(null, '', location.pathname + location.hash);
}
paint(asked?.[1] || recall('kasumi-guide-tone') || (system.matches ? 'light' : 'dark'));
system.addEventListener('change', () => {
  if (!recall('kasumi-guide-tone')) paint(system.matches ? 'light' : 'dark');
});

addEventListener('DOMContentLoaded', () => {
  const $ = (id) => document.getElementById(id);
  $('tone').onclick = () => {
    paint(root.dataset.theme === 'light' ? 'dark' : 'light');
    try {
      localStorage.setItem('kasumi-guide-tone', root.dataset.theme);
    } catch {}
  };
  if (document.body.classList.contains('index')) list($);
  else reading();
});

function list($) {
  const cards = [...document.querySelectorAll('.card')];
  const papers = [...document.querySelectorAll('.paper')];
  const tabs = [...$('tabs').children];
  const steps = document.querySelector('.steps');
  const calm = matchMedia('(prefers-reduced-motion: reduce)');
  const fold = (text) => text.normalize('NFKC').toLowerCase().replace(/\s+/g, '');
  const words = new Map(papers.map((p) => [p.id, fold(p.querySelector('.text').textContent + p.querySelector('figure').textContent)]));
  let theme = '';
  let open = null;
  let place = 0;

  const shown = () => cards.filter((c) => !c.hidden);
  function sift() {
    const terms = $('find').value.normalize('NFKC').toLowerCase().split(/\s+/).filter(Boolean);
    for (const card of cards) {
      const text = words.get(card.dataset.id);
      card.hidden = !((!theme || card.dataset.themeId === theme) && terms.every((t) => text.includes(t)));
    }
    $('none').hidden = shown().length > 0;
  }
  function show(id) {
    const next = papers.find((p) => p.id === id) || null;
    if (!next && open) for (const c of cards) c.style.animation = 'none';
    open = next;
    for (const p of papers) p.hidden = p !== next;
    $('cards').hidden = !!next;
    $('tabs').hidden = !!next;
    steps.hidden = !next;
    document.title = (next ? next.querySelector('h2').textContent + ' · ' : '') + 'KASUMI の論文';
  }
  // The drawing of a card grows into the figure of the paper.
  function go(id) {
    const from = open;
    const next = papers.find((p) => p.id === id) || null;
    if (next === from) return;
    if (!from) place = scrollY;
    const drawing = (paper) => paper && (paper.hidden ? cards.find((c) => c.dataset.id === paper.id).querySelector('.face') : paper.querySelector('.plate'));
    const settle = () => {
      show(id);
      scrollTo(0, next ? 0 : place);
    };
    const land = () => (next ? next.querySelector('h2') : cards.find((c) => c.dataset.id === from.id)).focus({ preventScroll: true });
    if (!document.startViewTransition || calm.matches || (from && next)) {
      settle();
      land();
      return;
    }
    const before = from ? from.querySelector('.plate') : drawing(next);
    before.style.viewTransitionName = 'drawing';
    const move = document.startViewTransition(() => {
      before.style.viewTransitionName = '';
      settle();
      const after = drawing(next || from);
      after.style.viewTransitionName = 'drawing';
      land();
    });
    // A quick second step cuts the first one short.
    move.ready.catch(() => {});
    move.finished.catch(() => {}).finally(() => {
      for (const e of document.querySelectorAll('.face, .plate')) e.style.viewTransitionName = '';
    });
  }
  const step = (by) => {
    const row = shown().some((c) => c.dataset.id === open.id) ? shown() : cards;
    const at = row.findIndex((c) => c.dataset.id === open.id);
    location.replace('#' + row[(at + by + row.length) % row.length].dataset.id);
  };

  for (const tab of tabs)
    tab.onclick = () => {
      theme = tab.dataset.tab;
      for (const t of tabs) t.setAttribute('aria-pressed', t === tab);
      sift();
    };
  $('find').oninput = () => {
    if (open) location.hash = '';
    sift();
  };
  $('back').onclick = () => (location.hash = '');
  $('before').onclick = () => step(-1);
  $('after').onclick = () => step(1);
  document.querySelector('.brand').onclick = (e) => {
    e.preventDefault();
    location.hash = '';
  };
  addEventListener('hashchange', () => go(decodeURIComponent(location.hash.slice(1))));
  addEventListener('keydown', (e) => {
    const typing = e.target === $('find');
    if (e.isComposing) return;
    if ((e.key === '/' && !typing) || (e.key === 'k' && (e.metaKey || e.ctrlKey))) {
      e.preventDefault();
      $('find').select();
    } else if (e.key === 'Escape') {
      if (typing && $('find').value) {
        $('find').value = '';
        sift();
      } else if (open) location.hash = '';
      else $('find').blur();
    } else if (typing && e.key === 'Enter') {
      const first = shown()[0];
      if (first) location.hash = first.dataset.id;
    } else if (open && !typing && !e.metaKey && !e.altKey && !e.ctrlKey) {
      if (e.key === 'ArrowLeft') step(-1);
      if (e.key === 'ArrowRight') step(1);
    }
  });
  history.scrollRestoration = 'manual';
  show(decodeURIComponent(location.hash.slice(1)));
}

function reading() {
  // Only this folder is served by the app. From disk every link works.
  if (location.protocol !== 'file:')
    for (const a of document.querySelectorAll('a.outside')) a.removeAttribute('href');
  const links = [...document.querySelectorAll('.contents a')];
  const heads = links.map((a) => document.getElementById(decodeURIComponent(a.hash.slice(1))));
  const mark = () => {
    let at = -1;
    heads.forEach((h, i) => h && h.getBoundingClientRect().top < 130 && (at = i));
    links.forEach((a, i) => a.classList.toggle('on', i === at));
  };
  addEventListener('scroll', mark, { passive: true });
  mark();
}
