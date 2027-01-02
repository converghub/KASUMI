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
  const rows = [...document.querySelectorAll('#rows a')];
  const groups = [...document.querySelectorAll('#rows section')];
  const papers = new Map([...document.querySelectorAll('.paper')].map((p) => [p.id, p]));
  const narrow = matchMedia('(max-width: 760px)');
  const fold = (text) => text.normalize('NFKC').toLowerCase().replace(/\s+/g, '');
  // The title of the next paper, at the foot of each one, is not a match.
  const own = (p) => [...p.children].filter((n) => !n.matches('.onward')).map((n) => n.textContent).join(' ');
  const words = new Map([...papers].map(([id, p]) => [id, fold(own(p))]));
  let open = '';
  let place = 0;

  const shown = () => rows.filter((r) => !r.hidden);
  function sift() {
    const terms = $('find').value.normalize('NFKC').toLowerCase().split(/\s+/).filter(Boolean);
    for (const row of rows) row.hidden = !terms.every((t) => words.get(row.dataset.id).includes(t));
    for (const group of groups) group.hidden = !group.querySelector('a:not([hidden])');
    $('none').hidden = shown().length > 0;
  }
  // A wide window always shows a paper. A phone shows the list or a paper.
  function go(first) {
    const asked = decodeURIComponent(location.hash.slice(1));
    const id = papers.has(asked) ? asked : '';
    if (!open && !first) place = scrollY;
    document.body.classList.toggle('open', !!id);
    const face = id || open || rows[0].dataset.id;
    for (const [name, paper] of papers) paper.hidden = name !== face;
    for (const row of rows) row.toggleAttribute('aria-current', row.dataset.id === (narrow.matches ? id || open : face));
    const title = papers.get(face).querySelector('h2');
    document.title = (id ? title.textContent + ' · ' : '') + 'KASUMI の論文';
    if (id) {
      scrollTo(0, 0);
      rows.find((r) => r.dataset.id === id).scrollIntoView({ block: 'nearest' });
      if (!first && narrow.matches) title.focus({ preventScroll: true });
    } else if (narrow.matches) scrollTo(0, place);
    open = id;
  }
  function step(by) {
    const row = shown().length ? shown() : rows;
    const at = row.findIndex((r) => r.hasAttribute('aria-current'));
    if (!open && narrow.matches) return;
    location.replace('#' + row[(at + by + row.length) % row.length].dataset.id);
  }

  $('find').oninput = () => {
    if (open && narrow.matches) location.hash = '';
    sift();
  };
  document.querySelector('.brand').onclick = (e) => {
    e.preventDefault();
    location.hash = '';
    scrollTo(0, 0);
  };
  addEventListener('hashchange', () => go(false));
  narrow.addEventListener('change', () => go(true));
  addEventListener('keydown', (e) => {
    const typing = e.target === $('find');
    if (e.isComposing) return;
    if ((e.key === '/' && !typing) || (e.key === 'k' && (e.metaKey || e.ctrlKey))) {
      e.preventDefault();
      if (narrow.matches && open) location.hash = '';
      $('find').select();
    } else if (e.key === 'Escape') {
      if ($('find').value) {
        $('find').value = '';
        sift();
      } else if (open && narrow.matches) location.hash = '';
      else $('find').blur();
    } else if (typing && e.key === 'Enter') {
      if (shown()[0]) location.hash = shown()[0].dataset.id;
    } else if (!typing && !e.metaKey && !e.altKey && !e.ctrlKey) {
      if (e.key === 'ArrowLeft') step(-1);
      if (e.key === 'ArrowRight') step(1);
      const row = rows.indexOf(document.activeElement);
      if (row >= 0 && (e.key === 'ArrowDown' || e.key === 'ArrowUp')) {
        e.preventDefault();
        const next = shown()[shown().indexOf(rows[row]) + (e.key === 'ArrowDown' ? 1 : -1)];
        if (next) {
          next.focus();
          if (!narrow.matches) location.replace('#' + next.dataset.id);
        }
      }
    }
  });
  history.scrollRestoration = 'manual';
  go(true);
}

function reading() {
  // Only this folder is served by the app. From disk every link works.
  if (location.protocol !== 'file:')
    for (const a of document.querySelectorAll('a.outside')) a.removeAttribute('href');
  const contents = document.getElementById('contents');
  const narrow = matchMedia('(max-width: 760px)');
  const fit = () => (contents.open = !narrow.matches);
  narrow.addEventListener('change', fit);
  fit();
  contents.querySelector('summary').addEventListener('click', (e) => {
    if (!narrow.matches) e.preventDefault();
  });
  const links = [...contents.querySelectorAll('a')];
  const heads = links.map((a) => document.getElementById(decodeURIComponent(a.hash.slice(1))));
  for (const a of links) a.addEventListener('click', () => narrow.matches && (contents.open = false));
  const mark = () => {
    let at = -1;
    heads.forEach((h, i) => h && h.getBoundingClientRect().top < 130 && (at = i));
    links.forEach((a, i) => a.classList.toggle('on', i === at));
  };
  addEventListener('scroll', mark, { passive: true });
  mark();
}
