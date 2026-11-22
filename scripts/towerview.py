#!/usr/bin/env python3
"""scripts/towerview.py — write dag/viewer/tower.html, light travelling through the pages of the icosian Iwasawa tower.

Data: intake/raw/plans_2026-11-22/hecke_touch/scratch/tower_graphs.json (from that folder's scratch/tower_graphs.py, which runs
the record's plans_2026-11-21/hconv/scratch/tower_fill.py builder): pages 1..4 of the icosian tower (classes of the icosian
Eichler orders of level 3^n, their unit orders, the Hecke neighbour counts at the probe prime (2), q = 4, checked for the q + 1
rule and the mass balance), and the spectra of pages 1..5. The Lean statements quoted on the page are RH.HeckeTouch,
RH.TowerTouch and RH.ErgoBand (intake/raw/plans_2026-11-22/hecke_touch/, standard axioms). No library. Run from the repo root
with /usr/bin/python3."""
import json, math, os

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
P = lambda *a: os.path.join(ROOT, *a)
SRC = P('intake', 'raw', 'plans_2026-11-22', 'hecke_touch', 'scratch', 'tower_graphs.json')

PAGES_NAV = ('<a href="math.html">RH as mathematics</a><a href="routes.html">Routes</a><a href="zeros.html">Zeros</a>'
             '<a href="cusp.html">Photon and cusp</a><a href="holes.html">Holes</a><a href="brandt.html">Brandt joins</a>'
             '<a href="geometry.html">Geometry</a><a href="kerr.html">Kerr</a><a href="flow.html">Flow</a>'
             '<a href="new.html">New in Lean</a><a href="results.html">New results</a><a href="loops.html">Loops</a>'
             '<a href="orbits.html">Orbits</a><a href="step.html">Step</a><a href="levels.html">Levels</a>'
             '<a href="unfold.html">Unfold</a><a href="codes.html">Codes</a><a href="index.html#/live">Statement graph →</a>')

HTML = r"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>The tower</title>
<style>
:root{
  --bg:#f7f7f5; --panel:#ffffff; --ink:#1d1f23; --muted:#62666e; --line:#d9dad6; --soft:#eeeeea; --grid:#e6e6e2;
  --accent:#2a5bd7; --photon:#b7791f; --photon-bg:#fff7e3; --matter:#2a78d6; --band:rgba(194,65,12,.10); --edge:#b9bcc3;
  --hi:#e34948; --mid:#f0efec; --lo:#2a78d6;
  --mono:ui-monospace,SFMono-Regular,Menlo,Consolas,"DejaVu Sans Mono",monospace;
  --sans:-apple-system,BlinkMacSystemFont,"Segoe UI",Inter,Roboto,Helvetica,Arial,sans-serif;
}
@media (prefers-color-scheme: dark){
  :root:not([data-theme="light"]){
    --bg:#15171a; --panel:#1d2024; --ink:#e6e7e9; --muted:#9aa0a8; --line:#33373d; --soft:#25282d; --grid:#2a2d32;
    --accent:#7aa2ff; --photon:#f2c35b; --photon-bg:#33290f; --matter:#3987e5; --band:rgba(255,155,106,.12); --edge:#4a4f57;
    --hi:#e66767; --mid:#383835; --lo:#3987e5;
  }
}
:root[data-theme="dark"]{
  --bg:#15171a; --panel:#1d2024; --ink:#e6e7e9; --muted:#9aa0a8; --line:#33373d; --soft:#25282d; --grid:#2a2d32;
  --accent:#7aa2ff; --photon:#f2c35b; --photon-bg:#33290f; --matter:#3987e5; --band:rgba(255,155,106,.12); --edge:#4a4f57;
  --hi:#e66767; --mid:#383835; --lo:#3987e5;
}
*{box-sizing:border-box}
body{margin:0;background:var(--bg);color:var(--ink);font:15px/1.55 var(--sans)}
a{color:var(--accent);text-decoration:none} a:hover{text-decoration:underline}
header{position:sticky;top:0;z-index:5;display:flex;gap:10px;align-items:center;padding:8px 16px;background:var(--panel);
  border-bottom:1px solid var(--line)}
header h1{font-size:16px;margin:0;white-space:nowrap}
header nav{display:flex;gap:2px} header nav.sec{flex:1;min-width:0;overflow-x:auto;white-space:nowrap}
header nav a{padding:3px 8px;border-radius:6px;color:var(--ink);font-size:13px;white-space:nowrap}
header nav a:hover{background:var(--soft);text-decoration:none}
header details{position:relative} header summary{list-style:none;cursor:pointer;font-size:13px;padding:3px 10px;
  border:1px solid var(--line);border-radius:6px;white-space:nowrap}
header details nav{position:absolute;right:0;top:calc(100% + 6px);flex-direction:column;background:var(--panel);
  border:1px solid var(--line);border-radius:8px;padding:6px;min-width:200px}
main{max-width:1060px;margin:0 auto;padding:16px}
section{margin:22px 0} h2{font-size:18px;margin:0 0 8px}
.card{background:var(--panel);border:1px solid var(--line);border-radius:10px;padding:14px}
.muted{color:var(--muted)} .mono{font-family:var(--mono);font-size:13px}
.row{display:flex;gap:14px;flex-wrap:wrap;align-items:flex-start} .grow{flex:1;min-width:280px}
button,select{font:13px var(--sans);padding:5px 10px;border:1px solid var(--line);border-radius:6px;background:var(--soft);
  color:var(--ink);cursor:pointer}
button:hover{border-color:var(--accent)}
.kv{display:grid;grid-template-columns:auto 1fr;gap:2px 12px;font-size:14px}
.kv b{font-weight:600}
table{border-collapse:collapse;width:100%;font-size:14px} td,th{border-bottom:1px solid var(--line);padding:5px 8px;text-align:right}
th:first-child,td:first-child{text-align:left}
svg{display:block;width:100%;height:auto;touch-action:manipulation}
.legend{display:flex;gap:14px;flex-wrap:wrap;font-size:13px;color:var(--muted);margin-top:6px}
.sw{display:inline-block;width:12px;height:12px;border-radius:3px;vertical-align:-2px;margin-right:5px}
.note{font-size:13px;color:var(--muted)}
</style>
</head>
<body>
<header>
  <h1>The tower</h1>
  <nav class="sec"><a href="#lattice">The lattice</a><a href="#light">Send light</a><a href="#spectrum">Spectra</a><a href="#up">Up the tower</a><a href="#sources">Sources</a></nav>
  <details><summary>Pages ▾</summary><nav>__NAV__</nav></details>
</header>
<main>
<section>
  <div class="card">
    <p style="margin-top:0">A <b>page</b> of the icosian Iwasawa tower is a finite set of lattice classes: the icosian Eichler orders of
    level 3<sup>n</sup>, the E<sub>8</sub> lattice over ℚ(√5) compressed n times at the prime (3). Each class has a mass. At the probe
    prime (2), of norm q = 4, every class has <b>q + 1 = 5 neighbours</b>. Those neighbours are the edges drawn below, and the
    neighbour counts are the Hecke operator T<sub>q</sub>.</p>
    <p>Light is a field on the classes, a number on each class. One step of travel replaces each value by the average over its 5
    neighbours, <span class="mono">f ↦ T<sub>q</sub> f / (q + 1)</span>. The <b>photon</b> is the field that is the same on every
    class: it does not change under a step, because its Hecke value is q + 1, at the touch. Everything else is <b>matter</b>: the
    part of the field whose mass-weighted sum is zero.</p>
    <div class="kv"><b>touch</b><span>touch(q + 1) = ½ log q = log 2 = 0.6931</span>
    <b>photon value</b><span>q + 1 = 2√q · cosh(touch) = 4 · 1.25 = 5 <span class="muted">(RH.HeckeTouch.photon_at_touch)</span></span>
    <b>matter values</b><span>|λ| ≤ 2√q = 4, at real angles <span class="muted">(RH.TowerTouch.tower_cusp_below_touch)</span></span>
    <b>decay per step</b><span>‖matter‖ shrinks by at least 2√q/(q + 1) = 1/cosh(touch) = 0.8 <span class="muted">(RH.TowerTouch.tower_contraction)</span></span></div>
  </div>
</section>

<section id="lattice">
  <h2>The lattice, page by page</h2>
  <div class="card">
    <div class="row" style="align-items:center;margin-bottom:8px">
      <label>Page <select id="page"></select></label>
      <span id="pageinfo" class="muted"></span>
    </div>
    <svg id="graph" viewBox="0 0 640 460" role="img" aria-label="lattice classes and their neighbours"></svg>
    <div class="legend"><span><i class="sw" style="background:var(--edge)"></i>neighbour at (2); thicker = several</span>
    <span>node area ∝ mass</span><span>colour: light above the photon level (red) or below it (blue)</span>
    <span>click a class to send a pulse from it</span></div>
  </div>
</section>

<section id="light">
  <h2>Send light through it</h2>
  <div class="row">
    <div class="card grow">
      <div class="row" style="align-items:center;margin-bottom:8px">
        <button id="step">Step</button><button id="play">Play</button><button id="reset">Reset</button>
        <span id="tcount" class="mono"></span>
      </div>
      <div class="kv" id="readout"></div>
      <p class="note">A pulse is light put on one class. It is mostly matter at first. Each step spreads it over the neighbours. The
      photon part, the even level the pulse will settle at, never changes; the matter part dies away, by a factor of at most 0.8 per
      step from any start. It settles at the largest |λ|/5 among the matter modes the pulse touches. Pages 3 and 4 have matter
      values exactly at the edge |λ| = 4, so a pulse that touches them settles at 0.8, the bound. For example, class 7 on page 3 and
      class 22 on page 4 settle at 0.79985 after 60 steps; other pulses settle lower. The run stops when the matter part reaches
      floating-point precision.</p>
    </div>
    <div class="card grow">
      <svg id="decay" viewBox="0 0 420 260" role="img" aria-label="matter norm against the bound"></svg>
      <div class="legend"><span><i class="sw" style="background:var(--matter)"></i>matter part ‖f − photon‖ (mass norm)</span>
      <span><i class="sw" style="background:var(--photon)"></i>the bound 0.8<sup>t</sup> ‖matter at 0‖</span></div>
    </div>
  </div>
</section>

<section id="spectrum">
  <h2>What each page's light can do</h2>
  <div class="card">
    <svg id="spec" viewBox="0 0 640 250" role="img" aria-label="Hecke values on each page"></svg>
    <div class="legend"><span><i class="sw" style="background:var(--matter)"></i>matter values, inside [−4, 4]: real angles</span>
    <span><i class="sw" style="background:var(--photon)"></i>the photon, at 5: the touch</span>
    <span><i class="sw" style="background:var(--band)"></i>the band between them is empty on every page (RH.ErgoBand.tower_ergoregion_empty)</span></div>
  </div>
</section>

<section id="up">
  <h2>Up the tower</h2>
  <div class="card">
    <table id="tower"></table>
    <p class="note">Each page keeps all earlier matter and adds new matter born there. The degeneracy maps carry matter up to the next
    page (RH.TowerTouch.pullback_massZero). Page 1 is a single class: photon only (RH.E8Touch.one_class_photon_only). At pages 2 and 3
    the LMFDB's Hilbert modular forms over ℚ(√5) of level (3)<sup>n</sup> give the same matter counts, 1 and 13, as one newform and
    eleven new plus two carried up (scratch/assign_primes.py).</p>
  </div>
</section>

<section id="sources">
  <h2>Sources</h2>
  <div class="card note">
    <p style="margin-top:0">Lean (intake/raw/plans_2026-11-22/hecke_touch/, standard axioms, no sorry): RH.HeckeTouch.photon_at_touch,
    cusp_real_angle, cusp_gap_to_touch; RH.TowerTouch.tower_photon_at_touch, tower_contraction, tower_cusp_below_touch, pullback_massZero;
    RH.ErgoBand.tower_ergoregion_empty; RH.E8Touch.one_class_photon_only. The tower structure is RH.TowerDoors.Tower /
    IcosianIwasawa.</p>
    <p>Data, computed and not proved in Lean: the classes, masses and neighbour counts of pages 1–4 and the spectra of pages 1–5,
    from the record's icosian builder (plans_2026-11-21/hconv/scratch/tower_fill.py, via hecke_touch/scratch/tower_graphs.py). The
    script checks that every class has 5 neighbours and that the masses balance the counts. The light on this page is computed in
    your browser from those counts.</p>
  </div>
</section>
</main>
<script>
const DATA = __DATA__;
const q = DATA.q, S = Math.sqrt(q), RATE = 2 * S / (q + 1);
const css = n => getComputedStyle(document.documentElement).getPropertyValue(n).trim();
const svgNS = 'http://www.w3.org/2000/svg';
const el = (t, a, p) => { const e = document.createElementNS(svgNS, t); for (const k in a) e.setAttribute(k, a[k]); if (p) p.appendChild(e); return e; };
let cur = null, f = null, c0 = null, t = 0, hist = [], timer = null, pos = null;

function layout(pg) {
  const h = pg.classes, W = 640, H = 460, P = [];
  for (let i = 0; i < h; i++) { const a = 2 * Math.PI * i / h; P.push([W / 2 + 170 * Math.cos(a), H / 2 + 170 * Math.sin(a)]); }
  if (h <= 2) return h === 1 ? [[W / 2, H / 2]] : [[W / 2 - 120, H / 2], [W / 2 + 120, H / 2]];
  const k = Math.sqrt(W * H / h) * 0.6;
  for (let it = 0; it < 400; it++) {
    const D = P.map(() => [0, 0]), temp = 30 * (1 - it / 400) + 0.5;
    for (let i = 0; i < h; i++) for (let j = i + 1; j < h; j++) {
      let dx = P[i][0] - P[j][0], dy = P[i][1] - P[j][1], d = Math.hypot(dx, dy) + 0.01, r = k * k / d;
      D[i][0] += dx / d * r; D[i][1] += dy / d * r; D[j][0] -= dx / d * r; D[j][1] -= dy / d * r;
      const w = pg.B[i][j] + pg.B[j][i];
      if (w) { const a = d * d / k * w * 0.5; D[i][0] -= dx / d * a; D[i][1] -= dy / d * a; D[j][0] += dx / d * a; D[j][1] += dy / d * a; }
    }
    for (let i = 0; i < h; i++) { const d = Math.hypot(D[i][0], D[i][1]) + 0.01, s = Math.min(d, temp);
      P[i][0] = Math.min(W - 20, Math.max(20, P[i][0] + D[i][0] / d * s)); P[i][1] = Math.min(H - 20, Math.max(20, P[i][1] + D[i][1] / d * s)); }
  }
  return P;
}
const mass = pg => pg.units.map(u => 1 / u);
function photonLevel(pg, v) { const m = mass(pg); let a = 0, b = 0; v.forEach((x, i) => { a += m[i] * x; b += m[i]; }); return a / b; }
function matterNorm(pg, v) { const m = mass(pg), c = photonLevel(pg, v); return Math.sqrt(v.reduce((s, x, i) => s + m[i] * (x - c) ** 2, 0)); }
function stepField(pg, v) { return pg.B.map(row => row.reduce((s, b, j) => s + b * v[j], 0) / (q + 1)); }

function drawGraph() {
  const g = document.getElementById('graph'); g.innerHTML = '';
  const pg = cur, m = mass(pg), mmax = Math.max(...m), h = pg.classes;
  for (let i = 0; i < h; i++) for (let j = i; j < h; j++) {
    const w = Math.max(pg.B[i][j], pg.B[j][i]); if (!w) continue;
    if (i === j) { el('circle', {cx: pos[i][0] + 9, cy: pos[i][1] - 9, r: 7, fill: 'none', stroke: css('--edge'), 'stroke-width': w}, g); continue; }
    el('line', {x1: pos[i][0], y1: pos[i][1], x2: pos[j][0], y2: pos[j][1], stroke: css('--edge'), 'stroke-width': Math.min(4, 0.8 * w)}, g);
  }
  const c = f ? photonLevel(pg, f) : 0, spread = f ? Math.max(1e-12, ...f.map(x => Math.abs(x - c))) : 1;
  for (let i = 0; i < h; i++) {
    const r = Math.max(4, (h > 30 ? 9 : 22) * Math.sqrt(m[i] / mmax));
    let fill = css('--mid');
    if (f) { const s = (f[i] - c) / spread; fill = s > 0 ? mix(css('--mid'), css('--hi'), s) : mix(css('--mid'), css('--lo'), -s); }
    const n = el('circle', {cx: pos[i][0], cy: pos[i][1], r, fill, stroke: css('--ink'), 'stroke-width': 0.6, style: 'cursor:pointer'}, g);
    el('title', {}, n).textContent = 'class ' + (i + 1) + ', mass 1/' + pg.units[i];
    n.addEventListener('click', () => pulse(i));
  }
}
function mix(a, b, s) {
  const p = x => { const v = x.replace('#', ''); return [0, 2, 4].map(k => parseInt(v.slice(k, k + 2), 16)); };
  try { const A = p(a), B = p(b); return 'rgb(' + A.map((x, k) => Math.round(x + (B[k] - x) * Math.min(1, s))).join(',') + ')'; } catch (e) { return b; }
}
function pulse(i) {
  const m = mass(cur); f = cur.units.map((_, k) => k === i ? 1 / m[i] : 0); t = 0; hist = [matterNorm(cur, f)]; c0 = photonLevel(cur, f);
  stop(); drawGraph(); readout(); drawDecay();
}
const FLOOR = 1e-12;
function atFloor() { return hist.length > 0 && hist[hist.length - 1] <= FLOOR * hist[0]; }
function step() { if (!f) pulse(0); if (!hist[0] || atFloor()) { stop(); readout(); return; }
  f = stepField(cur, f); t++; hist.push(matterNorm(cur, f)); drawGraph(); readout(); drawDecay(); if (atFloor()) stop(); }
function stop() { if (timer) { clearInterval(timer); timer = null; document.getElementById('play').textContent = 'Play'; } }
function readout() {
  const r = document.getElementById('readout');
  if (!f) { r.innerHTML = '<span class="muted">Click a class to send a pulse.</span><span></span>'; document.getElementById('tcount').textContent = ''; return; }
  const n = hist[hist.length - 1], ratio = hist.length > 1 && !atFloor() ? n / hist[hist.length - 2] : NaN;
  document.getElementById('tcount').textContent = 'step ' + t;
  r.innerHTML = '<b>photon level</b><span class="mono">' + photonLevel(cur, f).toFixed(6) + ' (unchanged: ' + c0.toFixed(6) + ')</span>' +
    '<b>matter ‖f − photon‖</b><span class="mono">' + n.toExponential(3) + '</span>' +
    '<b>last step ratio</b><span class="mono">' + (atFloor() ? 'at floating-point precision: stopped' : (isNaN(ratio) ? '—' : ratio.toFixed(4) + ' ≤ ' + RATE.toFixed(4))) + '</span>';
}
function drawDecay() {
  const g = document.getElementById('decay'); g.innerHTML = '';
  const W = 420, H = 260, L = 46, R = 10, T = 10, B = 30, n = Math.max(20, hist.length - 1);
  el('rect', {x: L, y: T, width: W - L - R, height: H - T - B, fill: 'none', stroke: css('--line')}, g);
  if (!hist.length || hist[0] === 0) { const tx = el('text', {x: W / 2, y: H / 2, 'text-anchor': 'middle', fill: css('--muted'), 'font-size': 12}, g); tx.textContent = cur && cur.classes === 1 ? 'one class: the pulse is already all photon' : 'send a pulse'; return; }
  const lo = Math.min(Math.log10(hist[0]) + n * Math.log10(RATE), ...hist.filter(x => x > 0).map(Math.log10)) - 0.5, hi = Math.log10(hist[0]) + 0.3;
  const X = s => L + (W - L - R) * s / n, Y = v => T + (H - T - B) * (hi - v) / (hi - lo);
  for (let e = Math.ceil(lo); e <= Math.floor(hi); e++) { el('line', {x1: L, x2: W - R, y1: Y(e), y2: Y(e), stroke: css('--grid')}, g);
    const tx = el('text', {x: L - 4, y: Y(e) + 4, 'text-anchor': 'end', fill: css('--muted'), 'font-size': 10}, g); tx.textContent = '1e' + e; }
  const tx = el('text', {x: W / 2, y: H - 8, 'text-anchor': 'middle', fill: css('--muted'), 'font-size': 11}, g); tx.textContent = 'step t';
  el('polyline', {points: [0, n].map(s => X(s) + ',' + Y(Math.log10(hist[0]) + s * Math.log10(RATE))).join(' '), fill: 'none', stroke: css('--photon'), 'stroke-width': 2, 'stroke-dasharray': '5 4'}, g);
  el('polyline', {points: hist.map((v, s) => v > 0 ? X(s) + ',' + Y(Math.log10(v)) : '').join(' '), fill: 'none', stroke: css('--matter'), 'stroke-width': 2}, g);
}
function drawSpec() {
  const g = document.getElementById('spec'); g.innerHTML = '';
  const specs = DATA.pages.map(p => [p.page, p.spectrum]).concat([[5, DATA.page5_spectrum]]);
  const W = 640, L = 70, R = 20, rowH = 40, X = v => L + (W - L - R) * (v + 5.5) / 11;
  el('rect', {x: X(4), y: 4, width: X(5) - X(4), height: rowH * specs.length, fill: css('--band')}, g);
  [-4, 0, 4, 5].forEach(v => { el('line', {x1: X(v), x2: X(v), y1: 4, y2: 4 + rowH * specs.length, stroke: css('--grid')}, g);
    const tx = el('text', {x: X(v), y: 18 + rowH * specs.length, 'text-anchor': 'middle', fill: css('--muted'), 'font-size': 11}, g); tx.textContent = v; });
  specs.forEach(([n, xs], r) => {
    const y = 4 + rowH * r + rowH / 2;
    const tl = el('text', {x: 6, y: y + 4, fill: css('--ink'), 'font-size': 12}, g); tl.textContent = 'page ' + n;
    xs.forEach(v => el('circle', {cx: X(v), cy: y + (Math.random() - 0.5) * 14, r: xs.length > 200 ? 1.4 : 3, fill: css('--matter'), 'fill-opacity': 0.75}, g));
    el('circle', {cx: X(5), cy: y, r: 5, fill: css('--photon')}, g);
  });
}
function drawTower() {
  const rows = [['page', 'level', 'classes', 'matter values', 'photon']];
  DATA.pages.forEach(p => rows.push([p.page, '3^' + p.page + ' = ' + p.level, p.classes, p.spectrum.length, 1]));
  rows.push([5, '3^5 = 243', DATA.page5_spectrum.length + 1, DATA.page5_spectrum.length, 1]);
  document.getElementById('tower').innerHTML = rows.map((r, i) => '<tr>' + r.map(x => i ? '<td>' + x + '</td>' : '<th>' + x + '</th>').join('') + '</tr>').join('');
}
function setPage(k) {
  cur = DATA.pages[k]; pos = layout(cur); f = null; hist = []; t = 0; stop();
  document.getElementById('pageinfo').textContent = 'level 3^' + cur.page + ' = ' + cur.level + ': ' + cur.classes + ' class' + (cur.classes > 1 ? 'es' : '') +
    ', ' + cur.spectrum.length + ' matter value' + (cur.spectrum.length === 1 ? '' : 's');
  drawGraph(); readout(); drawDecay();
}
const sel = document.getElementById('page');
DATA.pages.forEach((p, k) => { const o = document.createElement('option'); o.value = k; o.textContent = p.page + ' (' + p.classes + ' class' + (p.classes > 1 ? 'es' : '') + ')'; sel.appendChild(o); });
sel.value = 2; sel.addEventListener('change', () => setPage(+sel.value));
document.getElementById('step').onclick = () => { stop(); step(); };
document.getElementById('play').onclick = () => { if (timer) { stop(); return; } document.getElementById('play').textContent = 'Pause';
  timer = setInterval(() => { step(); if (t >= 60) stop(); }, 250); };
document.getElementById('reset').onclick = () => { stop(); f = null; hist = []; t = 0; drawGraph(); readout(); drawDecay(); };
setPage(2); drawSpec(); drawTower();
matchMedia('(prefers-color-scheme: dark)').addEventListener('change', () => { drawGraph(); drawDecay(); drawSpec(); });
</script>
</body>
</html>
"""


def main():
    data = json.load(open(SRC))
    for pg in data['pages']:
        assert all(sum(r) == data['q'] + 1 for r in pg['B'])
    html = HTML.replace('__NAV__', PAGES_NAV).replace('__DATA__', json.dumps(data, separators=(',', ':')))
    out = P('dag', 'viewer', 'tower.html')
    open(out, 'w').write(html)
    print(f"wrote dag/viewer/tower.html ({os.path.getsize(out) // 1024} KB), pages "
          + ', '.join(f"{p['page']} ({p['classes']} classes)" for p in data['pages']))


if __name__ == '__main__':
    main()
