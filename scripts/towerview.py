#!/usr/bin/env python3
"""scripts/towerview.py — write dag/viewer/tower.html, light travelling through the pages of the icosian Iwasawa tower.

Data: intake/raw/plans_2026-11-22/hecke_touch/scratch/tower_graphs.json (from that folder's scratch/tower_graphs.py, which runs
the record's plans_2026-11-21/hconv/scratch/tower_fill.py builder): pages 1..4 of the icosian tower (classes of the icosian
Eichler orders of level 3^n, their unit orders, the Hecke neighbour counts at the probe prime (2), q = 4, checked for the q + 1
rule and the mass balance), and the spectra of pages 1..5. For the level prime panel: that folder's scratch/fricke_level.json
(the step at 3 and Fricke on pages 1..4, from scratch/fricke_level.py, classes in that script's order). The Lean statements quoted on the page are RH.HeckeTouch,
RH.TowerTouch and RH.ErgoBand (intake/raw/plans_2026-11-22/hecke_touch/, standard axioms). No library. Run from the repo root
with /usr/bin/python3."""
import json, math, os

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
P = lambda *a: os.path.join(ROOT, *a)
SRC = P('intake', 'raw', 'plans_2026-11-22', 'hecke_touch', 'scratch', 'tower_graphs.json')
FRK = P('intake', 'raw', 'plans_2026-11-22', 'hecke_touch', 'scratch', 'fricke_level.json')

PAGES_NAV = ('<a href="math.html">RH as mathematics</a><a href="routes.html">Routes</a><a href="zeros.html">Zeros</a>'
             '<a href="cusp.html">Photon and cusp</a><a href="holes.html">Holes</a><a href="brandt.html">Brandt joins</a>'
             '<a href="geometry.html">Geometry</a><a href="kerr.html">Kerr</a><a href="flow.html">Flow</a>'
             '<a href="new.html">New in Lean</a><a href="results.html">New results</a><a href="loops.html">Loops</a>'
             '<a href="orbits.html">Orbits</a><a href="step.html">Step</a><a href="levels.html">Levels</a>'
             '<a href="unfold.html">Unfold</a><a href="physics.html">Physics</a><a href="codes.html">Codes</a><a href="index.html#/live">Statement graph →</a>')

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
  <nav class="sec"><a href="#lattice">Light on the lattice</a><a href="#level3">The level prime (3)</a><a href="#spectrum">Spectra</a><a href="#up">Up the tower</a><a href="#sources">Sources</a></nav>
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
  <h2>Light travelling through the lattice</h2>
  <div class="card">
    <div class="row" style="align-items:center;margin-bottom:8px">
      <label>Page <select id="page"></select></label>
      <button id="play">Play</button><button id="step">Step</button><button id="reset">Reset</button>
      <label class="muted" style="font-size:13px">speed <input id="speed" type="range" min="250" max="2000" value="900" style="vertical-align:middle;width:90px"></label>
      <label class="muted" style="font-size:13px">show <select id="nph"><option value="1" selected>1 photon</option><option value="30">30 photons</option><option value="500">500 photons</option><option value="0">the flow of all light</option></select></label>
      <label class="muted" style="font-size:13px"><input type="checkbox" id="view3d" checked> 3D shells (drag to turn)</label>
      <span id="tcount" class="mono"></span>
    </div>
    <canvas id="lat" style="width:100%;display:block;border-radius:8px;background:var(--bg);cursor:pointer"></canvas>
    <div class="legend">
      <span>rings: distance from the source, in neighbour steps</span>
      <span><i class="sw" style="background:#111"></i>no light yet</span>
      <span><i class="sw" style="background:var(--photon)"></i>the even glow (the photon level)</span>
      <span><i class="sw" style="background:#fff3c4;border:1px solid var(--line)"></i>more than even</span>
      <span><i class="sw" style="background:#d6246e"></i>photon 1 and its trail</span><span><i class="sw" style="background:#0ea5e9"></i>other photons; each hops to one of its 5 neighbours every step (with "the flow": packets of all light, sized by amount)</span>
      <span>click a class to make it the source</span>
    </div>
    <p class="note">Each step, every class splits its light evenly into its 5 neighbours (<span class="mono">p ↦ p T<sub>q</sub>/(q + 1)</span>),
    so the front moves out one ring per step: the light cone. Paths that meet add their light. Some light also comes back toward the
    source. After a few steps every class glows evenly, and that even glow is the <b>photon</b>: its Hecke value is q + 1, at the
    touch, so it never changes. What is left above or below the even glow is <b>matter</b>. It fades by a factor of at most
    2√q/(q + 1) = 1/cosh(touch) = 0.8 per step (RH.TowerTouch.tower_contraction). The total light is conserved.</p>
  </div>
  <div class="card" style="margin-top:14px">
    <h3 style="margin:0 0 6px;font-size:15px">The ergosphere of the probe prime (2), with this page's matter on it</h3>
    <canvas id="ergo" style="width:100%;display:block;cursor:grab"></canvas>
    <div class="legend"><span><i class="sw" style="background:#555"></i>horizon r₊ = 2</span>
    <span><i class="sw" style="background:var(--hi)"></i>outer ergosurface M + √(M² − a² cos²θ); dashed: inner</span>
    <span><i class="sw" style="background:var(--matter)"></i>a matter frequency λ, as the latitude circle θ = arccos(λ/4) on the outer ergosurface</span>
    <span><i class="sw" style="background:var(--photon)"></i>r = M = 5/4, where the ergosurfaces close at the photon (imaginary angle i·touch)</span></div>
    <p class="note">For q = 4 the hole has M = 5/4, a = 1, r₊ = 2, r₋ = ½, touch = log 2. Every matter frequency of the page lies on the outer
    ergosurface, outside the horizon (RH.ErgoTemp.ergo_outside_iff_ramanujan). The edge values λ = ±4 sit at the poles, where the
    ergosurface meets the horizon. λ = 0 sits on the equator, where the ergoregion is widest. The photon is not on the real surface at all:
    it is where the two ergosurfaces close, at the imaginary angle. Drag to turn.</p>
    <p class="note"><b>The flow on the ergosphere.</b> The light on the lattice splits into the page's eigenmodes. Each matter circle shows
    how much of the light is in its mode right now: thick and bright means a lot, faint means little. Blue and red are the two signs.
    Every step multiplies a mode by λ/5. So when you play a pulse, the circles near the equator (λ ≈ 0) go dark almost at once, the
    circles near the poles (λ ≈ ±4) fade slowest, by 0.8 per step, and those with negative λ flip colour every step. The photon's share
    never changes. The hole turns about its spin axis to show its spin; the turning is a display, not part of the mathematics.</p>
  </div>
  <div class="row" style="margin-top:14px">
    <div class="card grow">
      <h3 style="margin:0 0 6px;font-size:15px">The light cone</h3>
      <canvas id="cone" style="width:100%;display:block"></canvas>
      <p class="note">Rows are rings around the source, columns are steps. Each cell is the ring's average light against the even glow.
      The front climbs one ring per step, then every ring settles to the photon level.</p>
    </div>
    <div class="card grow">
      <h3 style="margin:0 0 6px;font-size:15px">Photon and matter</h3>
      <div class="kv" id="readout"></div>
      <svg id="decay" viewBox="0 0 420 220" role="img" aria-label="matter part against the bound" style="margin-top:8px"></svg>
      <div class="legend"><span><i class="sw" style="background:var(--matter)"></i>matter left (mass norm of light minus the even glow)</span>
      <span><i class="sw" style="background:var(--photon)"></i>the bound 0.8<sup>t</sup></span></div>
    </div>
  </div>
</section>

<section id="level3">
  <h2>The level prime (3): the step that builds the pages, and Fricke turning it around</h2>
  <div class="card">
    <p style="margin-top:0">The pages are built by pressing at the prime 3. The <b>step at 3</b> (U<sub>3</sub>) shifts each class one press
    along: it replaces each value by the average over the 9 classes one press deeper. It commutes with the step at (2), so it never moves
    light from one latitude circle to another. Inside a circle it passes light between the <b>copies</b> of one form: a form first seen on
    page m has n − m + 1 copies on page n. They are drawn below as stacked strands, strand 1 on the ergosurface and strand j the copy pressed
    j − 1 more times. Each step at 3 moves every strand's light one strand down, intact, and the light on strand 1 falls in: matter has
    U<sub>3</sub> value 0. So after n − 1 steps at 3, any light is exactly the even glow.</p>
    <p><b>Fricke</b> (W, the Atkin–Lehner involution at 3<sup>n</sup>) turns every chain of copies upside down. Mirror, step, mirror is the
    <b>reversed step</b> U<sub>3</sub>*: light moves up its chain and falls off the top. To watch a chain turn over, press ↓ once and
    then ↕. The step at 3 also turns Fricke-even light into
    Fricke-odd light and back, which the step at (2) never does. The photon is untouched by all of it: U<sub>3</sub> = 9, W = +1.</p>
    <div class="row" style="align-items:center;margin-bottom:8px">
      <label>Page <select id="fpage"></select></label>
      <label class="muted" style="font-size:13px">start <select id="fstart"><option value="one">light at one class</option><option value="even">a class and its mirror (Fricke-even)</option><option value="odd">a class minus its mirror (Fricke-odd, signed)</option></select></label>
      <button id="fU">Step at 3 ↓</button><button id="fUt">Reversed step ↑ (Fricke)</button><button id="fW">Mirror W ↕</button>
      <button id="f2">Step at (2)</button><button id="fplayU">Play ↓</button><button id="fplayUt">Play ↑</button><button id="freset">Reset</button>
    </div>
    <div class="row">
      <div class="grow" style="flex:3"><canvas id="ergo3" style="width:100%;display:block;cursor:grab"></canvas></div>
      <div class="grow" style="flex:2"><div class="kv" id="fread"></div>
        <div id="fbar" style="display:flex;height:14px;border-radius:4px;overflow:hidden;margin:10px 0 4px;background:var(--soft)"></div>
        <div class="legend" style="margin-top:0"><span><i class="sw" style="background:var(--matter)"></i>Fricke-even matter</span><span><i class="sw" style="background:var(--hi)"></i>Fricke-odd matter</span></div>
        <p class="note" id="fchains"></p></div>
    </div>
    <canvas id="lad" style="width:100%;display:block;margin-top:8px"></canvas>
    <div class="legend"><span>columns: the latitude circles, by their value λ at (2); rows: the strands (copies) of each circle</span>
      <span>↓ the step at 3 moves light down and strand 1 falls in</span><span>↑ the reversed step moves it up and the top falls off</span>
      <span>↕ the mirror turns each chain over</span></div>
    <p class="note">Brightness is each strand's light against the strongest strand now. The hole turns about its spin axis as a display.
    Computed in your browser from the step at (2), the step at 3 and Fricke on each page, exported by hecke_touch/scratch/fricke_level.py
    (classes in that script's own order). Checked there: U<sub>3</sub> rows sum to 9, U<sub>3</sub> commutes with the step at (2),
    W U<sub>3</sub> W = U<sub>3</sub>* exactly, the step at 3 maps each strand only into the one below (to 1e−14) and carries its light there intact (to 1e−15, checked in the
    browser), and any light is
    even after n − 1 steps. Quick tests, not in Lean.</p>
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
    <p>The level prime panel: the step at 3 and Fricke on pages 1–4 from hecke_touch/scratch/fricke_level.py (the classes as
    I<sup>×</sup> \ P¹(ℤ[φ]/3<sup>n</sup>), in that script's order; its step at (2) has the same spectrum as the pages above). Quick tests,
    not in Lean; their notes are in hecke_touch/NOTES.md.</p>
  </div>
</section>
</main>
<script>
const DATA = __DATA__;
const q = DATA.q, RATE = 2 * Math.sqrt(q) / (q + 1), FLOOR = 1e-12;
const css = n => getComputedStyle(document.documentElement).getPropertyValue(n).trim();
const svgNS = 'http://www.w3.org/2000/svg';
const el = (t, a, p) => { const e = document.createElementNS(svgNS, t); for (const k in a) e.setAttribute(k, a[k]); if (p) p.appendChild(e); return e; };
const hex = h => { h = h.replace('#', ''); if (h.length === 3) h = h.split('').map(c => c + c).join(''); return [0, 2, 4].map(k => parseInt(h.slice(k, k + 2), 16)); };
const lerp = (a, b, s) => a.map((x, k) => Math.round(x + (b[k] - x) * s));
const rgb = c => 'rgb(' + c.join(',') + ')';
let P3 = null, yaw = 0.6, pitch = 0.35, drag = null, dragged = false, ph = [], phNext = [], trail = [], pg, m, M, src = 0, dist, depth, pos, rad, p, t, hist, cone, flows, playing = false, phase = 0, last = 0;

// light level g = density / photon level: 0 dark, 1 the even glow, above 1 hotter
function glow(g) {
  const dark = [17, 17, 17], ph = hex(css('--photon') || '#b7791f'), hot = [255, 243, 196];
  if (!(g > 0)) return rgb(dark);
  if (g <= 1) return rgb(lerp(dark, ph, Math.pow(g, 0.6)));
  return rgb(lerp(ph, hot, Math.min(1, Math.log(g) / Math.log(30))));
}
function bfs(s) {
  const h = pg.classes, d = Array(h).fill(-1); d[s] = 0; const Q = [s];
  while (Q.length) { const i = Q.shift(); for (let j = 0; j < h; j++) if ((pg.B[i][j] || pg.B[j][i]) && d[j] < 0) { d[j] = d[i] + 1; Q.push(j); } }
  return d;
}
function layout() {
  const h = pg.classes; dist = bfs(src); depth = Math.max(...dist);
  const ang = Array(h).fill(0), rings = [];
  for (let r = 0; r <= depth; r++) rings.push([...Array(h).keys()].filter(i => dist[i] === r));
  for (let r = 1; r <= depth; r++) {
    const key = i => { let x = 0, y = 0; for (let j = 0; j < h; j++) if (dist[j] === r - 1 && (pg.B[i][j] || pg.B[j][i])) { x += Math.cos(ang[j]); y += Math.sin(ang[j]); } return Math.atan2(y, x); };
    const ks = rings[r].map(i => [i, r === 1 ? 0 : key(i)]).sort((a, b) => a[1] - b[1]);
    ks.forEach(([i], k) => { ang[i] = 2 * Math.PI * (k + 0.5) / ks.length + (r % 2 ? 0 : Math.PI / ks.length); });
  }
  pos = [...Array(h).keys()].map(i => [ang[i], dist[i]]);
  // ring radii by area: ring r sits at the middle of an annulus whose area is proportional to its number of classes
  let cum = 0; rad = rings.map(rg => { const r = Math.sqrt((cum + rg.length / 2) / h); cum += rg.length; return r; }); rad[0] = 0;
  // 3D: ring r on a sphere of radius rad[r], its classes spread by a Fibonacci lattice in the order of their 2D angles
  P3 = Array(h);
  rings.forEach((rg, r) => { const ord = rg.slice().sort((a, b) => ang[a] - ang[b]);
    ord.forEach((i, k) => { if (r === 0) { P3[i] = [0, 0, 0]; return; }
      const n = ord.length, z = 1 - 2 * (k + 0.5) / n, rho = Math.sqrt(Math.max(0, 1 - z * z)), phi = k * 2.399963;
      P3[i] = [rad[r] * rho * Math.cos(phi), rad[r] * rho * Math.sin(phi), rad[r] * z]; }); });
}
function reset() {
  m = pg.units.map(u => 1 / u); M = m.reduce((a, b) => a + b, 0);
  ph = Array(nPh()).fill(src); trail = [src];
  p = pg.units.map((_, i) => i === src ? 1 : 0); t = 0; phase = 0;
  { const E = eig(), a0 = modeAmps(E); amp0 = Math.max(0, ...a0.filter((_, k) => Math.abs(E.vals[k] - (q + 1)) > 1e-6).map(Math.abs)); } hist = [matter()]; cone = [ringLight()]; computeFlows();
  drawAll();
}
function dens(i) { return p[i] / m[i]; }
function matter() { const c = 1 / M; return Math.sqrt(p.reduce((s, x, i) => s + m[i] * (x / m[i] - c) ** 2, 0)); }
function ringLight() { const c = 1 / M, out = []; for (let r = 0; r <= depth; r++) { let a = 0, b = 0; for (let i = 0; i < pg.classes; i++) if (dist[i] === r) { a += p[i]; b += m[i]; } out.push((a / b) / c); } return out; }
function nPh() { return +document.getElementById('nph').value; }
function hop(i) { let r = Math.random() * (q + 1); for (let j = 0; j < pg.classes; j++) { r -= pg.B[i][j]; if (r < 0) return j; } return i; }
function computeFlows() { phNext = ph.map(hop); flows = []; for (let i = 0; i < pg.classes; i++) if (p[i] > 0) for (let j = 0; j < pg.classes; j++) if (pg.B[i][j]) flows.push([i, j, p[i] * pg.B[i][j] / (q + 1)]); }
function advance() {
  const h = pg.classes, np = Array(h).fill(0);
  for (let i = 0; i < h; i++) for (let j = 0; j < h; j++) np[j] += p[i] * pg.B[i][j] / (q + 1);
  ph = phNext; if (ph.length) { trail.push(ph[0]); if (trail.length > 25) trail.shift(); }
  p = np; t++; hist.push(matter()); cone.push(ringLight()); computeFlows();
}
function canvasSize(cv, hFrac) { const w = cv.clientWidth, dpr = window.devicePixelRatio || 1, h = Math.round(w * hFrac);
  if (cv.width !== Math.round(w * dpr)) { cv.width = Math.round(w * dpr); cv.height = Math.round(h * dpr); cv.style.height = h + 'px'; }
  const ctx = cv.getContext('2d'); ctx.setTransform(dpr, 0, 0, dpr, 0, 0); return [ctx, w, h]; }
const is3d = () => document.getElementById('view3d').checked;
function xy(i, W, H) {
  if (is3d() && P3 && depth) { const [x, y, z] = P3[i], cy = Math.cos(yaw), sy = Math.sin(yaw), cp = Math.cos(pitch), sp = Math.sin(pitch);
    const x1 = x * cy + z * sy, z1 = -x * sy + z * cy, y1 = y * cp - z1 * sp, z2 = y * sp + z1 * cp, D0 = rad[depth];
    const R = Math.min(W, H) / 2 - 22, f = 3 / (3 + z2 / D0); return [W / 2 + R * x1 / D0 * f, H / 2 + R * y1 / D0 * f]; }
  const R = Math.min(W, H) / 2 - 22, rr = depth ? R * rad[pos[i][1]] / rad[depth] : 0; return [W / 2 + rr * Math.cos(pos[i][0]), H / 2 + rr * Math.sin(pos[i][0])]; }
function drawLattice() {
  const cv = document.getElementById('lat'), [ctx, W, H] = canvasSize(cv, 0.72);
  ctx.clearRect(0, 0, W, H);
  if (pg.classes === 1) { ctx.fillStyle = css('--muted'); ctx.font = '14px sans-serif'; ctx.textAlign = 'center';
    ctx.fillText('One class: all its light is already the even glow, the photon.', W / 2, H / 2 - 40);
    ctx.beginPath(); ctx.arc(W / 2, H / 2 + 10, 26, 0, 7); ctx.fillStyle = glow(1); ctx.fill(); return; }
  ctx.strokeStyle = css('--grid'); ctx.lineWidth = 1;
  const R = Math.min(W, H) / 2 - 22;
  if (!is3d()) for (let r = 1; r <= depth; r++) { ctx.beginPath(); ctx.arc(W / 2, H / 2, R * rad[r] / rad[depth], 0, 7); ctx.stroke(); }
  ctx.strokeStyle = css('--edge'); ctx.globalAlpha = pg.classes > 40 ? 0.22 : 0.5;
  for (let i = 0; i < pg.classes; i++) for (let j = i + 1; j < pg.classes; j++) if (pg.B[i][j] || pg.B[j][i]) {
    const a = xy(i, W, H), b = xy(j, W, H); ctx.lineWidth = Math.min(3, 0.6 * Math.max(pg.B[i][j], pg.B[j][i])); ctx.beginPath(); ctx.moveTo(a[0], a[1]); ctx.lineTo(b[0], b[1]); ctx.stroke(); }
  ctx.globalAlpha = 1;
  if (nPh() > 0) {
    const ease2 = phase * phase * (3 - 2 * phase);
    if (trail.length > 1) { for (let k = 1; k < trail.length; k++) { const A = xy(trail[k - 1], W, H), B = xy(trail[k], W, H);
      ctx.strokeStyle = 'rgba(214,36,110,' + (0.15 + 0.85 * k / trail.length) + ')'; ctx.lineWidth = 3; ctx.beginPath(); ctx.moveTo(A[0], A[1]); ctx.lineTo(B[0], B[1]); ctx.stroke(); } }
    ph.forEach((i, k) => { const j = phNext[k], A = xy(i, W, H), B = xy(j, W, H); let x, y;
      if (i === j) { const th = 2 * Math.PI * ease2; x = A[0] + 9 * Math.cos(th) - 9; y = A[1] + 9 * Math.sin(th); }
      else { x = A[0] + (B[0] - A[0]) * ease2; y = A[1] + (B[1] - A[1]) * ease2; }
      ctx.beginPath(); ctx.arc(x, y, k === 0 ? 6 : (ph.length > 100 ? 2 : 3.5), 0, 7); ctx.fillStyle = k === 0 ? '#d6246e' : 'rgba(14,165,233,0.85)'; ctx.fill();
      if (k === 0) { ctx.lineWidth = 2; ctx.strokeStyle = '#ffffff'; ctx.stroke(); } });
  }
  // packets in flight
  const fmax = Math.max(1e-300, ...flows.map(f => f[2])), ease = phase * phase * (3 - 2 * phase);
  if (nPh() === 0) for (const [i, j, a] of flows) {
    const s = Math.sqrt(a / fmax); if (s < 0.03) continue;
    const A = xy(i, W, H), B = xy(j, W, H); let x, y;
    if (i === j) { const th = 2 * Math.PI * ease; x = A[0] + 9 * Math.cos(th) - 9; y = A[1] + 9 * Math.sin(th); }
    else { x = A[0] + (B[0] - A[0]) * ease; y = A[1] + (B[1] - A[1]) * ease; }
    ctx.beginPath(); ctx.arc(x, y, 2 + 5 * s, 0, 7); ctx.fillStyle = '#ffcf5a'; ctx.globalAlpha = 0.45 + 0.55 * s; ctx.fill();
  }
  ctx.globalAlpha = 1;
  const c = 1 / M, rmax = pg.classes > 40 ? 6.5 : 12, mmax = Math.max(...m);
  for (let i = 0; i < pg.classes; i++) {
    const [x, y] = xy(i, W, H), r = Math.max(3.5, rmax * Math.sqrt(m[i] / mmax)), g = dens(i) / c;
    ctx.beginPath(); ctx.arc(x, y, r, 0, 7); ctx.fillStyle = glow(g); ctx.fill();
    ctx.lineWidth = i === src ? 2.5 : 0.8; ctx.strokeStyle = i === src ? css('--accent') : css('--line'); ctx.stroke();
  }
}
function drawCone() {
  const cv = document.getElementById('cone'), [ctx, W, H] = canvasSize(cv, 0.55), T = Math.max(16, cone.length);
  ctx.clearRect(0, 0, W, H); if (pg.classes === 1) return;
  const L = 52, B = 22, cw = (W - L - 6) / T, ch = (H - B - 6) / (depth + 1);
  ctx.font = '11px sans-serif'; ctx.fillStyle = css('--muted'); ctx.textAlign = 'right';
  for (let r = 0; r <= depth; r++) ctx.fillText('ring ' + r, L - 4, 6 + ch * (r + 0.65));
  ctx.textAlign = 'center'; for (let s = 0; s < T; s += Math.ceil(T / 8)) ctx.fillText(s, L + cw * (s + 0.5), H - 6);
  cone.forEach((row, s) => row.forEach((g, r) => { ctx.fillStyle = glow(g); ctx.fillRect(L + cw * s + 0.5, 6 + ch * r + 0.5, cw - 1, ch - 1); }));
}
function readout() {
  const n = hist[hist.length - 1], fl = n <= FLOOR * hist[0], ratio = t > 0 && !fl ? n / hist[hist.length - 2] : NaN;
  const lit = p.filter((x, i) => x / m[i] > 0.01 / M).length, tot = p.reduce((a, b) => a + b, 0);
  document.getElementById('tcount').textContent = 'step ' + t;
  document.getElementById('readout').innerHTML =
    '<b>classes lit</b><span class="mono">' + lit + ' of ' + pg.classes + '</span>' +
    '<b>total light</b><span class="mono">' + tot.toFixed(12) + ' (conserved)</span>' +
    (ph.length ? '<b>photon 1</b><span class="mono">class ' + (ph[0] + 1) + ', ring ' + dist[ph[0]] + '</span>' : '') +
    '<b>matter left</b><span class="mono">' + (hist[0] ? (n / hist[0]).toExponential(2) + ' of the start' : 'none: one class') + '</span>' +
    '<b>this step</b><span class="mono">' + (fl ? 'at floating-point precision' : isNaN(ratio) ? '—' : '× ' + ratio.toFixed(4) + '  (bound × ' + RATE.toFixed(4) + ')') + '</span>';
}
function drawDecay() {
  const g = document.getElementById('decay'); g.innerHTML = '';
  const W = 420, H = 220, L = 44, R = 8, T = 8, Bm = 26, n = Math.max(20, hist.length - 1);
  el('rect', {x: L, y: T, width: W - L - R, height: H - T - Bm, fill: 'none', stroke: css('--line')}, g);
  if (!hist[0]) return;
  const vals = hist.map(v => v / hist[0]).filter(v => v > FLOOR), lo = Math.min(n * Math.log10(RATE), ...vals.map(Math.log10)) - 0.3, hi = 0.15;
  const X = s => L + (W - L - R) * s / n, Y = v => T + (H - T - Bm) * (hi - v) / (hi - lo);
  for (let e = Math.ceil(lo); e <= 0; e++) { el('line', {x1: L, x2: W - R, y1: Y(e), y2: Y(e), stroke: css('--grid')}, g);
    const tx = el('text', {x: L - 4, y: Y(e) + 4, 'text-anchor': 'end', fill: css('--muted'), 'font-size': 10}, g); tx.textContent = '1e' + e; }
  el('polyline', {points: [0, n].map(s => X(s) + ',' + Y(s * Math.log10(RATE))).join(' '), fill: 'none', stroke: css('--photon'), 'stroke-width': 2, 'stroke-dasharray': '5 4'}, g);
  el('polyline', {points: hist.map((v, s) => v / hist[0] > FLOOR ? X(s) + ',' + Y(Math.log10(v / hist[0])) : '').join(' '), fill: 'none', stroke: css('--matter'), 'stroke-width': 2}, g);
  const tx = el('text', {x: (L + W) / 2, y: H - 6, 'text-anchor': 'middle', fill: css('--muted'), 'font-size': 11}, g); tx.textContent = 'step';
}
let eyaw = 0.5, epitch = 0.35, edrag = null, amp0 = 0; const EIG = {};
// eigenmodes of the Hecke operator, symmetric for the masses: S = diag(sqrt m) B diag(1/sqrt m), by Jacobi rotations
function eig() {
  if (EIG[pg.page]) return EIG[pg.page];
  const n = pg.classes, sm = pg.units.map(u => Math.sqrt(1 / u)), A = pg.B.map((row, i) => row.map((b, j) => sm[i] * b / sm[j]));
  for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) { const v = (A[i][j] + A[j][i]) / 2; A[i][j] = A[j][i] = v; }
  const V = A.map((_, i) => A.map((_, j) => (i === j ? 1 : 0)));
  for (let sweep = 0; sweep < 60; sweep++) {
    let off = 0; for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) off += A[i][j] * A[i][j]; if (off < 1e-22) break;
    for (let a = 0; a < n; a++) for (let b = a + 1; b < n; b++) { const apq = A[a][b]; if (Math.abs(apq) < 1e-15) continue;
      const th = (A[b][b] - A[a][a]) / (2 * apq), tt = Math.sign(th || 1) / (Math.abs(th) + Math.sqrt(th * th + 1)), c = 1 / Math.sqrt(tt * tt + 1), s2 = tt * c;
      for (let r = 0; r < n; r++) { const arp = A[r][a], arq = A[r][b]; A[r][a] = c * arp - s2 * arq; A[r][b] = s2 * arp + c * arq; }
      for (let r = 0; r < n; r++) { const apr = A[a][r], aqr = A[b][r]; A[a][r] = c * apr - s2 * aqr; A[b][r] = s2 * apr + c * aqr; }
      for (let r = 0; r < n; r++) { const vrp = V[r][a], vrq = V[r][b]; V[r][a] = c * vrp - s2 * vrq; V[r][b] = s2 * vrp + c * vrq; } } }
  return EIG[pg.page] = {vals: A.map((r, i) => r[i]), V, sm};
}
// the light's amplitude in each mode: u = sqrt(m) * density, amplitude_k = v_k . u
function modeAmps(E) { const n = pg.classes, u = p.map((x, i) => E.sm[i] * x / m[i]); return E.vals.map((_, k) => { let a = 0; for (let i = 0; i < n; i++) a += E.V[i][k] * u[i]; return a; }); }
function drawErgo() {
  const cv = document.getElementById('ergo'), [ctx, W, H] = canvasSize(cv, 0.6), Mh = 5 / 4, ah = 1, S = (Math.min(W, H) / 2 - 14) / (2 * Mh);
  ctx.clearRect(0, 0, W, H);
  const cyw = Math.cos(eyaw), syw = Math.sin(eyaw), cp = Math.cos(epitch), sp = Math.sin(epitch);
  const P = (r, th, ph) => { const x = r * Math.sin(th) * Math.cos(ph), y = r * Math.sin(th) * Math.sin(ph), z = r * Math.cos(th);
    const x1 = x * cyw + y * syw, y1 = -x * syw + y * cyw, zz = z * cp - y1 * sp; return [W / 2 + S * x1, H / 2 - S * zz]; };
  const rOut = th => Mh + Math.sqrt(Math.max(0, Mh * Mh - ah * ah * Math.cos(th) ** 2)), rIn = th => Mh - Math.sqrt(Math.max(0, Mh * Mh - ah * ah * Math.cos(th) ** 2));
  const surf = (rf, color, dash, width) => { ctx.strokeStyle = color; ctx.setLineDash(dash); ctx.lineWidth = width;
    for (let k = 0; k < 12; k++) { const ph = k * Math.PI / 6; ctx.beginPath(); for (let j = 0; j <= 60; j++) { const th = j * Math.PI / 60, q2 = P(rf(th), th, ph); j ? ctx.lineTo(q2[0], q2[1]) : ctx.moveTo(q2[0], q2[1]); } ctx.stroke(); }
    for (let j = 1; j < 6; j++) { const th = j * Math.PI / 6; ctx.beginPath(); for (let k = 0; k <= 72; k++) { const q2 = P(rf(th), th, k * Math.PI / 36); k ? ctx.lineTo(q2[0], q2[1]) : ctx.moveTo(q2[0], q2[1]); } ctx.stroke(); }
    ctx.setLineDash([]); };
  ctx.globalAlpha = 0.35; surf(() => 2, '#555', [], 1); surf(() => Mh, css('--photon'), [4, 4], 1); surf(rIn, css('--hi'), [3, 3], 1);
  ctx.globalAlpha = 0.6; surf(rOut, css('--hi'), [], 1.2); ctx.globalAlpha = 1;
  const E = eig(), lam = pg.spectrum, f = phase * phase * (3 - 2 * phase);
  const amp = modeAmps(E).map((a, k) => a * (1 - f + f * E.vals[k] / (q + 1)));
  const matter = E.vals.map((l, k) => Math.abs(l - (q + 1)) < 1e-6 ? 0 : Math.abs(amp[k])), cur = Math.max(1e-300, ...matter);
  E.vals.forEach((l, k) => { if (Math.abs(l - (q + 1)) < 1e-6) return;
    const w = Math.min(1, matter[k] / cur), th = Math.acos(Math.max(-1, Math.min(1, l / 4)));
    ctx.strokeStyle = amp[k] >= 0 ? css('--matter') : css('--hi'); ctx.lineWidth = 0.4 + 3.6 * Math.sqrt(w); ctx.globalAlpha = 0.08 + 0.92 * Math.sqrt(w);
    ctx.beginPath(); for (let j = 0; j <= 72; j++) { const q2 = P(rOut(th), th, j * Math.PI / 36); j ? ctx.lineTo(q2[0], q2[1]) : ctx.moveTo(q2[0], q2[1]); } ctx.stroke(); });
  ctx.globalAlpha = 1; ctx.fillStyle = css('--muted'); ctx.font = '12px sans-serif';
  ctx.fillText('page ' + pg.page + ', step ' + (t + f).toFixed(1) + ': brightness = each mode against the strongest now; matter left ' + (amp0 > 0 ? (cur / amp0).toExponential(1) : '0') + ' of the start', 10, H - 8);
  const top = P(2.6, 0, 0); ctx.fillText('spin axis', top[0] + 4, Math.max(12, top[1]));
}
function drawAll() { drawLattice(); drawCone(); readout(); drawDecay(); drawErgo(); }
(() => { const cv = document.getElementById('ergo');
  cv.addEventListener('pointerdown', ev => { edrag = [ev.clientX, ev.clientY]; });
  window.addEventListener('pointermove', ev => { if (!edrag) return; eyaw += (ev.clientX - edrag[0]) * 0.01; epitch = Math.max(-1.4, Math.min(1.4, epitch + (ev.clientY - edrag[1]) * 0.01)); edrag = [ev.clientX, ev.clientY]; drawErgo(); });
  window.addEventListener('pointerup', () => { edrag = null; });
  // the hole turns about its spin axis (a display of its spin a = 1; faster while light flows)
  setInterval(() => { if (edrag) return; eyaw += playing ? 0.03 : 0.008; if (!playing) drawErgo(); }, 40); })();
let timer = null;
function tick() {
  if (!playing) return;
  const now = performance.now(), dt = Math.min(1000, now - (last || now)); last = now;
  phase += dt / +document.getElementById('speed').value; if (is3d()) yaw += 0.003 * dt / 30;
  if (phase >= 1) { phase = 0; advance(); drawCone(); readout(); drawDecay();
    if (t >= 40 || hist[hist.length - 1] <= FLOOR * hist[0]) { setPlay(false); } }
  drawLattice(); drawErgo();
}
function setPlay(v) {
  playing = v; document.getElementById('play').textContent = v ? 'Pause' : 'Play';
  if (timer) { clearInterval(timer); timer = null; }
  if (v) { last = 0; timer = setInterval(tick, 30); }
}
function setPage(k) { pg = DATA.pages[k]; src = 0; setPlay(false); layout(); reset(); }
const latcv = document.getElementById('lat');
latcv.addEventListener('pointerdown', ev => { drag = [ev.clientX, ev.clientY]; dragged = false; });
window.addEventListener('pointermove', ev => { if (!drag || !is3d()) return; const dx = ev.clientX - drag[0], dy = ev.clientY - drag[1];
  if (Math.abs(dx) + Math.abs(dy) > 2) dragged = true; yaw += dx * 0.01; pitch = Math.max(-1.4, Math.min(1.4, pitch + dy * 0.01)); drag = [ev.clientX, ev.clientY]; drawLattice(); });
window.addEventListener('pointerup', () => { drag = null; });
document.getElementById('view3d').addEventListener('change', drawLattice);
latcv.addEventListener('click', ev => {
  if (dragged) { dragged = false; return; }
  if (pg.classes === 1) return; const cv = ev.currentTarget, rect = cv.getBoundingClientRect(), W = rect.width, H = rect.height;
  let best = -1, bd = 1e9; for (let i = 0; i < pg.classes; i++) { const [x, y] = xy(i, W, H), d = Math.hypot(x - (ev.clientX - rect.left), y - (ev.clientY - rect.top)); if (d < bd) { bd = d; best = i; } }
  if (bd < 24) { src = best; setPlay(false); layout(); reset(); }
});
const sel = document.getElementById('page');
DATA.pages.forEach((pp, k) => { const o = document.createElement('option'); o.value = k; o.textContent = pp.page + ' (' + pp.classes + ' class' + (pp.classes > 1 ? 'es' : '') + ')'; sel.appendChild(o); });
sel.value = 3; sel.addEventListener('change', () => setPage(+sel.value));
document.getElementById('nph').addEventListener('change', () => { setPlay(false); reset(); });
document.getElementById('play').onclick = () => setPlay(!playing);
document.getElementById('step').onclick = () => { setPlay(false); if (hist[hist.length - 1] > FLOOR * hist[0]) advance(); phase = 0; drawAll(); };
document.getElementById('reset').onclick = () => { setPlay(false); reset(); };
window.addEventListener('resize', drawAll);
matchMedia('(prefers-color-scheme: dark)').addEventListener('change', () => { drawAll(); drawSpec(); });

function drawSpec() {
  const g = document.getElementById('spec'); g.innerHTML = '';
  const specs = DATA.pages.map(pp => [pp.page, pp.spectrum]).concat([[5, DATA.page5_spectrum]]);
  const W = 640, L = 70, R = 20, rowH = 40, X = v => L + (W - L - R) * (v + 5.5) / 11;
  el('rect', {x: X(4), y: 4, width: X(5) - X(4), height: rowH * specs.length, fill: css('--band')}, g);
  [-4, 0, 4, 5].forEach(v => { el('line', {x1: X(v), x2: X(v), y1: 4, y2: 4 + rowH * specs.length, stroke: css('--grid')}, g);
    const tx = el('text', {x: X(v), y: 18 + rowH * specs.length, 'text-anchor': 'middle', fill: css('--muted'), 'font-size': 11}, g); tx.textContent = v; });
  let seed = 7; const rnd = () => { seed = (seed * 16807) % 2147483647; return seed / 2147483647; };
  specs.forEach(([n, xs], r) => {
    const y = 4 + rowH * r + rowH / 2;
    const tl = el('text', {x: 6, y: y + 4, fill: css('--ink'), 'font-size': 12}, g); tl.textContent = 'page ' + n;
    xs.forEach(v => el('circle', {cx: X(v), cy: y + (rnd() - 0.5) * 14, r: xs.length > 200 ? 1.4 : 3, fill: css('--matter'), 'fill-opacity': 0.75}, g));
    el('circle', {cx: X(5), cy: y, r: 5, fill: css('--photon')}, g);
  });
}
function drawTower() {
  const rows = [['page', 'level', 'classes', 'matter values', 'photon']];
  DATA.pages.forEach(pp => rows.push([pp.page, '3^' + pp.page + ' = ' + pp.level, pp.classes, pp.spectrum.length, 1]));
  rows.push([5, '3^5 = 243', DATA.page5_spectrum.length + 1, DATA.page5_spectrum.length, 1]);
  document.getElementById('tower').innerHTML = rows.map((r, i) => '<tr>' + r.map(x => i ? '<td>' + x + '</td>' : '<th>' + x + '</th>').join('') + '</tr>').join('');
}
// ---- the level prime (3): U_3, its Fricke reversal, and the copies as strands ----
const FR = __FRICKE__;
let F = null, fu = null, fuPrev = null, fph = 1, fdir = 0, fsteps = [], fn0 = 0, fyaw = 0.9, fpitch = 0.35, fdrag = null, flast = 0;
const fz = d => Array.from({length: d}, () => Array(d).fill(0)), feye = d => fz(d).map((r, i) => r.map((_, j) => (i === j ? 1 : 0)));
const fmul = (A, B) => A.map(r => B[0].map((_, j) => r.reduce((s, x, k) => s + x * B[k][j], 0))), ftr = A => A[0].map((_, j) => A.map(r => r[j]));
function jac(A0) {
  const n = A0.length, A = A0.map(r => r.slice()), V = feye(n);
  for (let sweep = 0; sweep < 80; sweep++) {
    let off = 0; for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) off += A[i][j] * A[i][j]; if (off < 1e-26) break;
    for (let a = 0; a < n; a++) for (let b = a + 1; b < n; b++) { const apq = A[a][b]; if (Math.abs(apq) < 1e-16) continue;
      const th = (A[b][b] - A[a][a]) / (2 * apq), tt = Math.sign(th || 1) / (Math.abs(th) + Math.sqrt(th * th + 1)), c = 1 / Math.sqrt(tt * tt + 1), s2 = tt * c;
      for (let r = 0; r < n; r++) { const x = A[r][a], y = A[r][b]; A[r][a] = c * x - s2 * y; A[r][b] = s2 * x + c * y; }
      for (let r = 0; r < n; r++) { const x = A[a][r], y = A[b][r]; A[a][r] = c * x - s2 * y; A[b][r] = s2 * x + c * y; }
      for (let r = 0; r < n; r++) { const x = V[r][a], y = V[r][b]; V[r][a] = c * x - s2 * y; V[r][b] = s2 * x + c * y; } } }
  return {vals: A.map((r, i) => r[i]), V};
}
function fSetup(k) {
  const pf = FR[k], h = pf.classes, dense = rows => rows.map(r => { const a = Array(h).fill(0); for (const j in r) a[+j] = r[j]; return a; });
  const B = dense(pf.B), U = dense(pf.U3), sm = pf.units.map(u => Math.sqrt(1 / u));
  const S = B.map((r, i) => r.map((b, j) => sm[i] * b / sm[j])); for (let i = 0; i < h; i++) for (let j = i + 1; j < h; j++) { const v = (S[i][j] + S[j][i]) / 2; S[i][j] = S[j][i] = v; }
  const Us = U.map((r, i) => r.map((b, j) => sm[i] * b / sm[j]));
  const E = jac(S), ord = E.vals.map((_, i) => i).sort((a, b) => E.vals[a] - E.vals[b]), groups = [];
  for (const i of ord) { const g = groups[groups.length - 1]; if (g && Math.abs(E.vals[i] - g.lam) < 1e-6) g.idx.push(i); else groups.push({lam: E.vals[i], idx: [i]}); }
  for (const g of groups) {
    const d = g.idx.length; g.V = g.idx.map(i => E.V.map(r => r[i])); g.photon = Math.abs(g.lam - (q + 1)) < 1e-6;
    const UV = g.V.map(vb => Us.map(r => r.reduce((s, x, j) => s + x * vb[j], 0)));
    g.N = g.V.map(va => UV.map(w => va.reduce((s, x, i) => s + x * w[i], 0)));
    g.layers = [];
    if (g.photon) { g.layers = [feye(d)]; continue; }
    let Pprev = fz(d), Nj = feye(d);
    for (let j = 1; j <= d; j++) {
      Nj = fmul(Nj, g.N); const J = jac(fmul(ftr(Nj), Nj)), mx = Math.max(1, ...J.vals), P = fz(d);
      J.vals.forEach((v, c) => { if (v < 1e-9 * mx) for (let a = 0; a < d; a++) for (let b = 0; b < d; b++) P[a][b] += J.V[a][c] * J.V[b][c]; });
      g.layers.push(P.map((r, a) => r.map((x, b) => x - Pprev[a][b]))); Pprev = P;
      if (P.reduce((s, r, a) => s + r[a], 0) > d - 0.5) break;
    }
  }
  F = {page: pf.page, h, sm, S, Us, W: pf.W, groups, dmax: Math.max(1, ...groups.filter(g => !g.photon).map(g => g.layers.length))};
  const chains = {}; groups.filter(g => !g.photon).forEach(g => { const dims = g.layers.map(Q => Math.round(Q.reduce((s, r, a) => s + r[a], 0)));
    dims.forEach((dj, j) => { const exact = dj - (dims[j + 1] || 0); if (exact > 0 && j > 0) (chains[j + 1] = chains[j + 1] || []).push(g.lam.toFixed(3) + (exact > 1 ? ' ×' + exact : '')); }); });
  const nNew = groups.filter(g => !g.photon).reduce((s, g) => { const dims = g.layers.map(Q => Math.round(Q.reduce((t2, r, a) => t2 + r[a], 0))); return s + dims[0] - (dims[1] || 0); }, 0);
  document.getElementById('fchains').innerHTML = 'Page ' + F.page + ': ' + (Object.keys(chains).length ? Object.keys(chains).sort().reverse().map(L => 'chains of ' + L + ' copies at λ = ' + chains[L].join(', ') + ' (forms from page ' + (F.page - L + 1) + ')').join('; ') + '; ' : '') + nNew + ' matter mode' + (nNew === 1 ? '' : 's') + ' born on this page (one copy each).';
}
const fUs = u => F.Us.map(r => r.reduce((s, x, j) => s + x * u[j], 0) / 9);
const fUt = u => { const o = Array(F.h).fill(0); for (let i = 0; i < F.h; i++) for (let j = 0; j < F.h; j++) if (F.Us[i][j]) o[j] += F.Us[i][j] * u[i]; return o.map(x => x / 9); };
const fWm = u => u.map((_, i) => u[F.W[i]]);
const f2s = u => F.S.map(r => r.reduce((s, x, j) => s + x * u[j], 0) / (q + 1));
function fEnergy(u) { return F.groups.map(g => { const x = g.V.map(v => v.reduce((s, a, i) => s + a * u[i], 0));
  return g.layers.map(Q => { let s = 0; for (let a = 0; a < x.length; a++) for (let b = 0; b < x.length; b++) s += x[a] * Q[a][b] * x[b]; return Math.max(0, s); }); }); }
const fMatter = en => en.reduce((s, e, gi) => F.groups[gi].photon ? s : s + e.reduce((a, b) => a + b, 0), 0);
function fStart() {
  const mode = document.getElementById('fstart').value, c = F.W.findIndex((w, i) => w !== i), c0 = Math.max(0, c), u = Array(F.h).fill(0);
  const put = (i, a) => { u[i] += a / F.sm[i]; };
  if (mode === 'one' || c < 0) put(c0, 1); else if (mode === 'even') { put(c0, 0.5); put(F.W[c0], 0.5); } else { put(c0, 0.5); put(F.W[c0], -0.5); }
  fu = u; fuPrev = u; fph = 1; fsteps = []; fdir = 0; fn0 = fMatter(fEnergy(u)); fRead(); fDraw();
}
function fAct(kind) { fuPrev = fu; fu = kind === 'U' ? fUs(fu) : kind === 'Ut' ? fUt(fu) : kind === 'W' ? fWm(fu) : f2s(fu); fph = 0; fsteps.push(kind); fRead(); }
function fRead() {
  const en = fEnergy(fu), mat = fMatter(en), ev = fu.map((x, i) => (x + fu[F.W[i]]) / 2), od = fu.map((x, i) => (x - fu[F.W[i]]) / 2);
  const ph = en[F.groups.findIndex(g => g.photon)][0], evm = Math.max(0, ev.reduce((s, x) => s + x * x, 0) - ph), odm = od.reduce((s, x) => s + x * x, 0);
  const a = fWm(fUs(fWm(fu))), b = fUt(fu), diff = Math.max(...a.map((x, i) => Math.abs(x - b[i]))) / Math.max(1e-300, ...b.map(Math.abs));
  const name = {U: '↓3', Ut: '↑3', W: 'W', T2: '(2)'};
  document.getElementById('fread').innerHTML =
    '<b>moves so far</b><span class="mono">' + (fsteps.length ? fsteps.map(k => name[k]).join(' ') : 'none') + '</span>' +
    '<b>matter left</b><span class="mono">' + (fn0 > 0 ? (mat / fn0 < 1e-24 ? '0 (exactly even)' : Math.sqrt(mat / fn0).toExponential(2) + ' of the start') : 'none') + '</span>' +
    '<b>Fricke-odd share</b><span class="mono">' + (mat > 1e-24 * Math.max(fn0, 1e-300) ? (100 * odm / (evm + odm)).toFixed(1) + '% of the matter' : '—') + '</span>' +
    '<b>W·↓3·W vs ↑3</b><span class="mono">differ by ' + diff.toExponential(1) + ' on this light</span>';
  const tot = evm + odm, bar = document.getElementById('fbar');
  bar.innerHTML = tot > 1e-24 * Math.max(fn0, 1e-300) ? '<div style="width:' + (100 * evm / tot) + '%;background:var(--matter)"></div><div style="width:' + (100 * odm / tot) + '%;background:var(--hi)"></div>' : '';
}
function fDraw() {
  const s = fph * fph * (3 - 2 * fph), u = fu.map((x, i) => (1 - s) * fuPrev[i] + s * x), en = fEnergy(u);
  let emax = 1e-300; en.forEach((e, gi) => { if (!F.groups[gi].photon) e.forEach(x => { if (x > emax) emax = x; }); });
  const lit = fMatter(en) > 1e-24 * Math.max(fn0, 1e-300);
  // the ergosphere with each circle's copies stacked outward
  { const cv = document.getElementById('ergo3'), [ctx, W, H] = canvasSize(cv, 0.72), Mh = 5 / 4, ah = 1, S = (Math.min(W, H) / 2 - 16) / 3.1;
    ctx.clearRect(0, 0, W, H);
    const cyw = Math.cos(fyaw), syw = Math.sin(fyaw), cp = Math.cos(fpitch), sp = Math.sin(fpitch);
    const P = (r, th, phh) => { const x = r * Math.sin(th) * Math.cos(phh), y = r * Math.sin(th) * Math.sin(phh), z = r * Math.cos(th);
      const x1 = x * cyw + y * syw, y1 = -x * syw + y * cyw, zz = z * cp - y1 * sp; return [W / 2 + S * x1, H / 2 - S * zz]; };
    const rOut = th => Mh + Math.sqrt(Math.max(0, Mh * Mh - ah * ah * Math.cos(th) ** 2));
    const ring = (rf, th) => { ctx.beginPath(); for (let k = 0; k <= 72; k++) { const q2 = P(rf, th, k * Math.PI / 36); k ? ctx.lineTo(q2[0], q2[1]) : ctx.moveTo(q2[0], q2[1]); } ctx.stroke(); };
    ctx.globalAlpha = 0.3; ctx.strokeStyle = '#555'; ctx.lineWidth = 1;
    for (let k = 0; k < 12; k++) { const phh = k * Math.PI / 6; ctx.beginPath(); for (let j = 0; j <= 60; j++) { const th = j * Math.PI / 60, q2 = P(2, th, phh); j ? ctx.lineTo(q2[0], q2[1]) : ctx.moveTo(q2[0], q2[1]); } ctx.stroke(); }
    ctx.strokeStyle = css('--hi'); ctx.globalAlpha = 0.45;
    for (let k = 0; k < 12; k++) { const phh = k * Math.PI / 6; ctx.beginPath(); for (let j = 0; j <= 60; j++) { const th = j * Math.PI / 60, q2 = P(rOut(th), th, phh); j ? ctx.lineTo(q2[0], q2[1]) : ctx.moveTo(q2[0], q2[1]); } ctx.stroke(); }
    F.groups.forEach((g, gi) => { if (g.photon) return; const th = Math.acos(Math.max(-1, Math.min(1, g.lam / 4)));
      g.layers.forEach((_, j) => { const rr = rOut(th) * (1 + 0.11 * j), w = Math.sqrt(en[gi][j] / emax);
        ctx.setLineDash([2, 3]); ctx.globalAlpha = 0.18; ctx.lineWidth = 0.6; ctx.strokeStyle = css('--muted'); ring(rr, th); ctx.setLineDash([]);
        if (lit && w > 0.02) { ctx.globalAlpha = 0.1 + 0.9 * w; ctx.lineWidth = 0.5 + 3.5 * w; ctx.strokeStyle = css('--matter'); ring(rr, th); } }); });
    ctx.globalAlpha = 1; ctx.fillStyle = css('--muted'); ctx.font = '12px sans-serif';
    ctx.fillText('page ' + F.page + ' at (2): strand j = the copy pressed j − 1 more times at 3, stacked outward', 10, H - 8);
    const top = P(3, 0, 0); ctx.fillText('spin axis', top[0] + 4, Math.max(12, top[1])); }
  // the ladder: circles by lambda, strands by row
  { const cv = document.getElementById('lad'), [ctx, W, H] = canvasSize(cv, 0.26), L = 70, R = 10, T = 8, Bm = 22, rows = F.dmax;
    ctx.clearRect(0, 0, W, H); const X = v => L + (W - L - R) * (v + 4.3) / 8.6, rh = (H - T - Bm) / rows, cw = Math.max(4, (W - L - R) / 110);
    ctx.font = '11px sans-serif'; ctx.textAlign = 'right'; ctx.fillStyle = css('--muted');
    for (let j = 0; j < rows; j++) ctx.fillText('strand ' + (j + 1), L - 6, T + rh * (rows - j - 0.5) + 4);
    ctx.textAlign = 'center'; [-4, -2, 0, 2, 4].forEach(v => ctx.fillText(v, X(v), H - 6));
    ctx.strokeStyle = css('--hi'); ctx.lineWidth = 1.5; ctx.beginPath(); ctx.moveTo(L, H - Bm); ctx.lineTo(W - R, H - Bm); ctx.stroke();
    F.groups.forEach((g, gi) => { if (g.photon) return; g.layers.forEach((_, j) => { const x = X(g.lam) - cw / 2, y = T + rh * (rows - j - 1) + 2, w = Math.sqrt(en[gi][j] / emax);
      ctx.globalAlpha = 1; ctx.strokeStyle = css('--line'); ctx.lineWidth = 1; ctx.strokeRect(x, y, cw, rh - 4);
      if (lit && w > 0.02) { ctx.globalAlpha = 0.15 + 0.85 * w; ctx.fillStyle = css('--matter'); ctx.fillRect(x, y, cw, rh - 4); } }); });
    ctx.globalAlpha = 1; ctx.textAlign = 'left'; ctx.fillStyle = css('--muted'); ctx.fillText('λ at (2)', 6, H - 6); }
}
function fSetPage(k) { fSetup(k); fStart(); }
(() => {
  const fs = document.getElementById('fpage');
  FR.forEach((pf, k) => { if (pf.classes < 2) return; const o = document.createElement('option'); o.value = k; o.textContent = pf.page + ' (' + pf.classes + ' classes)'; fs.appendChild(o); });
  fs.value = FR.length - 1; fs.addEventListener('change', () => fSetPage(+fs.value));
  document.getElementById('fstart').addEventListener('change', fStart);
  document.getElementById('fU').onclick = () => { fdir = 0; fAct('U'); };
  document.getElementById('fUt').onclick = () => { fdir = 0; fAct('Ut'); };
  document.getElementById('fW').onclick = () => { fdir = 0; fAct('W'); };
  document.getElementById('f2').onclick = () => { fdir = 0; fAct('T2'); };
  document.getElementById('fplayU').onclick = () => { fdir = 1; };
  document.getElementById('fplayUt').onclick = () => { fdir = -1; };
  document.getElementById('freset').onclick = fStart;
  const cv = document.getElementById('ergo3');
  cv.addEventListener('pointerdown', ev => { fdrag = [ev.clientX, ev.clientY]; });
  window.addEventListener('pointermove', ev => { if (!fdrag) return; fyaw += (ev.clientX - fdrag[0]) * 0.01; fpitch = Math.max(-1.4, Math.min(1.4, fpitch + (ev.clientY - fdrag[1]) * 0.01)); fdrag = [ev.clientX, ev.clientY]; fDraw(); });
  window.addEventListener('pointerup', () => { fdrag = null; });
  setInterval(() => {
    const now = performance.now(), dt = Math.min(1000, now - (flast || now)); flast = now;
    if (!fdrag) fyaw += 0.008;
    if (fph < 1) fph = Math.min(1, fph + dt / 800);
    else if (fdir) { const mat = fMatter(fEnergy(fu)); if (mat > 1e-24 * fn0 && fsteps.length < 16) fAct(fdir > 0 ? 'U' : 'Ut'); else fdir = 0; }
    fDraw();
  }, 40);
  fSetPage(FR.length - 1);
})();
window.addEventListener('resize', () => { if (F) fDraw(); });
setPage(3); drawSpec(); drawTower();
</script>
</body>
</html>
"""


def main():
    data = json.load(open(SRC))
    for pg in data['pages']:
        assert all(sum(r) == data['q'] + 1 for r in pg['B'])
    fr = []
    for pg in json.load(open(FRK)):
        v = pg['viewer']
        assert all(sum(r) == 5 for r in v['B']) and all(sum(r.values()) == 9 for r in v['U3'])
        assert all(v['W'][v['W'][c]] == c for c in range(pg['classes'])) and pg['W_U3_W_eq_U3_adjoint']
        fr.append({'page': pg['page'], 'level': pg['level'], 'classes': pg['classes'], 'units': v['units'], 'W': v['W'], 'U3': v['U3'],
                   'B': [{str(j): x for j, x in enumerate(r) if x} for r in v['B']]})
    html = (HTML.replace('__NAV__', PAGES_NAV).replace('__DATA__', json.dumps(data, separators=(',', ':')))
            .replace('__FRICKE__', json.dumps(fr, separators=(',', ':'))))
    out = P('dag', 'viewer', 'tower.html')
    open(out, 'w').write(html)
    print(f"wrote dag/viewer/tower.html ({os.path.getsize(out) // 1024} KB), pages "
          + ', '.join(f"{p['page']} ({p['classes']} classes)" for p in data['pages']))


if __name__ == '__main__':
    main()
