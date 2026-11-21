#!/usr/bin/env python3
"""scripts/zerosview.py — write dag/viewer/zeros.html, the Weil form seen from the zeros of ζ.

The page computes, in the browser (float64), the zeros of ζ on the critical line up to height 500 as sign changes of Hardy's
Z(t) (ζ by Euler–Maclaurin), and for one photon-free window g = h/4 − h″ both sides of the explicit formula: the primes side
(archimedean − primes, the frozen weilForm) and the zeros side (Σ over zeros ρ = ½ + iγ of ĝ(γ)²); and for that window and its
mirror image a distance S apart, the pair's form against S from the primes and from the zeros, with the sharp count ψ(x) − ⌊x⌋
and its first Riesz mean on the same axis (the one-sided readers of RH.OneSided). Those numbers are pictures
of the definitions, not receipts and not statuses. Every status shown comes from dag/routes.jsonl.
No library: HTML, CSS and JS inline. Run from the repo root with /usr/bin/python3 (standard library only)."""
import json, os

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
P = lambda *a: os.path.join(ROOT, *a)

NAMED = [
    'RH.P2M.ConnesRZ.explicit_formula', 'RH.Wire.riemannHypothesis_of_weil_eq_onLine',
    'RH.Thesis.PhotonFree.exists_photonFree_window_neg', 'RH.Thesis.PhotonFree.poleMoment_annihilatorOp_eq_zero',
    'RH.Thesis.PhotonFree.photonFree_iff_rh', 'RH.LineCount.riemannHypothesis_iff_count', 'RH.LineCount.N₀_unbounded',
    'RH.LineCount.xi_hardySeq', 'RH.LineCount.N₀_lt_N_of_offline', 'RH.Thesis.CC.cosTransform_Q', 'RH.Thesis.CC.exists_Qpre',
    'RH.Stitch.TransferStep.widen_core',
    'RH.OneSided.riemannHypothesis_of_oneSided_sharp', 'RH.OneSided.riemannHypothesis_of_oneSided_riesz', 'RH.OneSided.errK_one_eq',
    'RH.OneSided.riemannHypothesis_of_oneSided_mertens',
]
# intake theorems named on the page from dag/intake_graph.jsonl (their axioms as Lean printed them; not DAG statuses)
INTAKE_G = [
    'RH.OneSided.isWindow_mirrorWin', 'RH.OneSided.poleMoment_mirrorWin', 'RH.OneSided.weilSB_far_eq', 'RH.OneSided.neg_weilSB_le_of_photonFree',
    'RH.OneSided.riemannHypothesis_of_photonFreePos', 'RH.OneSided.exists_photonFree_window_neg_of_offLine',
]


def main():
    with open(P('dag', 'routes.jsonl'), encoding='utf-8') as f:
        R = {r['name']: r for r in (json.loads(l) for l in f if l.strip())}
    nodes = {n: (None if n not in R else {'o': R[n]['open'], 'd': R[n]['door'], 'e': R[n]['equiv'], 'l': R[n]['live'],
                                          'ro': R[n]['reaches_open']}) for n in NAMED}
    missing = [n for n in NAMED if nodes[n] is None]
    with open(P('dag', 'intake_graph.jsonl'), encoding='utf-8') as f:
        IG = {r['name']: r for r in (json.loads(l) for l in f if l.strip())}
    intake = {n: {'f': IG[n]['source'], 'ax': '[' + ', '.join(sorted(IG[n]['axioms'])) + ']'} for n in INTAKE_G if n in IG}
    missing += [n for n in INTAKE_G if n not in IG]
    blob = json.dumps({'nodes': nodes, 'intake': intake}, ensure_ascii=False, separators=(',', ':')).replace('</', '<\\/')
    out = P('dag', 'viewer', 'zeros.html')
    with open(out, 'w', encoding='utf-8') as f:
        f.write(TEMPLATE.replace('/*__DATA__*/', blob))
    print(f'zerosview: {len(NAMED) + len(INTAKE_G) - len(missing)} named statements found, missing: {missing or "none"}; '
          f'wrote dag/viewer/zeros.html ({os.path.getsize(out) // 1024} KB)')


TEMPLATE = r'''<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Zeros and the Weil form</title>
<style>
:root{
  --bg:#f7f7f5; --panel:#ffffff; --ink:#1d1f23; --muted:#62666e; --line:#d9dad6; --soft:#eeeeea; --grid:#e6e6e2;
  --accent:#2a5bd7; --open:#c2410c; --open-bg:#fff1e8; --sealed:#2f7d4f; --sealed-bg:#ecf6ef;
  --door:#2a5bd7; --equiv:#7c3aed; --equiv-bg:#f3edff; --live:#b7791f; --live-bg:#fff7e3;
  --zero:#e87ba4; --zero-ink:#b0406b; --arch:#2a78d6; --band:rgba(98,102,110,.10);
  --div-neg:#e34948; --div-mid:#f0efec; --div-pos:#2a78d6;
  --mono:ui-monospace,SFMono-Regular,Menlo,Consolas,"DejaVu Sans Mono",monospace;
  --sans:-apple-system,BlinkMacSystemFont,"Segoe UI",Inter,Roboto,Helvetica,Arial,sans-serif;
  --serif:"Iowan Old Style","Palatino Linotype",Palatino,"Book Antiqua",Georgia,serif;
}
@media (prefers-color-scheme: dark){
  :root:not([data-theme="light"]){
    --bg:#15171a; --panel:#1d2024; --ink:#e6e7e9; --muted:#9aa0a8; --line:#33373d; --soft:#25282d; --grid:#2a2d32;
    --accent:#7aa2ff; --open:#ff9b6a; --open-bg:#3a2419; --sealed:#6fcf97; --sealed-bg:#1b2d22;
    --door:#7aa2ff; --equiv:#b794f6; --equiv-bg:#2a2140; --live:#f2c35b; --live-bg:#33290f;
    --zero:#d55181; --zero-ink:#ee8db0; --arch:#3987e5; --band:rgba(154,160,168,.12);
    --div-neg:#e66767; --div-mid:#383835; --div-pos:#3987e5;
  }
}
:root[data-theme="dark"]{
  --bg:#15171a; --panel:#1d2024; --ink:#e6e7e9; --muted:#9aa0a8; --line:#33373d; --soft:#25282d; --grid:#2a2d32;
  --accent:#7aa2ff; --open:#ff9b6a; --open-bg:#3a2419; --sealed:#6fcf97; --sealed-bg:#1b2d22;
  --door:#7aa2ff; --equiv:#b794f6; --equiv-bg:#2a2140; --live:#f2c35b; --live-bg:#33290f;
  --zero:#d55181; --zero-ink:#ee8db0; --arch:#3987e5; --band:rgba(154,160,168,.12);
  --div-neg:#e66767; --div-mid:#383835; --div-pos:#3987e5;
}
*{box-sizing:border-box}
html,body{margin:0;background:var(--bg);color:var(--ink);font:15px/1.55 var(--sans)}
a{color:var(--accent);text-decoration:none} a:hover{text-decoration:underline}
header{position:sticky;top:0;z-index:5;background:var(--panel);border-bottom:1px solid var(--line);padding:5px 12px;
  display:flex;flex-wrap:nowrap;gap:10px;align-items:center}
header h1{font-size:14px;margin:0;font-weight:650;white-space:nowrap}
header nav{display:flex;gap:2px}
header nav.sec{flex:1;min-width:0;overflow-x:auto;white-space:nowrap;scrollbar-width:thin;
  -webkit-mask-image:linear-gradient(90deg,#000 94%,transparent);mask-image:linear-gradient(90deg,#000 94%,transparent)}
header nav a{padding:3px 8px;border-radius:6px;color:var(--ink);font-size:13px;white-space:nowrap}
header nav a:hover{background:var(--soft);text-decoration:none}
header details{position:relative;flex:none}
header summary{list-style:none;cursor:pointer;font-size:13px;padding:3px 10px;border:1px solid var(--line);border-radius:6px;white-space:nowrap}
header summary::-webkit-details-marker{display:none}
header details nav{position:absolute;right:0;top:calc(100% + 6px);flex-direction:column;background:var(--panel);border:1px solid var(--line);
  border-radius:10px;padding:6px;box-shadow:0 6px 24px rgba(0,0,0,.16);min-width:200px}
@media (max-width:600px){header h1{display:none}}
html{scroll-padding-top:calc(var(--hdr,38px) + 10px)}
.spacer{flex:1}
main{max-width:1180px;margin:0 auto;padding:22px 16px 80px}
section{margin:0 0 44px}
h2{font-size:21px;margin:0 0 4px;font-weight:650;letter-spacing:-.01em}
.lede{color:var(--muted);margin:0 0 14px;max-width:860px}
.mono,code{font-family:var(--mono);font-size:12.5px}
.math{font-family:var(--serif);font-size:16px}
.badge{display:inline-block;font-size:11.5px;font-weight:600;padding:1px 7px;border-radius:999px;margin:0 4px 0 0;
  border:1px solid transparent;vertical-align:1px;white-space:nowrap;font-family:var(--sans)}
.b-open{color:var(--open);background:var(--open-bg);border-color:var(--open)}
.b-sealed{color:var(--sealed);background:var(--sealed-bg)}
.b-rests{color:var(--open);border-color:var(--open)}
.b-live{color:var(--live);background:var(--live-bg);border-color:var(--live)}
.b-door{color:var(--door);border-color:var(--door)}
.b-equiv{color:var(--equiv);background:var(--equiv-bg)}
.b-missing{color:var(--muted);border-color:var(--muted)}
.b-intake{color:var(--live);border-color:var(--live)} .axm{color:var(--muted);font-family:var(--mono);font-size:11.5px}
.card{background:var(--panel);border:1px solid var(--line);border-radius:12px;padding:14px 16px}
.chart{background:var(--panel);border:1px solid var(--line);border-radius:12px;padding:12px 14px 10px;min-width:0}
.chart h4{margin:0;font-size:14px;font-weight:650}
.chart .cap{color:var(--muted);font-size:12.5px;margin:2px 0 6px}
.chart svg{display:block;width:100%;overflow:visible}
.grid2{display:grid;grid-template-columns:1fr 1fr;gap:14px}
@media (max-width:820px){.grid2{grid-template-columns:1fr}}
.ax text{fill:var(--muted);font-size:11px;font-family:var(--sans)}
.ax line{stroke:var(--grid);stroke-width:1}
.zero{stroke:var(--muted);stroke-width:1}
.lbl{fill:var(--ink);font-size:11.5px;font-family:var(--sans)}
.lbl.muted{fill:var(--muted)}
.controls{display:flex;flex-wrap:wrap;gap:12px 28px;align-items:center;margin:0 0 12px}
.ctl{display:flex;flex-direction:column;gap:2px;min-width:240px;flex:1}
.ctl label{font-size:13px;color:var(--muted)}
.ctl label b{color:var(--ink);font-variant-numeric:tabular-nums;font-family:var(--mono);font-size:13px}
.ctl input[type=range]{width:100%;accent-color:var(--ink)}
.stats{display:flex;flex-wrap:wrap;gap:10px;margin:0 0 14px}
.stat{background:var(--panel);border:1px solid var(--line);border-radius:10px;padding:8px 14px;min-width:150px}
.stat b{display:block;font-size:20px;font-weight:650;font-variant-numeric:tabular-nums;font-family:var(--mono)}
.stat span{color:var(--muted);font-size:12.5px}
.note{font-size:12.5px;color:var(--muted);margin:8px 0 0}
.legend{display:flex;flex-wrap:wrap;gap:6px 16px;color:var(--muted);font-size:13px;margin:8px 0 0;align-items:center}
.ramp{display:inline-block;width:140px;height:10px;border-radius:3px;background:linear-gradient(90deg,var(--div-neg),var(--div-mid),var(--div-pos));vertical-align:-1px;margin:0 6px}
#mapwrap{position:relative;cursor:crosshair}
#mapwrap canvas{display:block;width:100%;border-radius:6px}
#mapwrap svg{position:absolute;inset:0;width:100%;height:100%;overflow:visible;pointer-events:none}
.readout{font-size:14px;margin:10px 0 0;min-height:3.2em}
.readout .v{font-family:var(--mono);font-size:13px}
.facts div{margin:4px 0;font-size:14px}
#tip{position:fixed;z-index:20;pointer-events:none;background:var(--panel);color:var(--ink);border:1px solid var(--line);
  border-radius:8px;padding:8px 10px;font-size:13px;max-width:340px;box-shadow:0 4px 18px rgba(0,0,0,.14);display:none}
footer{color:var(--muted);font-size:12.5px;border-top:1px solid var(--line);padding-top:12px}
</style>
</head>
<body>
<header>
  <h1>Zeros and the Weil form</h1>
  <nav class="sec"><a href="#bal-s">Two ways</a><a href="#off-s">Off the line</a><a href="#far-s">At a distance</a><a href="#cnt-s">Counting</a></nav>
  <details><summary>Pages ▾</summary><nav><a href="math.html">RH as mathematics</a><a href="routes.html">Routes</a><a href="cusp.html">Photon and cusp</a><a href="holes.html">Holes</a><a href="brandt.html">Brandt joins</a><a href="geometry.html">Geometry</a><a href="kerr.html">Kerr</a><a href="flow.html">Flow</a><a href="new.html">New in Lean</a><a href="results.html">New results</a><a href="loops.html">Loops</a><a href="orbits.html">Orbits</a><a href="step.html">Step</a><a href="levels.html">Levels</a><a href="unfold.html">Unfold</a><a href="codes.html">Codes</a><a href="index.html#/live">Statement graph →</a></nav></details>
</header>
<main>

<section id="bal-s">
  <h2>One number, two ways</h2>
  <p class="lede">The Weil form of a window can be computed from the primes (archimedean part minus the prime sum, the frozen
  <span class="mono">weilForm</span>) or from the zeros of ζ: by the explicit formula each zero ρ = ½ + iγ contributes ĝ(γ)².
  A zero on the line has real γ, so its contribution is a square. Below, one photon-free window g = h/4 − h″, both columns
  computed in your browser, with the zeros found on the line up to height 500.</p>
  <div class="card" style="margin-bottom:14px"><div class="controls">
    <div class="ctl"><label for="xs">level x = <b id="xv"></b> (window on |w| ≤ <b id="av"></b>)</label><input id="xs" type="range" min="1.5" max="13" step="0.01" value="5"></div>
    <div class="ctl"><label for="ws">oscillation of h: cos(ωw), ω = <b id="wv"></b></label><input id="ws" type="range" min="0" max="30" step="0.1" value="0"></div>
  </div></div>
  <div class="stats" id="stats"></div>
  <div class="grid2">
    <div class="chart"><h4>Each zero samples ĝ²</h4><div class="cap">ĝ(τ)² (∫g² = 1); a mark on the curve at each zero height γ; the pair ½ ± iγ adds twice its height</div><div id="c-samp"></div></div>
    <div class="chart"><h4>Adding up the zeros</h4><div class="cap">Σ over zeros with γ ≤ T of 2ĝ(γ)², against W from the primes (dashed)</div><div id="c-part"></div></div>
  </div>
  <p class="note" id="bal-note"></p>
</section>

<section id="off-s">
  <h2>Off the line, a square stops being a square</h2>
  <p class="lede">A zero off the line, ρ = ½ + δ + iγ, comes with 1 − ρ, ρ̄ and 1 − ρ̄. Together they would add
  4 Re ĝ(γ − iδ)², a real part of a square, which can be negative. The map shades Re ĝ(z)² over the critical strip, at the
  point s = ½ + iz, for the window above: blue where a zero there would add, red where it would subtract. On the line every
  point is blue or zero. Click the map to place a hypothetical zero and read its contribution.</p>
  <div class="chart">
    <h4>Re ĝ(z)² over the strip, s = ½ + iz</h4><div class="cap" id="map-cap"></div>
    <div class="controls" style="margin:4px 0 8px"><label style="font-size:13px;color:var(--muted)">shade by
      <select id="mode" style="font:inherit;font-size:13px;padding:3px 8px;border:1px solid var(--line);background:var(--panel);color:var(--ink);border-radius:6px">
        <option value="sign">sign only: cos 2·arg ĝ(z) (+1 on the line)</option><option value="size">sign and size: sign · |Re ĝ(z)²|^1/3</option></select></label></div>
    <div id="mapwrap"><canvas id="map"></canvas><svg id="mapsvg"></svg></div>
    <div class="legend"><span>subtract<span class="ramp"></span>add</span><span id="mode-note"></span>
      <span>· zeros found on the line</span><span>◆ s = 0, 1: ĝ(±i/2) = M₀(g) = 0 for a photon-free window</span></div>
    <div class="readout" id="readout">Click the map.</div>
  </div>
  <div class="card facts" style="margin-top:14px" id="facts"></div>
</section>

<section id="far-s">
  <h2>Positivity at a distance: two pieces read the primes from one side</h2>
  <p class="lede">Take the window above as a piece and set its mirror image a distance S away. The pair is again an even photon-free window,
  of level e<sup>S</sup> times the piece's own, and its form is the two pieces' own energy plus a cross term. Seen from the zeros the cross
  term is a sum of waves in S, one for each zero: 4ĝ(γ)² cos(γS). Seen from the primes it is a reading of the prime powers near
  x = e<sup>S</sup>, each weighed by the overlap of the two pieces at its lag. Positivity says the cross term never falls below minus the
  energy: a bound from one side only. Lean has that one side is enough: for the sharp count ψ(x) − ⌊x⌋ and its Riesz means (sealed), and
  for this pairing itself, where photon-free positivity gives RH without the explicit formula (intake). A zero placed off the line in the map
  above is a wave that grows like e<sup>δS</sup>, so at some distance it takes the pair through the floor.</p>
  <div class="card facts" style="margin-bottom:14px" id="far-facts"></div>
  <div class="card" style="margin-bottom:14px"><div class="controls">
    <div class="ctl"><label for="fs">distance between the pieces S = <b id="fsv"></b>: they read near x = e<sup>S</sup> = <b id="fxv"></b>, and the pair is a window of level <b id="flv"></b></label><input id="fs" type="range" min="0" max="8" step="0.01" value="3"></div>
  </div></div>
  <div class="stats" id="far-stats"></div>
  <div class="chart"><h4>The pair on the w line</h4><div class="cap">the piece and its mirror image, centred at ±S/2; where they overlap they add</div><div id="c-pair"></div></div>
  <div class="chart" style="margin-top:14px"><h4>The pair's form against the distance, in units of the two pieces' energy</h4><div class="cap">1 + cross / energy: from the primes (line) and from the zeros found on the line (dots). The floor is 0, where the cross term has used up the energy. The ticks along the bottom are the prime powers, at S = log n, as tall as their weight Λ(n)/√n. Dashed red: the same with the zero placed in the map above.</div><div id="c-far"></div></div>
  <div class="chart" style="margin-top:14px"><h4>The sharp reading on the same axis</h4><div class="cap">(ψ(x) − ⌊x⌋)/√x (thin) and its first Riesz mean, errK 1 x / x<sup>3/2</sup> (bold), against S = log x, from the prime powers up to e<sup>8</sup>. Dashed red: the wave that the zero placed in the map above would add to the sharp reading, by the classical explicit formula for ψ.</div><div id="c-read"></div></div>
  <p class="note" id="far-note"></p>
</section>

<section id="cnt-s">
  <h2>Counting the zeros on the line</h2>
  <p class="lede">The zeros above were found as sign changes of Hardy's Z(t) = e<sup>iθ(t)</sup>ζ(½ + it), which is real on
  the line, so they are on the line by construction. RH says nothing else exists: the count on the line N₀(T) equals the count
  of all zeros N(T) at every height. N(T) = θ(T)/π + 1 + S(T) with S(T) small; a missed pair would show as a lasting drop of 2.</p>
  <div class="grid2">
    <div class="chart"><h4>N₀(T) against θ(T)/π + 1</h4><div class="cap">step: zeros found on the line; smooth: the Riemann–von Mangoldt term</div><div id="c-n"></div></div>
    <div class="chart"><h4>The difference N₀(T) − θ(T)/π − 1</h4><div class="cap">measured just before and after each zero</div><div id="c-s"></div></div>
  </div>
  <div class="chart" style="margin-top:14px"><h4>Hardy's Z(t)</h4><div class="cap">real on the line; every sign change is a zero</div>
    <div class="controls" style="margin:4px 0 6px"><div class="ctl"><label for="zt">from t = <b id="ztv"></b></label><input id="zt" type="range" min="0" max="460" step="1" value="0"></div></div>
    <div id="c-z"></div></div>
</section>

<footer>Generated by <span class="mono">scripts/zerosview.py</span>; statuses from <span class="mono">dag/routes.jsonl</span>. ζ(½ + it) by
Euler–Maclaurin, zeros by sign changes of Z(t) and bisection, the window's transform by quadrature, all float64 in this browser:
pictures of the definitions, not receipts and not statuses.</footer>
</main>
<div id="tip"></div>
<script>
const D = /*__DATA__*/;
const $ = id => document.getElementById(id);
const esc = s => String(s).replace(/[&<>"]/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c]));
const short = n => n.split('.').slice(-1)[0];
const NODE = n => D.nodes[n] || null;
const vlink = n => { const x = NODE(n); return 'index.html#/' + (x && (x.d || x.e) ? 'door' : 'node') + '/' + encodeURIComponent(n); };
function badges(n){ const x = NODE(n); if (!x) return '<span class="badge b-missing">not in Lean data</span>';
  let s = x.o ? '<span class="badge b-open">open</span>' : '<span class="badge b-sealed">sealed</span>';
  if (!x.o && x.ro.length) s += `<span class="badge b-rests">rests on ${x.ro.length} open</span>`;
  if (x.l) s += '<span class="badge b-live">live</span>';
  if (x.e) s += '<span class="badge b-equiv">⟺ RH</span>'; else if (x.d) s += '<span class="badge b-door">door</span>'; return s; }
const ref = n => `<a class="mono" style="font-size:11.5px" href="${vlink(n)}">${esc(short(n))}</a> ${badges(n)}`;
const iref = n => { const i = (D.intake || {})[n]; if (!i) return ref(n);
  return `<span class="mono" style="font-size:11.5px" title="${esc(i.f)}">${esc(short(n))}</span> <span class="badge b-intake">intake</span><span class="axm">${esc(i.ax)}</span>`; };
const tip = $('tip');
function showTip(html, ev){ tip.innerHTML = html; tip.style.display = 'block'; const pad = 14, r = tip.getBoundingClientRect();
  let L = ev.clientX + pad, T = ev.clientY + pad; if (L + r.width > innerWidth - 8) L = ev.clientX - r.width - pad; if (T + r.height > innerHeight - 8) T = ev.clientY - r.height - pad;
  tip.style.left = Math.max(8, L) + 'px'; tip.style.top = Math.max(8, T) + 'px'; }
function hideTip(){ tip.style.display = 'none'; }
document.addEventListener('pointermove', ev => { const el = ev.target.closest && ev.target.closest('[data-tip]'); if (el) showTip(el.getAttribute('data-tip'), ev); else hideTip(); });

// ---------- ζ on the line, Hardy's Z, the zeros ----------
const BERN = [1/6, -1/30, 1/42, -1/30, 5/66, -691/2730, 7/6, -3617/510, 43867/798, -174611/330, 854513/138, -236364091/2730];
const FACT = [1]; for (let i = 1; i <= 30; i++) FACT[i] = FACT[i - 1] * i;
const BF = BERN.map((b, k) => b / FACT[2 * k + 2]);
function zetaHalf(t){ // ζ(½ + it), Euler–Maclaurin with N ≈ t/π + 12 and twelve Bernoulli terms
  const sr = 0.5, si = t, N = Math.floor(t / Math.PI) + 12; let re = 0, im = 0;
  for (let n = 1; n < N; n++){ const l = Math.log(n), m = 1 / Math.sqrt(n); re += m * Math.cos(t * l); im -= m * Math.sin(t * l); }
  const lN = Math.log(N), mN = 1 / Math.sqrt(N), Nsr = mN * Math.cos(t * lN), Nsi = -mN * Math.sin(t * lN);
  const ar = N * Nsr, ai = N * Nsi, dr = -0.5, di = t, dd = dr * dr + di * di;
  re += (ar * dr + ai * di) / dd; im += (ai * dr - ar * di) / dd; re += Nsr / 2; im += Nsi / 2;
  let pr = sr, pi = si, Tr = Nsr / N, Ti = Nsi / N;
  for (let k = 0; k < 12; k++){ re += BF[k] * (pr * Tr - pi * Ti); im += BF[k] * (pr * Ti + pi * Tr);
    for (const j of [2 * k + 1, 2 * k + 2]){ const qr = sr + j, nr = pr * qr - pi * si, ni = pr * si + pi * qr; pr = nr; pi = ni; }
    Tr /= N * N; Ti /= N * N; }
  return [re, im];
}
const theta = t => t / 2 * Math.log(t / (2 * Math.PI)) - t / 2 - Math.PI / 8 + 1 / (48 * t) + 7 / (5760 * t ** 3) + 31 / (80640 * t ** 5);
const Zh = t => { const [r, i] = zetaHalf(t), th = theta(t); return Math.cos(th) * r - Math.sin(th) * i; };
const TMAX = 500, ZEROS = [];
(function findZeros(){ let t = 1, prev = Zh(t);
  while (t < TMAX){ const st = Math.min(0.05, 0.08 * 2 * Math.PI / Math.log(Math.max(t, 7) / (2 * Math.PI))), t2 = Math.min(TMAX, t + st), z2 = Zh(t2);
    if (prev * z2 < 0){ let a = t, b = t2, fa = prev; for (let i = 0; i < 48; i++){ const m = (a + b) / 2, fm = Zh(m); if (fa * fm <= 0) b = m; else { a = m; fa = fm; } } ZEROS.push((a + b) / 2); }
    t = t2; prev = z2; } })();

// ---------- the window ----------
const LNPI = Math.log(Math.PI);
function digammaRe(x, y){ let acc = 0; while (x < 12){ acc -= x / (x * x + y * y); x += 1; }
  const r2 = x * x + y * y, ix = x / r2, iy = -y / r2; let re = 0.5 * Math.log(r2) - 0.5 * ix;
  const w2r = ix * ix - iy * iy, w2i = 2 * ix * iy, C = [1/12, -1/120, 1/252, -1/240, 1/132, -691/32760, 1/12];
  let pr = w2r, pi = w2i; for (const c of C){ re -= c * pr; const nr = pr * w2r - pi * w2i; pi = pr * w2i + pi * w2r; pr = nr; } return re + acc; }
const kArch = t => digammaRe(0.25, t / 2) - LNPI;
function vonM(n){ for (let p = 2; p * p <= n; p++) if (n % p === 0){ let m = n; while (m % p === 0) m /= p; return m === 1 ? Math.log(p) : 0; } return n >= 2 ? Math.log(n) : 0; }
function makeWindow(x, om){
  const a = Math.log(x) / 2, M = 400, dw = a / M;
  const hf = w => { const u = w / a; if (Math.abs(u) >= 1) return 0; return Math.exp(-1 / (1 - u * u)) * Math.cos(om * w); };
  const gf = w => { const u = w / a; if (Math.abs(u) >= 1) return 0; const q = 1 - u * u, f = Math.exp(-1 / q), f1 = f * (-2 * u / (q * q)), f2 = f * (4 * u * u / q ** 4 - 2 / (q * q) - 8 * u * u / q ** 3);
    const c = Math.cos(om * w), s = Math.sin(om * w); return f * c / 4 - (f2 / (a * a) * c + 2 * f1 / a * (-om * s) - om * om * f * c); };
  const H = new Float64Array(M + 1), G = new Float64Array(M + 1); for (let j = 0; j <= M; j++){ H[j] = hf(j * dw); G[j] = gf(j * dw); }
  let g2 = 0; for (let j = 0; j <= M; j++) g2 += (j ? 2 : 1) * G[j] * G[j]; g2 *= dw; const sc = 1 / Math.sqrt(g2);
  // ĝ(z) = (z² + ¼) ĥ(z), ĥ(z) = 2∫₀^a h(w) cos(zw) dw, z = τ + iη
  const ghat = (tr, ti) => { ti = ti || 0; let r = 0.5 * H[0], i = 0;
    if (ti === 0){ const c1 = Math.cos(tr * dw); let cm = 1, cc = c1; for (let j = 1; j <= M; j++){ r += H[j] * cc; const cn = 2 * c1 * cc - cm; cm = cc; cc = cn; } }
    else for (let j = 1; j <= M; j++){ const w = j * dw; r += H[j] * Math.cos(tr * w) * Math.cosh(ti * w); i -= H[j] * Math.sin(tr * w) * Math.sinh(ti * w); }
    r *= 2 * dw * sc; i *= 2 * dw * sc; const qr = tr * tr - ti * ti + 0.25, qi = 2 * tr * ti; return [qr * r - qi * i, qr * i + qi * r]; };
  // the primes side: archimedean − primes (Simpson on a τ grid scaled to the window)
  const dt = Math.min(0.04 / a, 0.05), Tm = (320 + om * a) / a; let NT = Math.ceil(Tm / dt); if (NT % 2) NT++;
  const VK = new Float64Array(NT + 1); let arch = 0; for (let i = 0; i <= NT; i++){ const t = i * dt, v = ghat(t)[0] ** 2, wt = (i === 0 || i === NT) ? 1 : (i % 2 ? 4 : 2); VK[i] = wt * v * kArch(t); arch += VK[i]; }
  arch *= dt / 3 / Math.PI;
  const A = t => { if (t >= 2 * a) return 0; let s = 0; for (let j = -M; j <= M; j++){ const w = j * dw; s += gf(w) * gf(w + t); } return s * dw * sc * sc; };
  let comb = 0; for (let n = 2; n <= Math.floor(x + 1e-12); n++){ const L = vonM(n); if (L) comb += L / Math.sqrt(n) * A(Math.log(n)); }
  const gz = ZEROS.map(g => ghat(g)[0] ** 2);
  const zsum = gz.reduce((s, v) => s + 2 * v, 0);
  return {a, ghat, arch, prime: -2 * comb, W: arch - 2 * comb, gz, zsum, tail: 2 * gz[gz.length - 1], VK, dt, NT, g: w => gf(w) * sc};
}

// ---------- chart kit ----------
function niceTicks(lo, hi, n){ const span = hi - lo || 1, s0 = span / n, p = Math.pow(10, Math.floor(Math.log10(s0))), e = s0 / p;
  const st = (e >= 5 ? 10 : e >= 2 ? 5 : e >= 1 ? 2 : 1) * p, out = []; for (let v = Math.ceil(lo / st) * st; v <= hi + 1e-12; v += st) out.push(+v.toPrecision(12)); return out; }
const fmtT = v => Math.abs(v) >= 1e4 || (Math.abs(v) < 1e-2 && v !== 0) ? v.toExponential(0) : +v.toPrecision(3) + '';
function frame(W, H, m, x, y, opt){ opt = opt || {};
  const sx = v => m.l + (v - x[0]) / (x[1] - x[0]) * (W - m.l - m.r), sy = v => m.t + (1 - (v - y[0]) / (y[1] - y[0])) * (H - m.t - m.b);
  let s = '<g class="ax">';
  for (const v of niceTicks(y[0], y[1], opt.ny || 4)){ const Y = sy(v); s += `<line x1="${m.l}" x2="${W - m.r}" y1="${Y}" y2="${Y}"/><text x="${m.l - 6}" y="${Y + 3.5}" text-anchor="end">${fmtT(v)}</text>`; }
  for (const v of (opt.xt || niceTicks(x[0], x[1], Math.max(3, Math.floor(W / 80))))){ const X = sx(v); s += `<text x="${X}" y="${H - m.b + 16}" text-anchor="middle">${opt.xfmt ? opt.xfmt(v) : fmtT(v)}</text>`; }
  s += '</g>'; if (y[0] < 0 && y[1] > 0) s += `<line class="zero" x1="${m.l}" x2="${W - m.r}" y1="${sy(0)}" y2="${sy(0)}"/>`;
  if (opt.xlab) s += `<text x="${W - m.r}" y="${H - 2}" text-anchor="end" class="lbl muted" style="font-size:10.5px">${opt.xlab}</text>`;
  return {sx, sy, s}; }
const path = (pts, sx, sy) => pts.map((p, i) => (i ? 'L' : 'M') + sx(p[0]).toFixed(1) + ',' + sy(p[1]).toFixed(1)).join('');
function crosshair(box, W, m, x, read){ const svg = box.querySelector('svg'); const xh = document.createElementNS('http://www.w3.org/2000/svg', 'line');
  xh.setAttribute('y1', m.t); xh.setAttribute('y2', svg.viewBox.baseVal.height - m.b); xh.setAttribute('style', 'stroke:var(--muted);display:none'); svg.appendChild(xh);
  svg.addEventListener('pointermove', ev => { if (ev.target.closest('[data-tip]')) return; const r = svg.getBoundingClientRect(), px = (ev.clientX - r.left) * W / r.width;
    if (px < m.l || px > W - m.r){ xh.style.display = 'none'; return; } const xv = x[0] + (px - m.l) / (W - m.l - m.r) * (x[1] - x[0]);
    xh.setAttribute('x1', px); xh.setAttribute('x2', px); xh.style.display = ''; showTip(read(xv), ev); ev.stopPropagation(); });
  svg.addEventListener('pointerleave', () => { xh.style.display = 'none'; hideTip(); }); }

// ---------- section 1: two ways ----------
let X = 5, OM = 0, WIN = null;
function renderBalance(){
  WIN = makeWindow(X, OM);
  $('xv').textContent = X.toFixed(2); $('av').textContent = WIN.a.toFixed(3); $('wv').textContent = OM.toFixed(1);
  const diff = WIN.zsum - WIN.W;
  $('stats').innerHTML = [[WIN.W.toFixed(6), 'W from the primes: archimedean − primes'], [WIN.zsum.toFixed(6), `W from the ${ZEROS.length} zeros up to height ${TMAX}`],
    [diff.toExponential(1), 'difference (zeros − primes)'], [WIN.tail.toExponential(1), `size of one term at height ${TMAX}`]]
    .map(([v, l]) => `<div class="stat"><b>${v}</b><span>${l}</span></div>`).join('');
  // where does ĝ² live? show τ up to 99.5% of the zero sum, at least 60
  let acc = 0, Tv = 60; for (let k = 0; k < ZEROS.length; k++){ acc += 2 * WIN.gz[k]; if (acc >= 0.995 * WIN.zsum){ Tv = Math.max(60, Math.min(TMAX, ZEROS[k] * 1.15)); break; } }
  const b1 = $('c-samp'), W1 = Math.max(280, b1.clientWidth), H1 = 230, m = {l: 46, r: 12, t: 10, b: 30};
  const curve = []; let ymax = 0; for (let i = 0; i <= 500; i++){ const t = Tv * i / 500, v = WIN.ghat(t)[0] ** 2; curve.push([t, v]); ymax = Math.max(ymax, v); }
  const f = frame(W1, H1, m, [0, Tv], [0, ymax * 1.12], {xlab: 'τ (height of a zero)'});
  let s = `<svg viewBox="0 0 ${W1} ${H1}">` + f.s + `<path d="${path(curve, f.sx, f.sy)}" style="fill:none;stroke:var(--ink);stroke-width:1.6"/>`;
  ZEROS.forEach((g, k) => { if (g > Tv) return; const X0 = f.sx(g), Y = f.sy(WIN.gz[k]);
    s += `<g data-tip="${esc(`zero ${k + 1}: ρ = ½ + ${g.toFixed(6)}i<br>ĝ(γ)² = ${WIN.gz[k].toExponential(3)}<br>the pair ½ ± iγ adds ${(2 * WIN.gz[k]).toExponential(3)}`)}">
      <rect x="${X0 - 4}" y="${m.t}" width="8" height="${H1 - m.t - m.b}" fill="transparent"/>
      <line x1="${X0}" x2="${X0}" y1="${f.sy(0)}" y2="${Y}" style="stroke:var(--zero);stroke-width:1.4"/><circle cx="${X0}" cy="${Y}" r="3.2" style="fill:var(--zero);stroke:var(--panel);stroke-width:1.2"/></g>`; });
  b1.innerHTML = s + '</svg>';
  crosshair(b1, W1, m, [0, Tv], t => `τ = ${t.toFixed(2)}<br>ĝ(τ)² = ${(WIN.ghat(t)[0] ** 2).toExponential(3)}`);
  // partial sums
  const b2 = $('c-part'), pts = [[0, 0]]; let run = 0; ZEROS.forEach((g, k) => { if (g > Tv) return; pts.push([g, run]); run += 2 * WIN.gz[k]; pts.push([g, run]); }); pts.push([Tv, run]);
  const hi = Math.max(WIN.W, run) * 1.15;
  const g2 = frame(W1, H1, m, [0, Tv], [0, hi], {xlab: 'height T'});
  let t2 = `<svg viewBox="0 0 ${W1} ${H1}">` + g2.s;
  t2 += `<line x1="${m.l}" x2="${W1 - m.r}" y1="${g2.sy(WIN.W)}" y2="${g2.sy(WIN.W)}" style="stroke:var(--arch);stroke-dasharray:5 4;stroke-width:1.5"/>`;
  t2 += `<text x="${m.l + 6}" y="${g2.sy(WIN.W) - 6}" class="lbl" style="fill:var(--arch)">W from the primes = ${WIN.W.toFixed(4)}</text>`;
  t2 += `<path d="${path(pts, g2.sx, g2.sy)}" style="fill:none;stroke:var(--zero);stroke-width:2"/>`;
  t2 += `<text x="${W1 - m.r - 4}" y="${g2.sy(run) + 16}" text-anchor="end" class="lbl" style="fill:var(--zero-ink)">zeros up to ${Tv.toFixed(0)}: ${run.toFixed(4)}</text>`;
  b2.innerHTML = t2 + '</svg>';
  crosshair(b2, W1, m, [0, Tv], T => { let s0 = 0, n = 0; ZEROS.forEach((g, k) => { if (g <= T){ s0 += 2 * WIN.gz[k]; n++; } }); return `T = ${T.toFixed(1)}: ${n} zeros, sum ${s0.toFixed(6)}<br>primes side ${WIN.W.toFixed(6)}`; });
  $('bal-note').innerHTML = `Every term on the zeros side is a square, because every zero found is on the line. For this window those zeros alone
    account for W to ${Math.abs(diff).toExponential(0)}. ${ref('RH.Wire.riemannHypothesis_of_weil_eq_onLine')} says: if W equals the sum over the on-line
    zeros for every photon-free window, RH follows. The balance itself is the explicit formula, ${ref('RH.P2M.ConnesRZ.explicit_formula')}.`;
  renderMap(); buildFar(); renderFar();
}

// ---------- section 2b: at a distance ----------
// the pair G_S(w) = g(w − S/2) + g(w + S/2).  Its form is 2F(0) + 2F(S) with F(S) = (1/π)∫ĝ² cos(τS)·archKernel − Σ_n Λ(n)/√n [A(log n − S) + A(log n + S)],
// A the overlap of g with itself; from the zeros F(S) = Σ_γ 2ĝ(γ)² cos(γS).
const SMAX = 8, PP = (() => { const N = Math.ceil(13 * Math.exp(SMAX)) + 2, sv = new Uint8Array(N + 1), out = [];   // prime powers: [log n, Λ(n)/√n, n]
  for (let p = 2; p <= N; p++){ if (sv[p]) continue; for (let q = p * p; q <= N; q += p) sv[q] = 1; const lp = Math.log(p); for (let q = p; q <= N; q *= p) out.push([Math.log(q), lp / Math.sqrt(q), q]); }
  return out.sort((u, v) => u[0] - v[0]); })();
const NR = Math.floor(Math.exp(SMAX)), READ = (() => { const lam = new Float64Array(NR + 1); for (const [, w, n] of PP) if (n <= NR) lam[n] = w * Math.sqrt(n);
  const r0 = [], r1 = []; let e0 = 0, k1 = 0, rm = 0;                                                                // e0 = ψ(n) − n, k1 = ∫₁ⁿ (ψ − ⌊·⌋) = errK 1 n
  for (let n = 1; n <= NR; n++){ const kn = k1; e0 += lam[n] - 1; k1 += e0; const v = e0 / Math.sqrt(n); rm = Math.max(rm, Math.abs(v)); r0.push([Math.log(n), v], [Math.log(n + 1), e0 / Math.sqrt(n + 1)]); r1.push([Math.log(n), kn / n ** 1.5]); }
  return {r0, r1, rm}; })();
let FS = 3, FAR = null;
function buildFar(){
  const a = WIN.a, Mg = 800, h = 2 * a / Mg, Gt = new Float64Array(Mg + 1), At = new Float64Array(Mg + 1);
  for (let i = 0; i <= Mg; i++) Gt[i] = WIN.g(-a + i * h);
  for (let j = 0; j <= Mg; j++){ let s = 0; for (let i = 0; i + j <= Mg; i++) s += Gt[i] * Gt[i + j]; At[j] = s * h; }                       // A(jh) = ∫ g(w) g(w + jh) dw
  const at = j => j < 0 ? At[-j] : j > Mg ? 0 : At[j];
  const A = t => { t = Math.abs(t); if (t >= 2 * a) return 0; const u = t / h, j = Math.floor(u), f = u - j, p0 = at(j - 1), p1 = at(j), p2 = at(j + 1), p3 = at(j + 2);
    return 0.5 * (2 * p1 + (p2 - p0) * f + (2 * p0 - 5 * p1 + 4 * p2 - p3) * f * f + (3 * p1 - p0 - 3 * p2 + p3) * f * f * f); };
  const cosT = S => { const c1 = Math.cos(WIN.dt * S); let s = WIN.VK[0], cm = 1, cc = c1; for (let i = 1; i <= WIN.NT; i++){ s += WIN.VK[i] * cc; const cn = 2 * c1 * cc - cm; cm = cc; cc = cn; } return s * WIN.dt / 3 / Math.PI; };
  const lo = t => { let i0 = 0, i1 = PP.length; while (i0 < i1){ const m = (i0 + i1) >> 1; if (PP[m][0] < t) i0 = m + 1; else i1 = m; } return i0; };
  const F = S => { let s = 0; for (let i = lo(S - 2 * a), e = lo(S + 2 * a); i < e; i++) s += PP[i][1] * A(PP[i][0] - S);
    if (S < 2 * a) for (let i = 0, e = lo(2 * a - S); i < e; i++) s += PP[i][1] * A(PP[i][0] + S); return cosT(S) - s; };
  const NS = 320, Ss = [], Fp = [], Fz = []; let dmax = 0;
  for (let i = 0; i <= NS; i++){ const S = SMAX * i / NS; let z = 0; for (let k = 0; k < ZEROS.length; k++) z += 2 * WIN.gz[k] * Math.cos(ZEROS[k] * S); Ss.push(S); Fp.push(F(S)); Fz.push(z); dmax = Math.max(dmax, Math.abs(Fp[i] - z)); }
  FAR = {a, Ss, Fp, Fz, F0: Fp[0], dmax, F};
}
function renderFar(){ if (!FAR) return;
  const a = FAR.a, F0 = FAR.F0, big = v => v < 100 ? v.toFixed(2) : Math.round(v).toLocaleString('en');
  $('fsv').textContent = FS.toFixed(2); $('fxv').textContent = big(Math.exp(FS)); $('flv').textContent = big(Math.exp(FS + 2 * a));
  let pw = null, wave = null;
  if (PLACED){ const d = PLACED.sig - 0.5, t = PLACED.t, [r, im] = WIN.ghat(t, -d), re2 = r * r - im * im, im2 = 2 * r * im, sp = 0.5 + d, sm = 0.5 - d;
    pw = S => 4 * (re2 * (1 + Math.cos(t * S) * Math.cosh(d * S)) - im2 * Math.sin(t * S) * Math.sinh(d * S));                     // 4 Re ĝ(z)²(1 + cos zS), z = t − iδ
    wave = S => -2 * Math.exp(d * S) * (sp * Math.cos(t * S) + t * Math.sin(t * S)) / (sp * sp + t * t) - 2 * Math.exp(-d * S) * (sm * Math.cos(t * S) + t * Math.sin(t * S)) / (sm * sm + t * t); }
  const yp = FAR.Ss.map((S, i) => [S, 1 + FAR.Fp[i] / F0]), yz = FAR.Ss.map((S, i) => [S, 1 + FAR.Fz[i] / F0]).filter((_, i) => i % 4 === 0), yh = pw ? FAR.Ss.map((S, i) => [S, 1 + (FAR.Fp[i] + pw(S)) / F0]) : null;
  let zh = 0; for (let k = 0; k < ZEROS.length; k++) zh += 2 * WIN.gz[k] * Math.cos(ZEROS[k] * FS);
  const here = 1 + FAR.F(FS) / F0, hz = 1 + zh / F0, low = yp.reduce((m, p) => p[1] < m[1] ? p : m, yp[0]), cross = yh ? yh.find(p => p[1] < 0) : null;
  $('far-stats').innerHTML = [[here.toFixed(4), 'the pair’s form at this distance, in units of the two pieces’ energy, from the primes'], [hz.toFixed(4), 'the same from the zeros'],
    [low[1].toFixed(4), `the lowest it gets for 0 ≤ S ≤ ${SMAX}, at S = ${low[0].toFixed(2)}; the floor is 0`], [FAR.dmax.toExponential(1), 'largest difference between the two computations along the curve'],
    [cross ? 'S = ' + cross[0].toFixed(2) : PLACED ? 'not by S = ' + SMAX : '—', PLACED ? `where the zero placed at ${PLACED.sig.toFixed(3)} ± ${PLACED.t.toFixed(2)}i takes the pair below the floor` : 'no zero placed: click the map above']]
    .map(([v, l]) => `<div class="stat"><b>${v}</b><span>${l}</span></div>`).join('');
  // the pair on the w line
  const bp = $('c-pair'), W = Math.max(280, bp.clientWidth), Hp = 120, m = {l: 46, r: 12, t: 8, b: 28}, wm = SMAX / 2 + a, pp = []; let pm = 0;
  for (let i = 0; i <= 2400; i++){ const w = -wm + 2 * wm * i / 2400, v = WIN.g(w - FS / 2) + WIN.g(w + FS / 2); pp.push([w, v]); pm = Math.max(pm, Math.abs(v)); }
  const fp = frame(W, Hp, m, [-wm, wm], [-1.1 * pm, 1.1 * pm], {xlab: 'w', ny: 2});
  bp.innerHTML = `<svg viewBox="0 0 ${W} ${Hp}">` + fp.s + `<path d="${path(pp, fp.sx, fp.sy)}" style="fill:none;stroke:var(--ink);stroke-width:1.5"/>`
    + `<line x1="${fp.sx(-FS / 2)}" x2="${fp.sx(FS / 2)}" y1="${Hp - m.b - 3}" y2="${Hp - m.b - 3}" style="stroke:var(--arch);stroke-width:2"/><text x="${fp.sx(0)}" y="${Hp - m.b - 7}" text-anchor="middle" class="lbl" style="fill:var(--arch);font-size:11px">S = ${FS.toFixed(2)}</text></svg>`;
  // the form against the distance
  const b = $('c-far'), H = 280, m2 = {l: 46, r: 12, t: 10, b: 30}, yr = [-0.5, 2.3], f = frame(W, H, m2, [0, SMAX], yr, {xlab: 'S: the distance between the pieces; they read near x = e^S'});
  let s = `<svg viewBox="0 0 ${W} ${H}"><defs><clipPath id="farclip"><rect x="${m2.l}" y="${m2.t}" width="${W - m2.l - m2.r}" height="${H - m2.t - m2.b}"/></clipPath></defs>` + f.s;
  s += `<rect x="${m2.l}" y="${f.sy(0)}" width="${W - m2.l - m2.r}" height="${f.sy(yr[0]) - f.sy(0)}" style="fill:var(--div-neg);fill-opacity:.10"/>`;
  s += `<line x1="${m2.l}" x2="${W - m2.r}" y1="${f.sy(1)}" y2="${f.sy(1)}" style="stroke:var(--muted);stroke-dasharray:3 4"/><text x="${W - m2.r - 4}" y="${f.sy(1) - 5}" text-anchor="end" class="lbl muted" style="font-size:10.5px">the two pieces’ energy alone</text>`;
  s += `<text x="${W - m2.r - 4}" y="${f.sy(0) + 14}" text-anchor="end" class="lbl" style="font-size:10.5px;fill:var(--div-neg)">below the floor: the pair’s form would be negative</text>`;
  for (const [l, w] of PP){ if (l > SMAX) break; const X0 = f.sx(l).toFixed(1); s += `<line x1="${X0}" x2="${X0}" y1="${H - m2.b}" y2="${(H - m2.b - 3 - 16 * w).toFixed(1)}" style="stroke:var(--muted);opacity:.6"/>`; }
  if (yh) s += `<path clip-path="url(#farclip)" d="${path(yh, f.sx, f.sy)}" style="fill:none;stroke:var(--div-neg);stroke-width:1.6;stroke-dasharray:5 4"/>`;
  s += `<path d="${path(yp, f.sx, f.sy)}" style="fill:none;stroke:var(--arch);stroke-width:1.8"/>`;
  for (const p of yz) s += `<circle cx="${f.sx(p[0]).toFixed(1)}" cy="${f.sy(p[1]).toFixed(1)}" r="2.3" style="fill:var(--zero)"/>`;
  s += `<line x1="${f.sx(FS)}" x2="${f.sx(FS)}" y1="${m2.t}" y2="${H - m2.b}" style="stroke:var(--ink);opacity:.6"/><circle cx="${f.sx(FS)}" cy="${f.sy(here)}" r="4.5" style="fill:var(--arch);stroke:var(--panel);stroke-width:1.5"/>`;
  b.innerHTML = s + '</svg>';
  crosshair(b, W, m2, [0, SMAX], S => `S = ${S.toFixed(2)}, x = e^S = ${big(Math.exp(S))}<br>from the primes: ${(1 + FAR.F(S) / F0).toFixed(4)}`);
  // the sharp reading
  const b3 = $('c-read'), H3 = 230, ym = 1.15 * READ.rm, f3 = frame(W, H3, m2, [0, SMAX], [-ym, ym], {xlab: 'S = log x'});
  let s3 = `<svg viewBox="0 0 ${W} ${H3}"><defs><clipPath id="readclip"><rect x="${m2.l}" y="${m2.t}" width="${W - m2.l - m2.r}" height="${H3 - m2.t - m2.b}"/></clipPath></defs>` + f3.s;
  s3 += `<path d="${path(READ.r0, f3.sx, f3.sy)}" style="fill:none;stroke:var(--muted);stroke-width:.9"/><path d="${path(READ.r1, f3.sx, f3.sy)}" style="fill:none;stroke:var(--arch);stroke-width:2"/>`;
  if (wave){ const wp = []; for (let i = 0; i <= 2400; i++){ const S = SMAX * i / 2400; wp.push([S, wave(S)]); } s3 += `<path clip-path="url(#readclip)" d="${path(wp, f3.sx, f3.sy)}" style="fill:none;stroke:var(--div-neg);stroke-width:1.4;stroke-dasharray:5 4"/>`; }
  s3 += `<line x1="${f3.sx(FS)}" x2="${f3.sx(FS)}" y1="${m2.t}" y2="${H3 - m2.b}" style="stroke:var(--ink);opacity:.6"/>`;
  b3.innerHTML = s3 + '</svg>';
  $('far-note').innerHTML = `Computed here in float64. The primes side is the definition: the archimedean integral as a cosine transform at lag S, minus each prime power's weight times the overlap of the
    two pieces at its lag. The zeros side is the sum over the ${ZEROS.length} zeros found on the line up to height ${TMAX}. Every wave on the zeros side has a non-negative amplitude 2ĝ(γ)², so the curve cannot
    reach below the floor: at worst every wave is in its trough at once. The dashed curves put one more zero in by hand through the classical explicit formula; they say nothing about ζ.`;
}
function renderFarFacts(){ $('far-facts').innerHTML = [
    ['One sign is enough for the sharp count: σ·(ψ(x) − ⌊x⌋) ≤ C·x<sup>½+ε</sup> for one sign σ and every ε gives RH; the same for the Riesz mean of any order, the first being Σ (x − n)(Λ(n) − 1); the same for Mertens’ function', ['RH.OneSided.riemannHypothesis_of_oneSided_sharp', 'RH.OneSided.riemannHypothesis_of_oneSided_riesz', 'RH.OneSided.errK_one_eq', 'RH.OneSided.riemannHypothesis_of_oneSided_mertens']],
    ['A piece and its mirror image a distance S apart are an even window, and a photon-free one when the piece is φ″ − φ/4', ['RH.OneSided.isWindow_mirrorWin', 'RH.OneSided.poleMoment_mirrorWin']],
    ['The cross term of two short pieces far apart is x<sup>−½</sup> times a dilation average of ψ(x) − x, less a bounded trivial-zero term', ['RH.OneSided.weilSB_far_eq']],
    ['Photon-free positivity bounds that cross term from one side by half the two energies, and that gives RH with no explicit formula; so a zero off the line gives a photon-free window with W &lt; 0', ['RH.OneSided.neg_weilSB_le_of_photonFree', 'RH.OneSided.riemannHypothesis_of_photonFreePos', 'RH.OneSided.exists_photonFree_window_neg_of_offLine']],
  ].map(([t, r]) => `<div>${t}<br>${r.map(iref).join(' · ')}</div>`).join(''); }
$('fs').addEventListener('input', e => { FS = +e.target.value; renderFar(); });

// ---------- section 2: the strip ----------
let PLACED = null;
function divRGB(t){ const cs = getComputedStyle(document.documentElement), hex = v => { v = cs.getPropertyValue(v).trim(); return [1, 3, 5].map(i => parseInt(v.slice(i, i + 2), 16)); };
  const a = hex('--div-neg'), mid = hex('--div-mid'), b = hex('--div-pos'), u = Math.min(1, Math.abs(t)), e = t < 0 ? a : b; return mid.map((c, i) => Math.round(c + (e[i] - c) * u)); }
let MAP = null;
function renderMap(){
  const wrap = $('mapwrap'), W = Math.max(300, wrap.clientWidth), H = Math.round(Math.max(200, Math.min(330, W * 0.34)));
  let acc = 0, Tm = 50; for (let k = 0; k < ZEROS.length; k++){ acc += 2 * WIN.gz[k]; if (acc >= 0.9 * WIN.zsum){ Tm = Math.max(40, Math.min(160, ZEROS[k] * 1.3)); break; } }
  const m = {l: 40, r: 10, t: 8, b: 28}, cw = W - m.l - m.r, ch = H - m.t - m.b;
  const nx = Math.min(260, Math.round(cw / 3)), ny = 41;
  let lineMax = 0; for (let i = 0; i <= 400; i++) lineMax = Math.max(lineMax, WIN.ghat(Tm * i / 400)[0] ** 2);
  const vals = new Float64Array(nx * ny), sgn = new Float64Array(nx * ny);
  for (let j = 0; j < ny; j++){ const sig = 1 - j / (ny - 1), eta = -(sig - 0.5); // s = σ + it  ->  z = t − i(σ − ½)
    for (let i = 0; i < nx; i++){ const t = Tm * (i + 0.5) / nx, [r, im] = WIN.ghat(t, eta), q = r * r + im * im;
      vals[j * nx + i] = r * r - im * im; sgn[j * nx + i] = q > 0 ? (r * r - im * im) / q : 0; } }
  const bySign = $('mode').value === 'sign';
  $('mode-note').innerHTML = bySign ? '(cos 2·arg ĝ(z): the sign of a zero\'s contribution there, whatever its size)' : '(sign · |value|<sup>1/3</sup>, scaled to the largest value on the line)';
  const cvs = $('map'), dpr = window.devicePixelRatio || 1; cvs.width = Math.round(W * dpr); cvs.height = Math.round(H * dpr); cvs.style.height = H + 'px';
  const ctx = cvs.getContext('2d'); ctx.setTransform(dpr, 0, 0, dpr, 0, 0); ctx.clearRect(0, 0, W, H);
  const cellW = cw / nx, cellH = ch / ny;
  for (let j = 0; j < ny; j++) for (let i = 0; i < nx; i++){ const v = vals[j * nx + i], u = bySign ? sgn[j * nx + i] : Math.sign(v) * Math.min(1, Math.cbrt(Math.abs(v) / (lineMax || 1)));
    const [r, g, b] = divRGB(u); ctx.fillStyle = `rgb(${r},${g},${b})`; ctx.fillRect(m.l + i * cellW, m.t + j * cellH, cellW + 0.6, cellH + 0.6); }
  const sx = t => m.l + t / Tm * cw, sy = sig => m.t + (1 - sig) * ch;
  let s = `<svg viewBox="0 0 ${W} ${H}"><g class="ax">`;
  for (const v of niceTicks(0, Tm, Math.max(3, Math.floor(W / 90)))) s += `<text x="${sx(v)}" y="${H - m.b + 16}" text-anchor="middle">${v}</text>`;
  for (const [v, l] of [[0, '0'], [0.5, '½'], [1, '1']]) s += `<text x="${m.l - 6}" y="${sy(v) + 3.5}" text-anchor="end">${l}</text>`;
  s += `</g><text x="${W - m.r}" y="${H - 2}" text-anchor="end" class="lbl muted" style="font-size:10.5px">t = Im s</text><text x="4" y="${m.t + 10}" class="lbl muted" style="font-size:10.5px">Re s</text>`;
  s += `<line x1="${m.l}" x2="${W - m.r}" y1="${sy(0.5)}" y2="${sy(0.5)}" style="stroke:var(--ink);stroke-width:1;opacity:.5"/>`;
  for (const g of ZEROS){ if (g > Tm) break; s += `<circle cx="${sx(g)}" cy="${sy(0.5)}" r="3" style="fill:var(--ink);stroke:var(--panel);stroke-width:1"/>`; }
  for (const sg of [0, 1]) s += `<rect x="${sx(0) - 5}" y="${sy(sg) - 5}" width="10" height="10" transform="rotate(45 ${sx(0)} ${sy(sg)})" style="fill:var(--ink)"/>`;
  if (PLACED && PLACED.t <= Tm){ for (const sg of [PLACED.sig, 1 - PLACED.sig]) s += `<circle cx="${sx(PLACED.t)}" cy="${sy(sg)}" r="6" style="fill:none;stroke:var(--ink);stroke-width:2"/><circle cx="${sx(PLACED.t)}" cy="${sy(sg)}" r="2" style="fill:var(--ink)"/>`; }
  $('mapsvg').innerHTML = s + '</svg>'; $('mapsvg').setAttribute('viewBox', `0 0 ${W} ${H}`);
  $('map-cap').textContent = `0 ≤ Re s ≤ 1 (vertical) by 0 ≤ t ≤ ${Tm.toFixed(0)} (horizontal), for the window x = ${X.toFixed(2)}, ω = ${OM.toFixed(1)}`;
  MAP = {W, H, m, Tm, cw, ch};
  renderReadout();
}
function renderReadout(){
  if (!PLACED){ $('readout').innerHTML = 'Click the map to place a hypothetical zero.'; return; }
  const {sig, t} = PLACED, d = sig - 0.5, [r, i] = WIN.ghat(t, -d);
  if (Math.abs(d) < 1e-9){ $('readout').innerHTML = `On the line at t = ${t.toFixed(3)}: a pair there would add 2ĝ(t)² = <span class="v">${(2 * r * r).toExponential(3)}</span>, a square.`; return; }
  const c = 4 * (r * r - i * i);
  $('readout').innerHTML = `Hypothetical zeros at <span class="v">${sig.toFixed(3)} ± ${t.toFixed(3)}i</span> and <span class="v">${(1 - sig).toFixed(3)} ± ${t.toFixed(3)}i</span>:
    they would add 4 Re ĝ(${t.toFixed(2)} ${d > 0 ? '−' : '+'} ${Math.abs(d).toFixed(3)}i)² = <span class="v" style="color:${c < 0 ? 'var(--div-neg)' : 'var(--div-pos)'}">${c >= 0 ? '+' : '−'}${Math.abs(c).toExponential(3)}</span>
    to this window's ${WIN.zsum.toFixed(4)}${c < 0 ? (Math.abs(c) > WIN.zsum ? ' — enough to make W negative.' : ': a subtraction, but not enough on its own for this window.') : '.'}`;
}
$('mapwrap').addEventListener('click', ev => { if (!MAP) return; const r = $('mapwrap').getBoundingClientRect(), px = (ev.clientX - r.left) * MAP.W / r.width, py = (ev.clientY - r.top) * MAP.H / r.height;
  const t = (px - MAP.m.l) / MAP.cw * MAP.Tm, sig = 1 - (py - MAP.m.t) / MAP.ch; if (t < 0 || t > MAP.Tm || sig < 0 || sig > 1) return;
  PLACED = {t, sig: Math.abs(sig - 0.5) < 0.02 ? 0.5 : sig}; renderMap(); renderFar(); });
function renderFacts(){
  $('facts').innerHTML = `<div><b>What the Lean says about an off-line zero.</b></div>
    <div>${ref('RH.Thesis.PhotonFree.exists_photonFree_window_neg')}: if ξ(ρ₀) = 0 with Re ρ₀ ≠ ½ and Im ρ₀ ≠ 0, there is a level x and a
      photon-free window G of level x with W<sub>x</sub>(G) &lt; 0. One window shape rarely does it (the map above usually shows a subtraction too small
      to win); the proof builds G with the annihilator, which multiplies ĝ by (τ² + r)(τ² + r̄) and so kills ĝ wherever τ² = −r.</div>
    <div>${ref('RH.Thesis.PhotonFree.poleMoment_annihilatorOp_eq_zero')}: with r = ¼ in the list the annihilator kills τ = ±i/2, i.e. s = 0, 1,
      so the result is photon-free (M₀ = 0).</div>
    <div>${ref('RH.Thesis.PhotonFree.photonFree_iff_rh')}: so W ≥ 0 on every photon-free window at every level is exactly RH, and the open step
      ${ref('RH.Stitch.TransferStep.widen_core')} asks for that one rung at a time.</div>`;
}

// ---------- section 3: counting ----------
function renderCount(){
  const b = $('c-n'), W = Math.max(280, b.clientWidth), H = 220, m = {l: 40, r: 12, t: 10, b: 30};
  const f = frame(W, H, m, [0, TMAX], [0, ZEROS.length * 1.08], {xlab: 'T'});
  const st = [[0, 0]]; ZEROS.forEach((g, k) => { st.push([g, k]); st.push([g, k + 1]); }); st.push([TMAX, ZEROS.length]);
  const sm = []; for (let i = 0; i <= 400; i++){ const T = 8 + (TMAX - 8) * i / 400; sm.push([T, Math.max(0, theta(T) / Math.PI + 1)]); }
  let s = `<svg viewBox="0 0 ${W} ${H}">` + f.s + `<path d="${path(sm, f.sx, f.sy)}" style="fill:none;stroke:var(--arch);stroke-width:2;stroke-dasharray:5 4"/>` + `<path d="${path(st, f.sx, f.sy)}" style="fill:none;stroke:var(--zero);stroke-width:1.6"/>`;
  s += `<text x="${f.sx(60)}" y="${f.sy(ZEROS.length * 0.9)}" class="lbl" style="fill:var(--zero-ink)">N₀(${TMAX}) = ${ZEROS.length}</text><text x="${f.sx(60)}" y="${f.sy(ZEROS.length * 0.9) + 16}" class="lbl" style="fill:var(--arch)">θ(${TMAX})/π + 1 = ${(theta(TMAX) / Math.PI + 1).toFixed(2)}</text>`;
  b.innerHTML = s + '</svg>';
  crosshair(b, W, m, [0, TMAX], T => `T = ${T.toFixed(1)}<br>N₀(T) = ${ZEROS.filter(g => g < T).length}<br>θ(T)/π + 1 = ${T > 8 ? (theta(T) / Math.PI + 1).toFixed(3) : '—'}`);
  const b2 = $('c-s'), dp = []; let lo = 0, hi = 0;
  ZEROS.forEach((g, k) => { for (const [T, n] of [[g - 1e-7, k], [g + 1e-7, k + 1]]){ const v = n - theta(T) / Math.PI - 1; dp.push([T, v]); lo = Math.min(lo, v); hi = Math.max(hi, v); } });
  const g2 = frame(W, H, m, [0, TMAX], [Math.min(-1.5, lo * 1.2), Math.max(1.5, hi * 1.2)], {xlab: 'T'});
  let t2 = `<svg viewBox="0 0 ${W} ${H}">` + g2.s + `<path d="${path(dp, g2.sx, g2.sy)}" style="fill:none;stroke:var(--ink);stroke-width:1"/>`;
  t2 += `<text x="${W - m.r - 4}" y="${g2.sy(hi) - 6}" text-anchor="end" class="lbl muted" style="font-size:10.5px">range ${lo.toFixed(2)} … ${hi.toFixed(2)}</text>`;
  b2.innerHTML = t2 + '</svg>';
}
let ZT = 0;
function renderZ(){
  $('ztv').textContent = ZT; const b = $('c-z'), W = Math.max(280, b.clientWidth), H = 200, m = {l: 40, r: 12, t: 10, b: 30}, t0 = Math.max(1, ZT), t1 = ZT + 40;
  const pts = []; let mx = 0; for (let i = 0; i <= 800; i++){ const t = t0 + (t1 - t0) * i / 800, z = Zh(t); pts.push([t, z]); mx = Math.max(mx, Math.abs(z)); }
  const f = frame(W, H, m, [t0, t1], [-mx * 1.1, mx * 1.1], {xlab: 't'});
  let s = `<svg viewBox="0 0 ${W} ${H}">` + f.s + `<path d="${path(pts, f.sx, f.sy)}" style="fill:none;stroke:var(--ink);stroke-width:1.6"/>`;
  ZEROS.forEach((g, k) => { if (g < t0 || g > t1) return; s += `<circle data-tip="${esc(`zero ${k + 1}: t = ${g.toFixed(6)}`)}" cx="${f.sx(g)}" cy="${f.sy(0)}" r="4" style="fill:var(--zero);stroke:var(--panel);stroke-width:1.5"/>`; });
  b.innerHTML = s + '</svg>';
}
$('zt').addEventListener('input', e => { ZT = +e.target.value; renderZ(); });

// ---------- wiring ----------
let raf = 0;
$('xs').addEventListener('input', e => { X = +e.target.value; cancelAnimationFrame(raf); raf = requestAnimationFrame(renderBalance); });
$('ws').addEventListener('input', e => { OM = +e.target.value; cancelAnimationFrame(raf); raf = requestAnimationFrame(renderBalance); });
$('mode').addEventListener('change', renderMap);
renderFacts(); renderFarFacts(); renderBalance(); renderCount(); renderZ();
let rz = 0; const onRZ = () => { clearTimeout(rz); rz = setTimeout(() => { renderBalance(); renderCount(); renderZ(); }, 120); }; addEventListener('resize', onRZ); if (window.ResizeObserver) new ResizeObserver(onRZ).observe(document.querySelector('main'));

// the header: its height for anchors and sticky parts (--hdr); the Pages menu closes on a click elsewhere or on a link
{ const hd = document.querySelector('header'), setHdr = () => document.documentElement.style.setProperty('--hdr', hd.offsetHeight + 'px'); setHdr(); addEventListener('resize', setHdr);
  const dt = hd.querySelector('details'); if (dt){ document.addEventListener('click', e => { if (dt.open && !dt.contains(e.target)) dt.open = false; }); dt.querySelectorAll('nav a').forEach(a => a.addEventListener('click', () => { dt.open = false; })); } }
</script>
</body>
</html>
'''

if __name__ == '__main__':
    main()
