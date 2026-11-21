#!/usr/bin/env python3
"""scripts/cuspview.py — write dag/viewer/cusp.html, the photon and the cusp of the Hecke operator drawn as number theory.

Reads the integer level data `c<q> : BrandtCert n` (B₂(q), masses 12/|Aut E|, the Fricke involution) from
Definitions/Def_RH_Tower_FillM8.lean, re-checks here the integer facts that `BrandtCert.Good` states (row sums 3, Eichler's
mass sum (q−1)/2, mass-self-adjointness, the Fricke involution), and reads every status from dag/routes.jsonl. Eigenvalues,
eigenvectors, the graph layout and the Ihara roots are computed in the browser (float64) from those integers: pictures of
the data, not receipts and not statuses. Whether the integers are Sage's Brandt modules is Sage's word, not a Lean proof.
No library: HTML, CSS and JS inline. Run from the repo root with /usr/bin/python3 (standard library only)."""
import json, os, re

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
P = lambda *a: os.path.join(ROOT, *a)
SRC = 'Definitions/Def_RH_Tower_FillM8.lean'

NAMED = [
    'RH.FillM8.tower_levels', 'RH.FillM8.BrandtCert.ramanujan_abs', 'RH.FillM8.BrandtCert.ihara_rh',
    'RH.BrandtTower.T_photon', 'RH.BrandtTower.cusp_bound_all', 'RH.HornWick.Cusp.photon_hyperbolic',
    'RH.HornWick.Cusp.lt_edge_iff', 'RH.Thesis.GraphCasimir.photon_eigenvalue', 'Thermo47.sigma_prime',
    'RH.Thesis.SigmaLocalization.sigma_localization', 'RH.WalkAngle.tree_on_line',
    'RH.NaturalOfMeasure.cosTransform_heckeW', 'RH.NaturalHodge.poleMoment_heckeW',
    'RH.Thesis.Ramanujan167.ihara_root_on_circle',
    'RH.Thesis.FrobeniusTrace.frobTrace_zero', 'RH.Thesis.FrobeniusTrace.frobTrace_one', 'RH.Thesis.FrobeniusTrace.frobTrace_add_two',
    'RH.Thesis.FrobeniusTrace.frobTrace_eq_T_sub', 'RH.Thesis.FrobeniusTrace.frobTrace_photon', 'RH.Thesis.FrobeniusTrace.trace_frobenius_pow',
    'RH.Thesis.FrobeniusTrace.T_prime_pow_eq_dickson',
]


def read_jsonl(path):
    with open(path, encoding='utf-8') as f:
        return [json.loads(l) for l in f if l.strip()]


def ss_count(q):  # Def_RH_Tower_FillM8.lean, ssCount
    return q // 12 + (0 if q % 12 == 1 else 2 if q % 12 == 11 else 1)


def levels():
    with open(P(*SRC.split('/')), encoding='utf-8') as f:
        txt = f.read()
    m = re.search(r'def levelPrimes : List ℕ := \[([\d,\s]+)\]', txt)
    primes = [int(x) for x in m.group(1).split(',')] if m else []
    out, bad = [], []
    for mm in re.finditer(r'def c(\d+) : BrandtCert (\d+) := ⟨mkMat \d+ (\[\[.*?\]\]),\s*!\[([^\]]*)\],\s*!\[([^\]]*)\]⟩', txt, re.S):
        q, n = int(mm.group(1)), int(mm.group(2))
        if q not in primes:   # the 167·N Eichler levels of FillM8 Parts 5–6: not prime levels, other checks apply
            continue
        rows = json.loads(mm.group(3))
        B = [[(rows[i][j] if i < len(rows) and j < len(rows[i]) else 0) for j in range(n)] for i in range(n)]
        mass = [int(x) for x in mm.group(4).split(',')]
        fr = [int(x) for x in mm.group(5).split(',')]
        ok = (n == ss_count(q) and len(mass) == n and len(fr) == n and 2 * sum(mass) == q - 1
              and all(x > 0 for x in mass) and all(v >= 0 for r in B for v in r) and all(sum(r) == 3 for r in B)
              and all(mass[i] * B[i][j] == mass[j] * B[j][i] for i in range(n) for j in range(n))
              and all(fr[fr[i]] == i for i in range(n)) and all(mass[fr[i]] == mass[i] for i in range(n))
              and all(B[fr[i]][fr[j]] == B[i][j] for i in range(n) for j in range(n)))
        (out if ok else bad).append({'q': q, 'n': n, 'B': B, 'm': mass, 'fr': fr})
    out.sort(key=lambda L: L['q'])
    return out, bad, primes


def main():
    R = {r['name']: r for r in read_jsonl(P('dag', 'routes.jsonl'))}
    L, bad, primes = levels()
    nodes = {}
    for n in NAMED:
        r = R.get(n)
        nodes[n] = None if r is None else {'o': r['open'], 'd': r['door'], 'e': r['equiv'], 'l': r['live'],
                                           'ro': r['reaches_open'], 'h': r['hyps'], 'c': r['concl']}
    missing = [n for n in NAMED if nodes[n] is None]
    data = {'src': SRC, 'levels': L, 'levelPrimes': primes, 'nodes': nodes}
    blob = json.dumps(data, ensure_ascii=False, separators=(',', ':')).replace('</', '<\\/')
    out = P('dag', 'viewer', 'cusp.html')
    with open(out, 'w', encoding='utf-8') as f:
        f.write(TEMPLATE.replace('/*__DATA__*/', blob))
    notin = sorted(set(primes) - {x['q'] for x in L})
    print(f'cuspview: {len(L)} levels pass the integer checks ({sum(x["n"] for x in L)} classes), {len(bad)} fail '
          f'{[b["q"] for b in bad]}; levelPrimes without data: {notin or "none"}; missing named: {missing or "none"}; '
          f'wrote dag/viewer/cusp.html ({os.path.getsize(out) // 1024} KB)')


TEMPLATE = r'''<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Photon and cusp</title>
<style>
:root{
  --bg:#f7f7f5; --panel:#ffffff; --ink:#1d1f23; --muted:#62666e; --line:#d9dad6; --soft:#eeeeea; --grid:#e6e6e2;
  --accent:#2a5bd7; --open:#c2410c; --open-bg:#fff1e8; --sealed:#2f7d4f; --sealed-bg:#ecf6ef;
  --door:#2a5bd7; --equiv:#7c3aed; --equiv-bg:#f3edff; --live:#b7791f; --live-bg:#fff7e3;
  --even:#2a78d6; --odd:#e87ba4; --odd-ink:#b0406b; --band:rgba(42,120,214,.09);
  --div-neg:#2a78d6; --div-mid:#f0efec; --div-pos:#e34948;
  --mono:ui-monospace,SFMono-Regular,Menlo,Consolas,"DejaVu Sans Mono",monospace;
  --sans:-apple-system,BlinkMacSystemFont,"Segoe UI",Inter,Roboto,Helvetica,Arial,sans-serif;
  --serif:"Iowan Old Style","Palatino Linotype",Palatino,"Book Antiqua",Georgia,serif;
}
@media (prefers-color-scheme: dark){
  :root:not([data-theme="light"]){
    --bg:#15171a; --panel:#1d2024; --ink:#e6e7e9; --muted:#9aa0a8; --line:#33373d; --soft:#25282d; --grid:#2a2d32;
    --accent:#7aa2ff; --open:#ff9b6a; --open-bg:#3a2419; --sealed:#6fcf97; --sealed-bg:#1b2d22;
    --door:#7aa2ff; --equiv:#b794f6; --equiv-bg:#2a2140; --live:#f2c35b; --live-bg:#33290f;
    --even:#3987e5; --odd:#d55181; --odd-ink:#ee8db0; --band:rgba(57,135,229,.12);
    --div-neg:#3987e5; --div-mid:#383835; --div-pos:#e66767;
  }
}
:root[data-theme="dark"]{
  --bg:#15171a; --panel:#1d2024; --ink:#e6e7e9; --muted:#9aa0a8; --line:#33373d; --soft:#25282d; --grid:#2a2d32;
  --accent:#7aa2ff; --open:#ff9b6a; --open-bg:#3a2419; --sealed:#6fcf97; --sealed-bg:#1b2d22;
  --door:#7aa2ff; --equiv:#b794f6; --equiv-bg:#2a2140; --live:#f2c35b; --live-bg:#33290f;
  --even:#3987e5; --odd:#d55181; --odd-ink:#ee8db0; --band:rgba(57,135,229,.12);
  --div-neg:#3987e5; --div-mid:#383835; --div-pos:#e66767;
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
h3{font-size:15px;margin:16px 0 6px;font-weight:650}
.lede{color:var(--muted);margin:0 0 14px;max-width:840px}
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
.card{background:var(--panel);border:1px solid var(--line);border-radius:12px;padding:14px 16px}
.chart{background:var(--panel);border:1px solid var(--line);border-radius:12px;padding:12px 14px 10px;min-width:0}
.chart h4{margin:0;font-size:14px;font-weight:650}
.chart .cap{color:var(--muted);font-size:12.5px;margin:2px 0 6px}
.chart svg{display:block;width:100%;overflow:visible}
.grid2{display:grid;grid-template-columns:1fr 1fr;gap:14px}
.grid3{display:grid;grid-template-columns:1.25fr 1fr 1fr;gap:14px}
@media (max-width:980px){.grid3{grid-template-columns:1fr 1fr}.grid3>.wide{grid-column:1/-1}}
@media (max-width:760px){.grid2,.grid3{grid-template-columns:1fr}}
.ax text{fill:var(--muted);font-size:11px;font-family:var(--sans)}
.ax line{stroke:var(--grid);stroke-width:1}
.zero{stroke:var(--muted);stroke-width:1}
.lbl{fill:var(--ink);font-size:11.5px;font-family:var(--sans)}
.lbl.muted{fill:var(--muted)}
.legend{display:flex;flex-wrap:wrap;gap:6px 16px;color:var(--muted);font-size:13px;margin:8px 0 0;align-items:center}
.sw{display:inline-block;width:10px;height:10px;border-radius:50%;margin-right:6px;vertical-align:-1px}
.sw.even{background:var(--even)} .sw.odd{border:2px solid var(--odd);background:transparent}
.sw.ph{background:var(--ink);border-radius:2px;transform:rotate(45deg);width:9px;height:9px}
.sw.band{background:var(--band);border:1px solid var(--even);border-radius:2px;width:16px}
table.dict{border-collapse:collapse;width:100%;font-size:14px}
table.dict th,table.dict td{text-align:left;padding:8px 10px;border-bottom:1px solid var(--line);vertical-align:top}
table.dict th{color:var(--muted);font-weight:600;font-size:13px}
table.dict td.m{font-family:var(--serif);font-size:15.5px}
table.dict .ln{display:block;margin-top:3px;font-family:var(--sans);font-size:12px;color:var(--muted)}
.ctl{display:flex;flex-wrap:wrap;gap:10px 18px;align-items:center;margin:0 0 12px}
select,.btn{font:inherit;font-size:13.5px;padding:4px 10px;border:1px solid var(--line);background:var(--panel);color:var(--ink);border-radius:6px}
.btn{cursor:pointer} .btn:hover{background:var(--soft)}
.chips{display:flex;flex-wrap:wrap;gap:6px;margin:6px 0 0}
.chip{font:12.5px var(--mono);padding:3px 8px;border:1px solid var(--line);border-radius:999px;background:var(--panel);color:var(--ink);cursor:pointer}
.chip.on{border-color:var(--ink);box-shadow:0 0 0 1px var(--ink) inset}
.chip .d{display:inline-block;width:8px;height:8px;border-radius:50%;margin-right:5px;vertical-align:0}
.note{font-size:12.5px;color:var(--muted);margin:8px 0 0}
.ramp{display:flex;align-items:center;gap:8px;font-size:12px;color:var(--muted);margin-top:6px}
.ramp span.bar{flex:0 0 140px;height:10px;border-radius:3px;background:linear-gradient(90deg,var(--div-neg),var(--div-mid),var(--div-pos))}
#tip{position:fixed;z-index:20;pointer-events:none;background:var(--panel);color:var(--ink);border:1px solid var(--line);
  border-radius:8px;padding:8px 10px;font-size:13px;max-width:340px;box-shadow:0 4px 18px rgba(0,0,0,.14);display:none}
#tip .mono{font-size:11.5px;color:var(--muted);word-break:break-all}
footer{color:var(--muted);font-size:12.5px;border-top:1px solid var(--line);padding-top:12px}
</style>
</head>
<body>
<header>
  <h1>Photon and cusp</h1>
  <nav class="sec"><a href="#all-s">Every level</a><a href="#one-s">One level</a><a href="#tr-s">Trace</a><a href="#law-s">The law</a><a href="#win-s">Window side</a><a href="#dict-s">Dictionary</a></nav>
  <details><summary>Pages ▾</summary><nav><a href="math.html">RH as mathematics</a><a href="routes.html">Routes</a><a href="zeros.html">Zeros</a><a href="holes.html">Holes</a><a href="brandt.html">Brandt joins</a><a href="geometry.html">Geometry</a><a href="kerr.html">Kerr</a><a href="flow.html">Flow</a><a href="new.html">New in Lean</a><a href="results.html">New results</a><a href="loops.html">Loops</a><a href="orbits.html">Orbits</a><a href="step.html">Step</a><a href="levels.html">Levels</a><a href="unfold.html">Unfold</a><a href="codes.html">Codes</a><a href="index.html#/live">Statement graph →</a></nav></details>
</header>
<main>

<section id="all-s">
  <h2>One photon outside, every cusp eigenvalue inside</h2>
  <p class="lede" id="lede"></p>
  <div class="chart">
    <h4>Eigenvalues of T₂ at every prime level q in the tower</h4>
    <div class="cap">one row per level; hover a mark for its value, click a row to open that level below</div>
    <div id="strip"></div>
    <div class="legend">
      <span><i class="sw ph"></i>photon: λ = 3 = 2 + 1</span>
      <span><i class="sw even"></i>cusp, Fricke-even</span>
      <span><i class="sw odd"></i>cusp, Fricke-odd</span>
      <span><i class="sw band"></i>|λ| ≤ 2√2, the Ramanujan band</span>
    </div>
    <div class="ctl" style="margin:10px 0 0"><button class="btn" id="swapBtn">Fricke swap W<sub>q</sub></button><button class="btn" id="swapLoop">Keep swapping</button><span class="note" id="swapNote" style="margin:0"></span></div>
  </div>
</section>

<section id="one-s">
  <h2>One level, up close</h2>
  <p class="lede">The Brandt matrix B₂(q) is the adjacency matrix of the supersingular 2-isogeny graph mod q: one vertex per
  supersingular elliptic curve over 𝔽̄<sub>q</sub>, three 2-isogenies out of each. Its eigenvectors are functions on those
  curves. The photon is the constant function; the cusp eigenvectors change sign across the graph.</p>
  <div class="ctl"><label>level q <select id="lvl"></select></label><span id="lvlinfo" class="note" style="margin:0"></span></div>
  <div class="grid3">
    <div class="chart wide"><h4>The 2-isogeny graph, coloured by an eigenvector</h4><div class="cap">vertex size ∝ mass 12/|Aut E|; pick an eigenvalue</div>
      <div id="graph"></div><div class="chips" id="chips"></div>
      <div class="ramp"><span>−</span><span class="bar"></span><span>+</span><span id="ramp-note"></span></div>
      <div class="ctl" style="margin:8px 0 0"><button class="btn" id="swapBtn2">Swap the curves (W<sub>q</sub>)</button><span class="note" id="swapNote2" style="margin:0"></span></div></div>
    <div class="chart"><h4>Ihara roots, u-plane</h4><div class="cap">roots of 1 − λu + 2u² for each eigenvalue λ; circle |u| = 1/√2</div><div id="uplane"></div></div>
    <div class="chart"><h4>The same roots at s = −log₂ u</h4><div class="cap">0 ≤ Re s ≤ 1, one period of Im s</div><div id="splane"></div></div>
  </div>
  <p class="note" id="ihara-note"></p>
</section>

<section id="tr-s">
  <h2>The trace of Frobenius: a trace formula on one level</h2>
  <p class="lede">The Frobenius at 2 on the level-q Brandt module has a trace on its k-th power that can be read two ways. Geometrically it is an
  integer read off the Brandt matrix: F₀ = 2, F₁ = B₂, F<sub>k+2</sub> = B₂F<sub>k+1</sub> − 2F<sub>k</sub>, the same as T(2<sup>k</sup>) − 2T(2<sup>k−2</sup>), whose
  entries count isogenies of degree 2<sup>k</sup> between the curves. Spectrally it is Σ(α<sup>k</sup> + β<sup>k</sup>) over the eigenvalues λ of T₂, with
  α + β = λ and αβ = 2. The photon λ = 3 gives α = 2, β = 1 and the main term 2<sup>k</sup> + 1. Every cusp eigenvalue inside the Ramanujan band
  gives |α| = |β| = √2, so the cusp part never grows faster than 2<sup>k/2</sup>: a square-root error term, which is RH for the isogeny graph.
  The level is the one picked above.</p>
  <div class="card facts" id="tr-facts" style="margin-bottom:14px"></div>
  <div class="grid3">
    <div class="chart wide"><h4>Geometric side = spectral side</h4><div class="cap" id="tr-cap"></div><div id="tr-table" style="overflow-x:auto"></div></div>
    <div class="chart"><h4>The cusp part, divided by 2<sup>k/2</sup></h4><div class="cap">shaded: ±2(n − 1), the bound the Ramanujan band gives</div><div id="tr-plot"></div></div>
  </div>
  <p class="note" id="tr-note"></p>
</section>

<section id="law-s">
  <h2>Where the cusp eigenvalues fall</h2>
  <p class="lede">All cusp eigenvalues of T₂ over the levels above, against the spectral measure of the infinite
  3-regular tree (Kesten–McKay), (3/2π)·√(8 − λ²)/(9 − λ²) on |λ| ≤ 2√2. Serre proved that the eigenvalues of T<sub>p</sub>
  equidistribute to this measure as the level grows (J. AMS 1997); this histogram is that law at levels up to <span id="qmax"></span>.</p>
  <div class="grid2">
    <div class="chart"><h4>Histogram of cusp eigenvalues</h4><div class="cap" id="hist-cap"></div><div id="hist"></div></div>
    <div class="chart"><h4>The angle θ, with λ = 2√2 cos θ</h4><div class="cap">the same eigenvalues as Satake angles in [0, π]</div><div id="theta"></div></div>
  </div>
</section>

<section id="win-s">
  <h2>The window side speaks the same language</h2>
  <p class="lede">Hecke at a prime p acting on a window g (<span class="mono">heckeW p g</span>) multiplies its transform by
  p<sup>s</sup> + p<sup>1−s</sup>. On the line s = ½ + iτ that number is 2√p cos(τ log p), inside the band; at s = 1 it is
  p + 1, the photon. The pole moment M₀(g) = ĝ(i/2) is the transform at s = 1, so Hecke multiplies it by p + 1.</p>
  <div class="ctl"><label>prime p <select id="pp"></select></label></div>
  <div class="grid2">
    <div class="chart"><h4>On the line: p<sup>½+iτ</sup> + p<sup>½−iτ</sup></h4><div class="cap">= 2√p cos(τ log p); band ±2√p shaded</div><div id="wline"></div></div>
    <div class="chart"><h4>On the real segment: p<sup>σ</sup> + p<sup>1−σ</sup>, 0 ≤ σ ≤ 1</h4><div class="cap">the same λ axis; σ = ½ is the band edge, σ = 0, 1 the photon</div><div id="wreal"></div></div>
  </div>
</section>

<section id="dict-s">
  <h2>Dictionary</h2>
  <p class="lede">Badges are the Lean statuses of the statements named, from <span class="mono">dag/routes.jsonl</span>.</p>
  <div class="card" style="overflow-x:auto"><table class="dict" id="dict"></table></div>
</section>

<footer id="foot"></footer>
</main>
<div id="tip"></div>
<script>
const D = /*__DATA__*/;
const $ = id => document.getElementById(id);
const esc = s => String(s).replace(/[&<>"]/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c]));
const short = n => n.split('.').slice(-1)[0];
const NODE = n => D.nodes[n] || null;
const vlink = n => { const x = NODE(n); return 'index.html#/' + (x && (x.d || x.e) ? 'door' : 'node') + '/' + encodeURIComponent(n); };
function badges(n){
  const x = NODE(n);
  if (!x) return '<span class="badge b-missing">not in Lean data</span>';
  let s = x.o ? '<span class="badge b-open">open</span>' : '<span class="badge b-sealed">sealed</span>';
  if (!x.o && x.ro.length) s += `<span class="badge b-rests">rests on ${x.ro.length} open</span>`;
  if (x.l) s += '<span class="badge b-live">live</span>';
  if (x.e) s += '<span class="badge b-equiv">⟺ RH</span>'; else if (x.d) s += '<span class="badge b-door">door</span>';
  return s;
}
const ref = n => `<a class="mono" style="font-size:11.5px" href="${vlink(n)}">${esc(short(n))}</a> ${badges(n)}`;
const R8 = 2 * Math.SQRT2;

// ---------- tooltip ----------
const tip = $('tip');
function showTip(html, ev){ tip.innerHTML = html; tip.style.display = 'block'; const pad = 14, r = tip.getBoundingClientRect();
  let L = ev.clientX + pad, T = ev.clientY + pad; if (L + r.width > innerWidth - 8) L = ev.clientX - r.width - pad; if (T + r.height > innerHeight - 8) T = ev.clientY - r.height - pad;
  tip.style.left = Math.max(8, L) + 'px'; tip.style.top = Math.max(8, T) + 'px'; }
function hideTip(){ tip.style.display = 'none'; }
document.addEventListener('pointermove', ev => { const el = ev.target.closest && ev.target.closest('[data-tip]'); if (el) showTip(el.getAttribute('data-tip'), ev); else if (!ev.target.closest('.xh-host')) hideTip(); });

// ---------- linear algebra: Jacobi for symmetric matrices ----------
function jacobi(A){ // A: array of arrays, symmetric; returns {vals, vecs (columns)}
  const n = A.length, a = A.map(r => r.slice()), V = Array.from({length: n}, (_, i) => Array.from({length: n}, (_, j) => +(i === j)));
  for (let sweep = 0; sweep < 100; sweep++){
    let off = 0; for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) off += a[i][j] * a[i][j];
    if (off < 1e-24) break;
    for (let p = 0; p < n; p++) for (let q = p + 1; q < n; q++){
      if (Math.abs(a[p][q]) < 1e-300) continue;
      const th = (a[q][q] - a[p][p]) / (2 * a[p][q]), t = Math.sign(th || 1) / (Math.abs(th) + Math.sqrt(th * th + 1)), c = 1 / Math.sqrt(t * t + 1), s = t * c;
      for (let k = 0; k < n; k++){ const akp = a[k][p], akq = a[k][q]; a[k][p] = c * akp - s * akq; a[k][q] = s * akp + c * akq; }
      for (let k = 0; k < n; k++){ const apk = a[p][k], aqk = a[q][k]; a[p][k] = c * apk - s * aqk; a[q][k] = s * apk + c * aqk; }
      for (let k = 0; k < n; k++){ const vkp = V[k][p], vkq = V[k][q]; V[k][p] = c * vkp - s * vkq; V[k][q] = s * vkp + c * vkq; }
    }
  }
  return {vals: a.map((r, i) => r[i]), vecs: V};
}
// spectrum of B₂(q), split by the Fricke involution: S = M^{1/2} B M^{-1/2} is symmetric and fr-invariant
function spectrum(L){
  const n = L.n, sm = L.m.map(Math.sqrt), S = L.B.map((r, i) => r.map((b, j) => sm[i] * b / sm[j]));
  const even = [], odd = [], seen = new Set();
  for (let i = 0; i < n; i++){ if (seen.has(i)) continue; const j = L.fr[i]; seen.add(i); seen.add(j);
    const e = new Array(n).fill(0); if (i === j){ e[i] = 1; even.push(e); }
    else { e[i] = e[j] = Math.SQRT1_2; even.push(e); const o = new Array(n).fill(0); o[i] = Math.SQRT1_2; o[j] = -Math.SQRT1_2; odd.push(o); } }
  const out = [];
  for (const [Q, sg] of [[even, 1], [odd, -1]]){
    if (!Q.length) continue;
    const k = Q.length, Sq = Array.from({length: k}, (_, a) => Array.from({length: k}, (_, b) => { let s = 0; for (let i = 0; i < n; i++){ if (!Q[a][i]) continue; for (let j = 0; j < n; j++) if (Q[b][j]) s += Q[a][i] * S[i][j] * Q[b][j]; } return s; }));
    const {vals, vecs} = jacobi(Sq);
    for (let c = 0; c < k; c++){
      const y = new Array(n).fill(0); for (let a = 0; a < k; a++) for (let i = 0; i < n; i++) y[i] += vecs[a][c] * Q[a][i];
      const v = y.map((t, i) => t / sm[i]);                       // back to the B coordinates: functions on the curves
      const mx = v.reduce((m, t) => Math.abs(t) > Math.abs(m) ? t : m, 0); const vn = v.map(t => t / (mx || 1));
      out.push({lam: vals[c], sign: sg, v: vn});
    }
  }
  out.sort((a, b) => b.lam - a.lam);
  let ph = -1, best = 1e9; out.forEach((e, i) => { if (e.sign === 1 && Math.abs(e.lam - 3) < best){ best = Math.abs(e.lam - 3); ph = i; } });
  out.forEach((e, i) => e.photon = i === ph && best < 1e-8);
  return out;
}
const SPEC = D.levels.map(L => ({L, sp: spectrum(L)}));
const ALLCUSP = []; SPEC.forEach(({L, sp}) => sp.forEach(e => { if (!e.photon) ALLCUSP.push({q: L.q, lam: e.lam, sign: e.sign}); }));
const maxCusp = ALLCUSP.reduce((m, e) => Math.max(m, Math.abs(e.lam)), 0);

// ---------- chart kit ----------
function niceTicks(lo, hi, n){ const span = hi - lo || 1, s0 = span / n, p = Math.pow(10, Math.floor(Math.log10(s0))), e = s0 / p;
  const st = (e >= 5 ? 10 : e >= 2 ? 5 : e >= 1 ? 2 : 1) * p, out = []; for (let v = Math.ceil(lo / st) * st; v <= hi + 1e-12; v += st) out.push(+v.toPrecision(12)); return out; }
const fmtT = v => +v.toPrecision(3) + '';
function frame(W, H, m, x, y, opt){
  opt = opt || {};
  const sx = v => m.l + (v - x[0]) / (x[1] - x[0]) * (W - m.l - m.r), sy = v => m.t + (1 - (v - y[0]) / (y[1] - y[0])) * (H - m.t - m.b);
  let s = '<g class="ax">';
  if (!opt.noY) for (const v of niceTicks(y[0], y[1], opt.ny || 4)){ const Y = sy(v); s += `<line x1="${m.l}" x2="${W - m.r}" y1="${Y}" y2="${Y}"/><text x="${m.l - 6}" y="${Y + 3.5}" text-anchor="end">${opt.yfmt ? opt.yfmt(v) : fmtT(v)}</text>`; }
  for (const v of (opt.xt || niceTicks(x[0], x[1], Math.max(3, Math.floor(W / 80))))){ const X = sx(v); s += `<text x="${X}" y="${H - m.b + 16}" text-anchor="middle">${opt.xfmt ? opt.xfmt(v) : fmtT(v)}</text>`; }
  s += '</g>';
  if (opt.xlab) s += `<text x="${W - m.r}" y="${H - 2}" text-anchor="end" class="lbl muted" style="font-size:10.5px">${opt.xlab}</text>`;
  return {sx, sy, s};
}
const path = (pts, sx, sy) => pts.map((p, i) => (i ? 'L' : 'M') + sx(p[0]).toFixed(1) + ',' + sy(p[1]).toFixed(1)).join('');

// ---------- every level ----------
let SEL = null;
let SWON = false, SWU = 0, SWANIM = 0, SWLOOP = false;   // the Fricke swap: on/off, progress 0..1, animation handle, looping
function renderStrip(){
  const box = $('strip'), W = Math.max(320, box.clientWidth), rowH = SWON ? (W < 600 ? 14 : 18) : (W < 600 ? 10 : 12), m = {l: 40, r: 14, t: 26, b: 30};
  const H = m.t + m.b + rowH * SPEC.length, x = [-3.15, 3.35];
  const sx = v => m.l + (v - x[0]) / (x[1] - x[0]) * (W - m.l - m.r);
  let s = `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="T2 eigenvalues at ${SPEC.length} levels">`;
  s += `<rect x="${sx(-R8)}" y="${m.t - 6}" width="${sx(R8) - sx(-R8)}" height="${H - m.t - m.b + 10}" style="fill:var(--band)"/>`;
  for (const [v, l, a, dx] of [[-R8, '−2√2', 'middle', 0], [R8, '2√2', 'end', -3], [3, '3', 'start', 3]]){
    s += `<line x1="${sx(v)}" x2="${sx(v)}" y1="${m.t - 8}" y2="${H - m.b + 4}" style="stroke:${v === 3 ? 'var(--ink)' : 'var(--even)'};stroke-dasharray:3 3;opacity:.7"/>`;
    s += `<text x="${sx(v) + dx}" y="${m.t - 12}" text-anchor="${a}" class="lbl muted" style="font-size:10.5px">${l}</text>`; }
  s += '<g class="ax">'; for (const v of [-3, -2, -1, 0, 1, 2, 3]) s += `<text x="${sx(v)}" y="${H - m.b + 18}" text-anchor="middle">${v}</text>`; s += '</g>';
  s += `<text x="${W - m.r}" y="${H - 2}" text-anchor="end" class="lbl muted" style="font-size:10.5px">eigenvalue λ of T₂</text>`;
  SPEC.forEach(({L, sp}, k) => {
    const Y = m.t + rowH * k + rowH / 2, on = SEL === L.q;
    s += `<g data-q="${L.q}" style="cursor:pointer"><rect x="0" y="${Y - rowH / 2}" width="${W}" height="${rowH}" style="fill:${on ? 'var(--soft)' : 'transparent'}"/>`;
    const near = SPEC.findIndex(t => t.L.q === SEL), every = rowH < 12 ? 3 : 2;
    if (on || (k % every === 0 && Math.abs(k - near) > 1)) s += `<text x="${m.l - 8}" y="${Y + 3.5}" text-anchor="end" class="lbl ${on ? '' : 'muted'}" style="font-size:10.5px">${L.q}</text>`;
    s += `<line x1="${sx(x[0])}" x2="${sx(x[1])}" y1="${Y}" y2="${Y}" style="stroke:var(--grid);stroke-width:1"/>`;
    for (const e of sp){
      const odd = !e.photon && e.sign < 0, Ym = SWON ? Y - rowH * 0.36 * (odd ? Math.cos(Math.PI * SWU) : 1) : Y;
      const X = sx(e.lam), t = `<b>q = ${L.q}</b> (${L.n} curves)<br>λ = ${e.lam.toFixed(5)}${e.photon ? ' — the photon (constant eigenvector)' : `, Fricke-${e.sign > 0 ? 'even' : 'odd'}<br>θ = ${(Math.acos(Math.max(-1, Math.min(1, e.lam / R8))) * 180 / Math.PI).toFixed(1)}°, |λ|/2√2 = ${(Math.abs(e.lam) / R8).toFixed(3)}`}${SWON ? `<br>W<sub>q</sub> acts on its eigenvector by ${odd ? '−1' : '+1'}` : ''}`;
      const r = Math.max(2.6, rowH * (SWON ? 0.2 : 0.3));
      if (SWON) s += `<line x1="${X}" y1="${Y}" x2="${X}" y2="${Ym}" style="stroke:${e.photon ? 'var(--ink)' : odd ? 'var(--odd)' : 'var(--even)'};stroke-width:1.3"/>`;
      if (e.photon) s += `<rect data-tip="${esc(t)}" x="${X - r}" y="${Ym - r}" width="${2 * r}" height="${2 * r}" transform="rotate(45 ${X} ${Ym})" style="fill:var(--ink)"/>`;
      else if (e.sign > 0) s += `<circle data-tip="${esc(t)}" cx="${X}" cy="${Ym}" r="${r}" style="fill:var(--even);stroke:var(--panel);stroke-width:1"/>`;
      else s += `<circle data-tip="${esc(t)}" cx="${X}" cy="${Ym}" r="${r - 0.6}" style="fill:var(--panel);stroke:var(--odd);stroke-width:1.6"/>`;
    }
    s += '</g>';
  });
  s += '</svg>';
  box.innerHTML = s;
  box.querySelectorAll('[data-q]').forEach(g => g.addEventListener('click', () => { setLevel(+g.getAttribute('data-q')); $('one-s').scrollIntoView({behavior: 'smooth'}); }));
}

// ---------- one level ----------
let PICK = 0;
const layoutCache = {};
function layout(L){
  if (layoutCache[L.q]) return layoutCache[L.q];
  const n = L.n, P = Array.from({length: n}, (_, i) => [Math.cos(2 * Math.PI * i / n), Math.sin(2 * Math.PI * i / n)]);
  const E = []; for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) if (L.B[i][j] || L.B[j][i]) E.push([i, j]);
  const k = 1.6 / Math.sqrt(n);
  for (let it = 0; it < 600; it++){
    const F = P.map(() => [0, 0]), temp = 0.12 * (1 - it / 600) + 0.004;
    for (let i = 0; i < n; i++) for (let j = 0; j < n; j++){ if (i === j) continue; const dx = P[i][0] - P[j][0], dy = P[i][1] - P[j][1], d2 = dx * dx + dy * dy + 1e-6, d = Math.sqrt(d2);
      F[i][0] += k * k * dx / d2; F[i][1] += k * k * dy / d2; }
    for (const [i, j] of E){ const dx = P[i][0] - P[j][0], dy = P[i][1] - P[j][1], d = Math.sqrt(dx * dx + dy * dy) + 1e-9, f = d * d / k;
      F[i][0] -= f * dx / d; F[i][1] -= f * dy / d; F[j][0] += f * dx / d; F[j][1] += f * dy / d; }
    for (let i = 0; i < n; i++){ const f = Math.hypot(F[i][0], F[i][1]) + 1e-12, st = Math.min(f, temp); P[i][0] += F[i][0] / f * st; P[i][1] += F[i][1] / f * st; P[i][0] *= 0.995; P[i][1] *= 0.995; }
  }
  return (layoutCache[L.q] = {P, E});
}
function divColor(t){ // t in [-1, 1] -> diverging blue / gray / red, read from the CSS tokens
  const cs = getComputedStyle(document.documentElement), hex = v => { v = cs.getPropertyValue(v).trim(); return [1, 3, 5].map(i => parseInt(v.slice(i, i + 2), 16)); };
  const a = hex('--div-neg'), mid = hex('--div-mid'), b = hex('--div-pos'), u = Math.min(1, Math.abs(t)), end = t < 0 ? a : b;
  return 'rgb(' + mid.map((c, i) => Math.round(c + (end[i] - c) * u)).join(',') + ')';
}
function renderGraph(){
  const S = SPEC.find(s => s.L.q === SEL); if (!S) return;
  const {L, sp} = S, {P, E} = layout(L), e = sp[PICK] || sp[0];
  const box = $('graph'), W = Math.max(280, box.clientWidth), H = Math.min(420, Math.max(260, W * 0.72)), pad = 26;
  const xs = P.map(p => p[0]), ys = P.map(p => p[1]), x0 = Math.min(...xs), x1 = Math.max(...xs), y0 = Math.min(...ys), y1 = Math.max(...ys);
  const sc = Math.min((W - 2 * pad) / (x1 - x0 || 1), (H - 2 * pad) / (y1 - y0 || 1));
  const X = i => W / 2 + (P[i][0] - (x0 + x1) / 2) * sc, Y = i => H / 2 + (P[i][1] - (y0 + y1) / 2) * sc;
  // the Fricke swap moves curve i to the place of its partner fr[i]; partners pass on opposite sides of the line joining them
  const u = SWON ? SWU : 0, bump = 0.25 * Math.sin(Math.PI * u);
  const PX = i => { const j = L.fr[i], ax = X(i), ay = Y(i); if (j === i || u === 0) return [ax, ay];
    const dx = X(j) - ax, dy = Y(j) - ay; return [ax + dx * u - dy * bump, ay + dy * u + dx * bump]; };
  let s = `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="2-isogeny graph mod ${L.q}">`;
  if (SWON) for (let i = 0; i < L.n; i++){ const j = L.fr[i]; if (j > i) s += `<line x1="${X(i)}" y1="${Y(i)}" x2="${X(j)}" y2="${Y(j)}" style="stroke:var(--odd);stroke-width:1;stroke-dasharray:2 4;opacity:.6"/>`; }
  for (const [i, j] of E){ const w = Math.max(L.B[i][j], L.B[j][i]), a = PX(i), b = PX(j);
    s += `<line x1="${a[0]}" y1="${a[1]}" x2="${b[0]}" y2="${b[1]}" style="stroke:var(--muted);stroke-width:${w > 1 ? 2.6 : 1.2};opacity:.55"/>`; }
  const rad = i => 4 + 1.6 * Math.sqrt(L.m[i]);
  for (let i = 0; i < L.n; i++) if (L.B[i][i]){ const a = PX(i); s += `<circle cx="${a[0]}" cy="${a[1] - rad(i) - 5}" r="5" style="fill:none;stroke:var(--muted);stroke-width:1.2;opacity:.55"/>`; }
  for (let i = 0; i < L.n; i++){
    const aut = 12 / L.m[i], jl = L.m[i] === 3 ? ' (j = 1728)' : L.m[i] === 2 ? ' (j = 0)' : '', a = PX(i);
    const t = `<b>curve ${i}</b>${jl}<br>mass 12/|Aut E| = ${L.m[i]}, |Aut E| = ${aut}<br>2-isogenies to: ${L.B[i].map((b, j) => b ? (b > 1 ? b + '×' : '') + j : '').filter(Boolean).join(', ')}<br>eigenvector value ${e.v[i].toFixed(3)}<br>Fricke partner: curve ${L.fr[i]}${L.fr[i] === i ? ' (fixed by W<sub>q</sub>)' : ''}`;
    if (SWON && L.fr[i] === i) s += `<circle cx="${a[0]}" cy="${a[1]}" r="${rad(i) + 3}" style="fill:none;stroke:var(--odd);stroke-width:1;stroke-dasharray:2 2"/>`;
    s += `<circle data-tip="${esc(t)}" cx="${a[0]}" cy="${a[1]}" r="${rad(i)}" style="fill:${divColor(e.v[i])};stroke:var(--ink);stroke-width:1"/>`;
  }
  s += '</svg>';
  const nFix = L.fr.filter((j, i) => j === i).length;
  $('swapNote2').textContent = !SWON ? `W_q pairs ${L.n - nFix} curves and fixes ${nFix}` :
    `W_q pairs ${L.n - nFix} curves and fixes ${nFix} (dashed); ` + (e.photon ? 'the photon is constant, so nothing changes' :
    e.sign > 0 ? 'this eigenvector is Fricke-even: after the swap every curve shows its old colour' :
    'this eigenvector is Fricke-odd: after the swap every colour has turned to its opposite');
  box.innerHTML = s;
  $('ramp-note').textContent = e.photon ? 'photon: constant on every curve' : `λ = ${e.lam.toFixed(4)}, Fricke-${e.sign > 0 ? 'even' : 'odd'}; values scaled to max |v| = 1`;
  $('chips').innerHTML = sp.map((x, k) => `<button class="chip${k === PICK ? ' on' : ''}" data-k="${k}"><span class="d" style="${x.photon ? 'background:var(--ink);border-radius:2px' : x.sign > 0 ? 'background:var(--even)' : 'border:2px solid var(--odd)'}"></span>${x.photon ? 'photon 3' : x.lam.toFixed(3)}</button>`).join('');
}
function renderIhara(){
  const S = SPEC.find(s => s.L.q === SEL); if (!S) return;
  const {sp} = S, roots = [];
  for (const e of sp){ const disc = e.lam * e.lam - 8;
    if (disc <= 0){ const re = e.lam / 4, im = Math.sqrt(-disc) / 4; roots.push({re, im, e}, {re, im: -im, e}); }
    else { roots.push({re: (e.lam + Math.sqrt(disc)) / 4, im: 0, e}, {re: (e.lam - Math.sqrt(disc)) / 4, im: 0, e}); } }
  // u-plane
  const bu = $('uplane'), Wu = Math.max(220, bu.clientWidth), Hu = Wu, m = 26, R = 1.12, su = v => Wu / 2 + v / R * (Wu / 2 - m), tu = v => Hu / 2 - v / R * (Hu / 2 - m);
  let s = `<svg viewBox="0 0 ${Wu} ${Hu}" role="img" aria-label="Ihara roots">`;
  s += `<line x1="${m / 2}" x2="${Wu - m / 2}" y1="${tu(0)}" y2="${tu(0)}" style="stroke:var(--grid)"/><line x1="${su(0)}" x2="${su(0)}" y1="${m / 2}" y2="${Hu - m / 2}" style="stroke:var(--grid)"/>`;
  s += `<circle cx="${su(0)}" cy="${tu(0)}" r="${su(1) - su(0)}" style="fill:none;stroke:var(--grid);stroke-dasharray:3 3"/>`;
  s += `<circle cx="${su(0)}" cy="${tu(0)}" r="${su(Math.SQRT1_2) - su(0)}" style="fill:none;stroke:var(--even);stroke-width:1.5"/>`;
  s += `<text x="${su(0.5)}" y="${tu(-0.62)}" class="lbl muted" style="font-size:10.5px">|u| = 1/√2</text><text x="${su(0.72)}" y="${tu(0.78)}" class="lbl muted" style="font-size:10.5px">|u| = 1</text>`;
  for (const r of roots){ const t = r.e.photon ? `photon λ = 3: u = ${r.re.toFixed(3)} (s = ${(-Math.log2(r.re)).toFixed(3)})` : `λ = ${r.e.lam.toFixed(4)}: u = ${r.re.toFixed(3)} ${r.im >= 0 ? '+' : '−'} ${Math.abs(r.im).toFixed(3)}i, |u|² = ${(r.re * r.re + r.im * r.im).toFixed(6)}`;
    s += r.e.photon ? `<rect data-tip="${esc(t)}" x="${su(r.re) - 5}" y="${tu(r.im) - 5}" width="10" height="10" transform="rotate(45 ${su(r.re)} ${tu(r.im)})" style="fill:var(--ink)"/>`
      : r.e.sign > 0 ? `<circle data-tip="${esc(t)}" cx="${su(r.re)}" cy="${tu(r.im)}" r="4.5" style="fill:var(--even);stroke:var(--panel);stroke-width:1.5"/>`
      : `<circle data-tip="${esc(t)}" cx="${su(r.re)}" cy="${tu(r.im)}" r="4" style="fill:var(--panel);stroke:var(--odd);stroke-width:1.8"/>`; }
  s += `<text x="${su(1)}" y="${tu(0) + 16}" text-anchor="middle" class="lbl muted" style="font-size:10.5px">1</text><text x="${su(0.5)}" y="${tu(0) + 16}" text-anchor="middle" class="lbl muted" style="font-size:10.5px">½</text>`;
  bu.innerHTML = s + '</svg>';
  // s-plane: s = −log₂ u, Re s = −log₂|u|, Im s = −arg(u)/log 2, one period (−π/log 2, π/log 2]
  const bs = $('splane'), Ws = Math.max(220, bs.clientWidth), Hs = Ws, ms = {l: 34, r: 12, t: 10, b: 28}, per = Math.PI / Math.LN2;
  const f = frame(Ws, Hs, ms, [-0.15, 1.15], [-per, per], {xt: [0, 0.5, 1], xfmt: v => v === 0.5 ? '½' : String(v), ny: 6, yfmt: v => v.toFixed(0), xlab: 'Re s'});
  let t2 = `<svg viewBox="0 0 ${Ws} ${Hs}" role="img" aria-label="roots in s">` + f.s;
  t2 += `<rect x="${f.sx(0)}" y="${ms.t}" width="${f.sx(1) - f.sx(0)}" height="${Hs - ms.t - ms.b}" style="fill:var(--soft);opacity:.6"/>`;
  t2 += `<line x1="${f.sx(0.5)}" x2="${f.sx(0.5)}" y1="${ms.t}" y2="${Hs - ms.b}" style="stroke:var(--even);stroke-width:1.5"/>`;
  t2 += `<text x="${f.sx(0.5) + 4}" y="${ms.t + 12}" class="lbl muted" style="font-size:10.5px">Re s = ½</text>`;
  for (const r of roots){ const mod = Math.hypot(r.re, r.im), sr = -Math.log2(mod), si = -Math.atan2(r.im, r.re) / Math.LN2;
    const t = r.e.photon ? `photon: s = ${sr.toFixed(3)}` : `λ = ${r.e.lam.toFixed(4)}: s = ${sr.toFixed(4)} ${si >= 0 ? '+' : '−'} ${Math.abs(si).toFixed(3)}i`;
    t2 += r.e.photon ? `<rect data-tip="${esc(t)}" x="${f.sx(sr) - 5}" y="${f.sy(si) - 5}" width="10" height="10" transform="rotate(45 ${f.sx(sr)} ${f.sy(si)})" style="fill:var(--ink)"/>`
      : r.e.sign > 0 ? `<circle data-tip="${esc(t)}" cx="${f.sx(sr)}" cy="${f.sy(si)}" r="4.5" style="fill:var(--even);stroke:var(--panel);stroke-width:1.5"/>`
      : `<circle data-tip="${esc(t)}" cx="${f.sx(sr)}" cy="${f.sy(si)}" r="4" style="fill:var(--panel);stroke:var(--odd);stroke-width:1.8"/>`; }
  bs.innerHTML = t2 + '</svg>';
  const worst = sp.filter(e => !e.photon).reduce((m, e) => Math.max(m, Math.abs(e.lam)), 0);
  $('ihara-note').innerHTML = `At q = ${SEL}: the largest cusp |λ| is ${worst.toFixed(4)} against 2√2 = ${R8.toFixed(4)}, so every cusp root has |u|² = ½ and Re s = ½.
    The photon's roots are u = 1 and u = ½, i.e. s = 0 and s = 1: the edges of the strip, off the line. Lean, for every certified level:
    ${ref('RH.FillM8.BrandtCert.ramanujan_abs')} (|λ| ≤ 2√2 off the photon) and ${ref('RH.FillM8.BrandtCert.ihara_rh')} (‖u‖² = ½).`;
}
function setLevel(q){
  SEL = q; PICK = 0; $('lvl').value = q;
  const S = SPEC.find(s => s.L.q === q), L = S.L;
  const nEven = S.sp.filter(e => e.sign > 0 && !e.photon).length, nOdd = S.sp.filter(e => e.sign < 0).length;
  $('lvlinfo').innerHTML = `${L.n} supersingular curves · masses sum to ${L.m.reduce((a, b) => a + b, 0)} = (q − 1)/2 · cusp: ${nEven} Fricke-even, ${nOdd} Fricke-odd`;
  const firstCusp = S.sp.findIndex(e => !e.photon); PICK = firstCusp < 0 ? 0 : firstCusp;
  renderStrip(); renderGraph(); renderIhara(); renderTrace();
}
// ---------- the trace of Frobenius ----------
const KMAX = 14;
function frobTraces(L){
  const n = L.n, B = L.B, mul = (A, C) => A.map(r => C[0].map((_, j) => r.reduce((s, a, k) => s + a * C[k][j], 0))), tr = A => A.reduce((s, r, i) => s + r[i], 0);
  let F0 = B.map((r, i) => r.map((_, j) => i === j ? 2 : 0)), F1 = B.map(r => r.slice()), T0 = B.map((r, i) => r.map((_, j) => i === j ? 1 : 0)), T1 = B.map(r => r.slice());
  const G = [tr(F0), tr(F1)], trT = [tr(T0), tr(T1)];
  for (let k = 2; k <= KMAX; k++){
    const F2 = mul(B, F1).map((r, i) => r.map((v, j) => v - 2 * F0[i][j])); G.push(tr(F2)); F0 = F1; F1 = F2;          // frobTrace_add_two
    const T2 = mul(B, T1).map((r, i) => r.map((v, j) => v - 2 * T0[i][j])); trT.push(tr(T2)); T0 = T1; T1 = T2; }      // T(2^k), Hecke recursion
  return {G, trT};
}
function renderTrace(){
  const S = SPEC.find(s => s.L.q === SEL); if (!S) return;
  const {L, sp} = S, {G, trT} = frobTraces(L), n = L.n;
  const spec = k => sp.reduce((s, e) => { let c0 = 2, c1 = e.lam; if (k === 0) return s + 2; for (let i = 2; i <= k; i++){ const c2 = e.lam * c1 - 2 * c0; c0 = c1; c1 = c2; } return s + c1; }, 0);
  let maxDiff = 0, maxHecke = 0, rows = '';
  const cusp = [];
  for (let k = 0; k <= KMAX; k++){
    const sk = spec(k), ph = Math.pow(2, k) + 1, c = G[k] - ph, hk = k >= 2 ? trT[k] - 2 * trT[k - 2] : G[k];
    maxDiff = Math.max(maxDiff, Math.abs(sk - G[k]) / Math.max(1, Math.abs(G[k]))); maxHecke = Math.max(maxHecke, Math.abs(hk - G[k]));
    cusp.push(c / Math.pow(2, k / 2));
    if (k >= 1 && k <= 12) rows += `<tr><td>${k}</td><td>${G[k]}</td><td>${sk.toFixed(3)}</td><td>${ph}</td><td>${c}</td><td>${(c / Math.pow(2, k / 2)).toFixed(3)}</td></tr>`;
  }
  $('tr-table').innerHTML = `<table style="border-collapse:collapse;font:12px var(--mono);width:100%"><tr style="color:var(--muted)"><th style="text-align:left">k</th><th>tr F<sub>k</sub> (geometric)</th><th>Σ(α<sup>k</sup> + β<sup>k</sup>)</th><th>photon 2<sup>k</sup> + 1</th><th>cusp part</th><th>cusp / 2<sup>k/2</sup></th></tr>${rows}</table>`
    .replace(/<td>/g, '<td style="text-align:right;padding:2px 6px;border-top:1px solid var(--line)">').replace(/<th>/g, '<th style="text-align:right;padding:2px 6px;font-weight:600">');
  $('tr-cap').textContent = `level q = ${L.q}, ${n} curves; integers on the left from the Brandt matrix, sums on the right from the ${n} eigenvalues of T₂`;
  const box = $('tr-plot'), W = Math.max(260, box.clientWidth), H = 220, m = {l: 40, r: 10, t: 12, b: 28}, bd = 2 * (n - 1);
  const yl = Math.max(bd, ...cusp.map(Math.abs)) * 1.1, {sx, sy, s: ax} = frame(W, H, m, [-0.5, KMAX + 0.5], [-yl, yl], {xt: [0, 2, 4, 6, 8, 10, 12, 14], xlab: 'k'});
  let s = `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="cusp part of the Frobenius trace">${ax}`;
  s += `<rect x="${sx(-0.5)}" y="${sy(bd)}" width="${sx(KMAX + 0.5) - sx(-0.5)}" height="${sy(-bd) - sy(bd)}" style="fill:var(--band)"/>`;
  s += `<line x1="${sx(-0.5)}" x2="${sx(KMAX + 0.5)}" y1="${sy(0)}" y2="${sy(0)}" style="stroke:var(--muted);stroke-width:1"/>`;
  s += `<path d="${cusp.map((v, k) => (k ? 'L' : 'M') + sx(k).toFixed(1) + ',' + sy(v).toFixed(1)).join('')}" style="fill:none;stroke:var(--odd);stroke-width:1.6"/>`;
  cusp.forEach((v, k) => s += `<circle data-tip="${esc(`k = ${k}: cusp part ${(G[k] - Math.pow(2, k) - 1)}, divided by 2^{k/2}: ${v.toFixed(4)}`)}" cx="${sx(k)}" cy="${sy(v)}" r="3.4" style="fill:var(--odd)"/>`);
  box.innerHTML = s + '</svg>';
  $('tr-note').innerHTML = `Checks run in this browser on the integer data: the geometric and spectral sides agree to ${maxDiff.toExponential(1)} (relative), and tr F<sub>k</sub> equals tr T(2<sup>k</sup>) − 2 tr T(2<sup>k−2</sup>) exactly (largest difference ${maxHecke}). At k = 0 every cusp eigenvalue contributes exactly 2, so the cusp part is the bound ${bd} itself; for 1 ≤ k ≤ ${KMAX} the largest |cusp part| / 2<sup>k/2</sup> is ${Math.max(...cusp.slice(1).map(Math.abs)).toFixed(3)}, against the bound ${bd}.`;
}
function renderTrFacts(){
  $('tr-facts').innerHTML = [
    ['The Frobenius trace starts at 2 and T₂, and steps by F<sub>k+2</sub> = T₂F<sub>k+1</sub> − 2F<sub>k</sub>; it is the trace of the k-th power of the 2 × 2 Frobenius', ['RH.Thesis.FrobeniusTrace.frobTrace_zero', 'RH.Thesis.FrobeniusTrace.frobTrace_one', 'RH.Thesis.FrobeniusTrace.frobTrace_add_two', 'RH.Thesis.FrobeniusTrace.trace_frobenius_pow']],
    ['It equals T(2<sup>k+2</sup>) − 2T(2<sup>k</sup>), and T(p<sup>k</sup>) is a Dickson polynomial in T(p)', ['RH.Thesis.FrobeniusTrace.frobTrace_eq_T_sub', 'RH.Thesis.FrobeniusTrace.T_prime_pow_eq_dickson']],
    ['On the photon it acts by 1 + 2<sup>k</sup>: the main term', ['RH.Thesis.FrobeniusTrace.frobTrace_photon']],
    ['Every cusp eigenvalue of the tower lies in the Ramanujan band, so the cusp terms are O(2<sup>k/2</sup>)', ['RH.FillM8.BrandtCert.ramanujan_abs', 'RH.FillM8.BrandtCert.ihara_rh']],
  ].map(([t, r]) => `<div>${t}<br>${r.map(ref).join(' · ')}</div>`).join('');
}
$('lvl').innerHTML = SPEC.map(({L}) => `<option value="${L.q}">${L.q} (${L.n} curves)</option>`).join('');
$('lvl').addEventListener('change', e => setLevel(+e.target.value));
$('chips').addEventListener('click', e => { const b = e.target.closest('[data-k]'); if (b){ PICK = +b.dataset.k; renderGraph(); } });

// ---------- the Fricke swap ----------
function swapNote(){
  $('swapNote').innerHTML = SWON ? 'Each eigenvector lies in one Fricke sector, so W<sub>q</sub> leaves every eigenvalue in place and acts on its eigenvector by +1 (Fricke-even: the tick stays up) or −1 (Fricke-odd: the tick turns down). The generator checks on the integer data that W<sub>q</sub> is an involution of the curves preserving masses and 2-isogenies.' : '';
  $('swapLoop').textContent = SWLOOP ? 'Stop swapping' : 'Keep swapping';
}
function renderSwap(){ renderStrip(); renderGraph(); swapNote(); }
function swapTo(target){
  cancelAnimationFrame(SWANIM); SWLOOP = false; SWON = true; const from = SWU, t0 = performance.now(); let last = 0;
  const step = now => { const a = Math.min(1, (now - t0) / 1600);
    if (now - last > 40 || a === 1){ last = now; SWU = from + (target - from) * (0.5 - 0.5 * Math.cos(Math.PI * a)); if (a === 1 && target === 0) SWON = false; renderSwap(); }
    if (a < 1) SWANIM = requestAnimationFrame(step); };
  SWANIM = requestAnimationFrame(step);
}
const swapToggle = () => swapTo(SWON && SWU > 0.5 ? 0 : 1);
$('swapBtn').addEventListener('click', swapToggle);
$('swapBtn2').addEventListener('click', swapToggle);
$('swapLoop').addEventListener('click', () => {
  cancelAnimationFrame(SWANIM); if (SWLOOP){ SWLOOP = false; renderSwap(); return; }
  SWLOOP = true; SWON = true; const t0 = performance.now() - Math.acos(1 - 2 * SWU) / Math.PI * 1600; let last = 0;
  const step = now => { if (now - last > 40){ last = now; SWU = 0.5 - 0.5 * Math.cos(Math.PI * (now - t0) / 1600); renderSwap(); } if (SWLOOP) SWANIM = requestAnimationFrame(step); };
  SWANIM = requestAnimationFrame(step);
});

// ---------- the law ----------
function renderLaw(){
  const kmc = l => 3 * Math.sqrt(Math.max(0, 8 - l * l)) / (2 * Math.PI * (9 - l * l));
  const nb = 24, lo = -R8, hi = R8, w = (hi - lo) / nb, bins = new Array(nb).fill(0);
  for (const e of ALLCUSP){ let k = Math.floor((e.lam - lo) / w); k = Math.max(0, Math.min(nb - 1, k)); bins[k]++; }
  const N = ALLCUSP.length, dens = bins.map(c => c / (N * w));
  $('hist-cap').textContent = `${N} cusp eigenvalues from ${SPEC.length} levels; bars: density per unit λ; curve: Kesten–McKay`;
  $('qmax').textContent = Math.max(...SPEC.map(s => s.L.q));
  const box = $('hist'), W = Math.max(280, box.clientWidth), H = 220, m = {l: 40, r: 12, t: 10, b: 30};
  const ymax = Math.max(...dens, kmc(0)) * 1.15, f = frame(W, H, m, [lo - 0.15, hi + 0.15], [0, ymax], {xlab: 'λ'});
  let s = `<svg viewBox="0 0 ${W} ${H}">` + f.s;
  bins.forEach((c, k) => { const x0 = f.sx(lo + k * w) + 1, x1 = f.sx(lo + (k + 1) * w) - 1, y = f.sy(dens[k]);
    s += `<rect data-tip="${esc(`λ ∈ [${(lo + k * w).toFixed(2)}, ${(lo + (k + 1) * w).toFixed(2)}): ${c} eigenvalues<br>density ${dens[k].toFixed(3)}, Kesten–McKay ${kmc(lo + (k + 0.5) * w).toFixed(3)}`)}" x="${x0}" y="${y}" width="${Math.max(1, x1 - x0)}" height="${f.sy(0) - y}" rx="2" style="fill:var(--even);opacity:.75"/>`; });
  const pts = []; for (let i = 0; i <= 200; i++){ const l = lo + (hi - lo) * i / 200; pts.push([l, kmc(l)]); }
  s += `<path d="${path(pts, f.sx, f.sy)}" style="fill:none;stroke:var(--ink);stroke-width:2"/>`;
  s += `<line x1="${f.sx(-0.9)}" x2="${f.sx(-0.5)}" y1="${f.sy(ymax * 0.93)}" y2="${f.sy(ymax * 0.93)}" style="stroke:var(--ink);stroke-width:2"/><text x="${f.sx(-0.42)}" y="${f.sy(ymax * 0.93) + 4}" class="lbl">Kesten–McKay</text>`;
  box.innerHTML = s + '</svg>';
  // θ histogram vs (2/π)·... : the tree measure in θ is (3/π)·2 sin²θ / (9 − 8cos²θ) · ... ; show the pushforward numerically
  const tb = $('theta'), Wt = Math.max(280, tb.clientWidth), nt = 18, tw = Math.PI / nt, tbins = new Array(nt).fill(0);
  for (const e of ALLCUSP){ const th = Math.acos(Math.max(-1, Math.min(1, e.lam / R8))); tbins[Math.min(nt - 1, Math.floor(th / tw))]++; }
  const td = tbins.map(c => c / (N * tw)), kmt = th => kmc(R8 * Math.cos(th)) * R8 * Math.sin(th);
  const ymt = Math.max(...td, ...Array.from({length: 50}, (_, i) => kmt(Math.PI * (i + 0.5) / 50))) * 1.15;
  const g = frame(Wt, H, m, [0, Math.PI], [0, ymt], {xt: [0, Math.PI / 4, Math.PI / 2, 3 * Math.PI / 4, Math.PI], xfmt: v => ['0', 'π/4', 'π/2', '3π/4', 'π'][Math.round(v / (Math.PI / 4))], xlab: 'θ'});
  let t = `<svg viewBox="0 0 ${Wt} ${H}">` + g.s;
  tbins.forEach((c, k) => { const x0 = g.sx(k * tw) + 1, x1 = g.sx((k + 1) * tw) - 1, y = g.sy(td[k]);
    t += `<rect data-tip="${esc(`θ ∈ [${(k * 180 / nt).toFixed(0)}°, ${((k + 1) * 180 / nt).toFixed(0)}°): ${c} eigenvalues`)}" x="${x0}" y="${y}" width="${Math.max(1, x1 - x0)}" height="${g.sy(0) - y}" rx="2" style="fill:var(--even);opacity:.75"/>`; });
  const tp = []; for (let i = 0; i <= 200; i++){ const th = Math.PI * i / 200; tp.push([th, kmt(th)]); }
  t += `<path d="${path(tp, g.sx, g.sy)}" style="fill:none;stroke:var(--ink);stroke-width:2"/>`;
  tb.innerHTML = t + '</svg>';
}

// ---------- window side ----------
let PP = 5;
function renderWindow(){
  const p = PP, rp = 2 * Math.sqrt(p), ph = p + 1, ylo = -ph * 1.08, yhi = ph * 1.12;
  const b1 = $('wline'), W = Math.max(280, b1.clientWidth), H = 220, m = {l: 40, r: 12, t: 10, b: 30};
  const f = frame(W, H, m, [0, 20], [ylo, yhi], {xlab: 'τ'});
  let s = `<svg viewBox="0 0 ${W} ${H}" class="xh-host">` + f.s;
  s += `<rect x="${m.l}" y="${f.sy(rp)}" width="${W - m.l - m.r}" height="${f.sy(-rp) - f.sy(rp)}" style="fill:var(--band)"/>`;
  s += `<line x1="${m.l}" x2="${W - m.r}" y1="${f.sy(ph)}" y2="${f.sy(ph)}" style="stroke:var(--ink);stroke-dasharray:4 3"/><text x="${W - m.r - 4}" y="${f.sy(ph) - 5}" text-anchor="end" class="lbl muted" style="font-size:10.5px">p + 1 = ${ph} (photon)</text>`;
  s += `<text x="${W - m.r - 4}" y="${f.sy(-rp) - 5}" text-anchor="end" class="lbl muted" style="font-size:10.5px">band ±2√p = ±${rp.toFixed(3)}</text>`;
  const pts = []; for (let i = 0; i <= 600; i++){ const t = 20 * i / 600; pts.push([t, rp * Math.cos(t * Math.log(p))]); }
  s += `<path d="${path(pts, f.sx, f.sy)}" style="fill:none;stroke:var(--even);stroke-width:2"/>`;
  b1.innerHTML = s + '</svg>';
  const b2 = $('wreal'), g = frame(W, H, m, [0, 1], [ylo, yhi], {xt: [0, 0.25, 0.5, 0.75, 1], xfmt: v => v === 0.5 ? '½' : String(v), xlab: 'σ'});
  let t = `<svg viewBox="0 0 ${W} ${H}">` + g.s;
  t += `<rect x="${m.l}" y="${g.sy(rp)}" width="${W - m.l - m.r}" height="${g.sy(-rp) - g.sy(rp)}" style="fill:var(--band)"/>`;
  t += `<line x1="${m.l}" x2="${W - m.r}" y1="${g.sy(ph)}" y2="${g.sy(ph)}" style="stroke:var(--ink);stroke-dasharray:4 3"/>`;
  const rpts = []; for (let i = 0; i <= 200; i++){ const sg = i / 200; rpts.push([sg, Math.pow(p, sg) + Math.pow(p, 1 - sg)]); }
  t += `<path d="${path(rpts, g.sx, g.sy)}" style="fill:none;stroke:var(--ink);stroke-width:2"/>`;
  for (const [sg, lab] of [[0, 's = 0'], [0.5, 's = ½: 2√p'], [1, 's = 1: p + 1']]){ const v = Math.pow(p, sg) + Math.pow(p, 1 - sg);
    t += `<circle data-tip="${esc(lab + ' = ' + v.toFixed(4))}" cx="${g.sx(sg)}" cy="${g.sy(v)}" r="5" style="fill:${sg === 0.5 ? 'var(--even)' : 'var(--ink)'};stroke:var(--panel);stroke-width:2"/>`;
    t += `<text x="${g.sx(sg) + (sg === 1 ? -6 : 6)}" y="${g.sy(v) + (sg === 0.5 ? 18 : -8)}" text-anchor="${sg === 1 ? 'end' : 'start'}" class="lbl muted" style="font-size:10.5px">${lab}</text>`; }
  b2.innerHTML = t + '</svg>';
}
$('pp').innerHTML = [2, 3, 5, 7, 11, 13, 17, 19, 23].map(p => `<option value="${p}"${p === PP ? ' selected' : ''}>${p}${p === 2 ? ' (the Brandt data: 3 against 2.83)' : ''}</option>`).join('');
$('pp').addEventListener('change', e => { PP = +e.target.value; renderWindow(); });

// ---------- dictionary and text ----------
function renderText(){
  const qs = SPEC.map(s => s.L.q), nCurves = SPEC.reduce((a, s) => a + s.L.n, 0);
  $('lede').innerHTML = `T₂ acting on functions on the supersingular elliptic curves mod q, for the ${SPEC.length} prime levels q = ${qs[0]} … ${qs[qs.length - 1]}
    in <span class="mono">${esc(D.src)}</span> (${nCurves} curves in all). At every level one eigenvalue is p + 1 = 3, the photon, outside the band.
    Every other eigenvalue, the cusp, lies in |λ| ≤ 2√2: here the largest is ${maxCusp.toFixed(4)} against 2√2 = ${R8.toFixed(4)}.
    Being inside the band is the graph's Riemann hypothesis; the same inside/outside split is what the proof's window side has to show.
    Lean: ${ref('RH.FillM8.tower_levels')} gives every level its integer checks and an exact Ramanujan certificate.`;
  const rows = [
    ['T<sub>p</sub> eigenvalue', 'p + 1 = σ₁(p)', '|λ| ≤ 2√p', [['RH.BrandtTower.T_photon', 'photon eigenvalue ℓ + 1'], ['Thermo47.sigma_prime', 'σ₁(ℓ) = ℓ + 1']], [['RH.FillM8.BrandtCert.ramanujan_abs', '|λ| ≤ 2√2 at p = 2'], ['RH.BrandtTower.cusp_bound_all', '‖T_n‖ ≤ d(n)√n off the photon']]],
    ['inside or outside the band', '(p + 1)²/p &gt; 4', 'λ²/p &lt; 4', [['RH.HornWick.Cusp.photon_hyperbolic', '4 &lt; (ℓ + 1)²/ℓ']], [['RH.HornWick.Cusp.lt_edge_iff', 't²/d &lt; 4 ⟺ |t| &lt; 2√d']]],
    ['Ihara / Satake roots u = p<sup>−s</sup>', 'u = 1, 1/p: s = 0, 1', '|u| = p<sup>−½</sup>: Re s = ½', [['RH.Thesis.GraphCasimir.photon_eigenvalue', 'Ihara eigenvalue q + 1 at 0']], [['RH.FillM8.BrandtCert.ihara_rh', '‖u‖² = ½ at p = 2'], ['RH.Thesis.Ramanujan167.ihara_root_on_circle', 'λ² ≤ 8 ⇒ normSq u = ½']]],
    ['L-function', 'Σ σ₁(n) n<sup>−s</sup> = ζ(s) ζ(s − 1)', 'L(f, s) of a cusp form', [['RH.Thesis.SigmaLocalization.sigma_localization', 'for Re s &gt; 2']], []],
    ['window side, Hecke at p', 'M₀(heckeW p g) = (p + 1) M₀(g)', 'ĝ ↦ 2√p cos(τ log p) ĝ on the line', [['RH.NaturalHodge.poleMoment_heckeW', 'the pole moment']], [['RH.NaturalOfMeasure.cosTransform_heckeW', 'the transform'], ['RH.WalkAngle.tree_on_line', 'q<sup>s</sup> + q<sup>1−s</sup> on the line']]],
  ];
  const cell = (txt, refs) => `<td class="m">${txt}${refs.map(([n, l]) => `<span class="ln">${l}: ${ref(n)}</span>`).join('')}</td>`;
  $('dict').innerHTML = `<thead><tr><th></th><th>photon (Eisenstein)</th><th>cusp</th></tr></thead><tbody>${rows.map(([k, a, b, ra, rb]) => `<tr><th style="color:var(--ink)">${k}</th>${cell(a, ra)}${cell(b, rb)}</tr>`).join('')}</tbody>`;
  $('foot').innerHTML = `Generated by <span class="mono">scripts/cuspview.py</span> from <span class="mono">${esc(D.src)}</span> (integer data, re-checked by the generator) and
    <span class="mono">dag/routes.jsonl</span> (every status). Eigenvalues, eigenvectors, graph layout and roots are float64 in this browser: pictures of the data, not receipts and not statuses.
    The Lean checks certify the integers (row sums, masses, symmetry, the LDLᵀ Ramanujan certificate); that they are Sage's Brandt modules is Sage's word, not a Lean proof.`;
}

renderText();
setLevel(SPEC.some(s => s.L.q === 167) ? 167 : SPEC[SPEC.length - 1].L.q);
renderLaw(); renderWindow();
renderTrFacts();
let rz = 0; const onRZ = () => { clearTimeout(rz); rz = setTimeout(() => { renderStrip(); renderGraph(); renderIhara(); renderTrace(); renderLaw(); renderWindow(); }, 120); }; addEventListener('resize', onRZ); if (window.ResizeObserver) new ResizeObserver(onRZ).observe(document.querySelector('main'));

// the header: its height for anchors and sticky parts (--hdr); the Pages menu closes on a click elsewhere or on a link
{ const hd = document.querySelector('header'), setHdr = () => document.documentElement.style.setProperty('--hdr', hd.offsetHeight + 'px'); setHdr(); addEventListener('resize', setHdr);
  const dt = hd.querySelector('details'); if (dt){ document.addEventListener('click', e => { if (dt.open && !dt.contains(e.target)) dt.open = false; }); dt.querySelectorAll('nav a').forEach(a => a.addEventListener('click', () => { dt.open = false; })); } }
</script>
</body>
</html>
'''

if __name__ == '__main__':
    main()
