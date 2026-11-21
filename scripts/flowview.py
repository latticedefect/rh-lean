#!/usr/bin/env python3
"""scripts/flowview.py — write dag/viewer/flow.html: the Kerr flip acting on the rung, on ζ and on the primes, and the (2,3,n)
triangle ladder.

The flip w ↦ D/2 − w of a rung (RH.FoldOrbits.rungRefl, the Kerr horizon swap of the intake kerr_complex_time) is drawn on the
strip with ζ's zeros (computed in the browser from Hardy's Z), and on each prime's Satake pair: the photon part of a weight-D/2
theta function has the pair p^{±(D/2 − 1)/2}, the cusp forms Δ (D = 24) and ΔE₄ (D = 32) have pairs on the unit circle (from τ(n),
computed exactly). The (2,3,n) triangles are tiled in the Poincaré disk by reflections, with the sealed kernels of
RH.TriangleFamily. Pictures of the definitions, not receipts and not statuses. Every status shown comes from dag/routes.jsonl.
No library: HTML, CSS and JS inline. Run from the repo root with /usr/bin/python3 (standard library only)."""
import json, os, re

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
P = lambda *a: os.path.join(ROOT, *a)
CARTAN = P('.lake', 'packages', 'mathlib', 'Mathlib', 'LinearAlgebra', 'Matrix', 'Cartan.lean')

NAMED = [
    'RH.FoldOrbits.re_rungRefl', 'RH.FoldOrbits.rungRefl_fixed_iff', 'RH.FoldOrbits.rungM_rungRefl', 'RH.FoldOrbits.rungM_copy_zero',
    'RH.FoldOrbits.rungM_eq_spin', 'RH.FoldOrbits.eis_dirichlet', 'RH.FoldOrbits.levelOne_funcEq', 'RH.FoldOrbits.discriminant_funcEq',
    'RH.Counting.C.hardy_real', 'RH.TriangleFamily.klein_riemann_hurwitz', 'RH.TriangleFamily.bolza_riemann_hurwitz',
    'RH.TriangleFamily.isHyperbolic_klein', 'RH.TriangleFamily.triKernel_sub_pslKernel', 'RH.TriangleFamily.triangle_geometric_limit',
    'ellipticKernel_limit', 'RH.GoldenDigamma.ellipticKernel_three', 'RH.HornWick.Wick.flipKernel_eq_ell2', 'RH.E8Hodge.e8_roots_card',
    'RH.Thesis.RicciBrandt167.ricci_flow_gap_167', 'RH.Thesis.RicciBrandt167.ricci_flow_tendsto_167', 'RH.Thesis.RicciBrandt167.M167R_quad_lower',
    'RH.Thesis.RicciBrandt167.ricci_gap_eigen', 'RH.Thesis.RicciBrandt167.concrete_ramanujan_eigen', 'RH.Thesis.RicciBrandt167.ricci_fixed_space_167',
    'RH.PrimePath.neg_logDeriv_rungM', 'RH.PrimePath.copies_mirror', 'RH.PrimePath.copies_merge_iff', 'RH.PrimePath.second_copy_not_summable',
    'RH.PrimePath.photonEigen_four', 'RH.PrimePath.photonEigen_two', 'RH.PrimePath.two_sqrt_le_photonEigen',
    'RH.Thesis.RicciBrandt167.brandt167_annihilated', 'RH.Thesis.RicciBrandt167.brandt167_eq_framework', 'RH.WalkAngle.magic_angle', 'RH.WalkAngle.gap_eq_angle',
]
REC = 'compute/receipts/2026-10-31_ricci_levels'


def lean_matrix(path, name):
    src = open(P(path), encoding='utf-8').read()
    m = re.search(r'def ' + name + r' : Matrix \(Fin 15\) \(Fin 15\) ℤ := !!\[(.*?)\]', src, re.S)
    rows = [[int(x) for x in r.split(',')] for r in m.group(1).split(';')]
    assert len(rows) == 15 and all(len(r) == 15 for r in rows)
    return rows


def lean_vector(path, name):
    src = open(P(path), encoding='utf-8').read()
    m = re.search(r'def ' + name + r' : Fin 15 → ℤ :=\s*!\[(.*?)\]', src, re.S)
    v = [int(x) for x in m.group(1).split(',')]
    assert len(v) == 15
    return v


def main():
    with open(P('dag', 'routes.jsonl'), encoding='utf-8') as f:
        R = {r['name']: r for r in (json.loads(l) for l in f if l.strip())}
    nodes = {n: (None if n not in R else {'o': R[n]['open'], 'd': R[n]['door'], 'e': R[n]['equiv'], 'l': R[n]['live'],
                                          'ro': R[n]['reaches_open']}) for n in NAMED}
    missing = [n for n in NAMED if nodes[n] is None]
    src = open(CARTAN, encoding='utf-8').read()
    m = re.search(r'def E₈ : Matrix \(Fin 8\) \(Fin 8\) ℤ :=\s*!!\[(.*?)\]', src, re.S)
    E8 = [[int(x) for x in r.split(',')] for r in m.group(1).split(';')]
    # the arms of E8's Dynkin diagram, from the Cartan matrix: the branch node and the lengths of the three legs (nodes, branch included)
    adj = {i: [j for j in range(8) if j != i and E8[i][j] == -1] for i in range(8)}
    branch = [i for i in range(8) if len(adj[i]) == 3]
    assert len(branch) == 1
    arms = []
    for start in adj[branch[0]]:
        prev, cur, n = branch[0], start, 1
        while True:
            n += 1
            nxt = [j for j in adj[cur] if j != prev]
            if not nxt: break
            prev, cur = cur, nxt[0]
        arms.append(n)
    arms.sort()
    assert arms == [2, 3, 5], arms
    B = lean_matrix('Definitions/Def_RH_Thesis_Ramanujan167.lean', 'brandt167')
    w = lean_vector('Definitions/Def_RH_Thesis_BrandtData_Eichler.lean', 'eichlerWeights')
    mass = lean_vector('Definitions/Def_RH_Thesis_Ramanujan167.lean', 'mass167')
    assert all(sum(r) == 3 for r in B)                                         # 3-regular: the photon has eigenvalue 3
    assert all(mass[i] * w[i] == 6 for i in range(15))                         # Eichler weights = 6/mass
    assert all(B[i][j] * w[j] == B[j][i] * w[i] for i in range(15) for j in range(15))   # B·D symmetric, so M = 3D − BD is too
    lv = json.load(open(P(REC, 'data', 'levels.json'), encoding='utf-8'))['167']
    with open(P(REC, 'RESULTS.md'), encoding='utf-8') as f:
        verdict = re.search(r'^VERDICT:\s*(\w+)', f.read(), re.M).group(1)
    ricci = {'B': B, 'w': w, 'mass': mass, 'dead': lv['dead'], 'shed': lv['shed'], 'kappa': lv['kappa_init'], 'verdict': verdict, 'rec': REC}
    intake = {}                      # intake results named with the axiom line of their recorded `lake env lean` output
    for n_ in ('RH.KnotsPrimes.orbit_weight', 'RH.KnotsPrimes.orbit_two_windings', 'RH.KnotsPrimes.primeComb_eq_orbits'):
        stem = 'intake/raw/plans_2026-11-08/knots_primes/KnotsPrimes'
        with open(P(stem + '.out'), encoding='utf-8') as f:
            m_ = re.search(r"'" + re.escape(n_) + r"' depends on axioms: (\[[^\]]*\])", f.read())
        intake[n_] = {'f': stem + '.lean', 'ax': m_.group(1) if m_ else None}
    blob = json.dumps({'nodes': nodes, 'E8': E8, 'arms': arms, 'ricci': ricci, 'intake': intake}, ensure_ascii=False, separators=(',', ':')).replace('</', '<\\/')
    out = P('dag', 'viewer', 'flow.html')
    with open(out, 'w', encoding='utf-8') as f:
        f.write(TEMPLATE.replace('/*__DATA__*/', blob))
    print(f'flowview: {len(NAMED) - len(missing)} named statements found, missing: {missing or "none"}; E8 Dynkin arms {arms} (T_2,3,5); level-167 Brandt data checked (3-regular, w = 6/mass, BD symmetric), receipt {verdict}; '
          f'wrote dag/viewer/flow.html ({os.path.getsize(out) // 1024} KB)')


TEMPLATE = r'''<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Flip, flow, triangles</title>
<style>
:root{
  --bg:#f7f7f5; --panel:#ffffff; --ink:#1d1f23; --muted:#62666e; --line:#d9dad6; --soft:#eeeeea; --grid:#e6e6e2;
  --accent:#2a5bd7; --open:#c2410c; --open-bg:#fff1e8; --sealed:#2f7d4f; --sealed-bg:#ecf6ef;
  --door:#2a5bd7; --equiv:#7c3aed; --equiv-bg:#f3edff; --live:#b7791f; --live-bg:#fff7e3;
  --c1:#2a78d6; --c2:#e87ba4; --band:rgba(98,102,110,.12);
  --div-neg:#e34948; --div-mid:#f0efec; --div-pos:#2a78d6;
  --mono:ui-monospace,SFMono-Regular,Menlo,Consolas,"DejaVu Sans Mono",monospace;
  --sans:-apple-system,BlinkMacSystemFont,"Segoe UI",Inter,Roboto,Helvetica,Arial,sans-serif;
}
@media (prefers-color-scheme: dark){
  :root:not([data-theme="light"]){
    --bg:#15171a; --panel:#1d2024; --ink:#e6e7e9; --muted:#9aa0a8; --line:#33373d; --soft:#25282d; --grid:#2a2d32;
    --accent:#7aa2ff; --open:#ff9b6a; --open-bg:#3a2419; --sealed:#6fcf97; --sealed-bg:#1b2d22;
    --door:#7aa2ff; --equiv:#b794f6; --equiv-bg:#2a2140; --live:#f2c35b; --live-bg:#33290f;
    --c1:#3987e5; --c2:#d55181; --band:rgba(154,160,168,.14);
    --div-neg:#e66767; --div-mid:#383835; --div-pos:#3987e5;
  }
}
:root[data-theme="dark"]{
  --bg:#15171a; --panel:#1d2024; --ink:#e6e7e9; --muted:#9aa0a8; --line:#33373d; --soft:#25282d; --grid:#2a2d32;
  --accent:#7aa2ff; --open:#ff9b6a; --open-bg:#3a2419; --sealed:#6fcf97; --sealed-bg:#1b2d22;
  --door:#7aa2ff; --equiv:#b794f6; --equiv-bg:#2a2140; --live:#f2c35b; --live-bg:#33290f;
  --c1:#3987e5; --c2:#d55181; --band:rgba(154,160,168,.14);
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
section{margin:0 0 48px}
h2{font-size:21px;margin:0 0 4px;font-weight:650;letter-spacing:-.01em}
.lede{color:var(--muted);margin:0 0 14px;max-width:880px}
.mono,code{font-family:var(--mono);font-size:12.5px}
.badge{display:inline-block;font-size:11.5px;font-weight:600;padding:1px 7px;border-radius:999px;margin:0 4px 0 0;border:1px solid transparent;vertical-align:1px;white-space:nowrap;font-family:var(--sans)}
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
@media (max-width:860px){.grid2{grid-template-columns:1fr}}
.ax text{fill:var(--muted);font-size:11px;font-family:var(--sans)}
.ax line{stroke:var(--grid);stroke-width:1}
.zero{stroke:var(--muted);stroke-width:1}
.lbl{fill:var(--ink);font-size:11.5px;font-family:var(--sans)}
.lbl.muted{fill:var(--muted)}
.halo{paint-order:stroke;stroke:var(--panel);stroke-width:3px}
.controls{display:flex;flex-wrap:wrap;gap:12px 28px;align-items:center;margin:0 0 10px}
.ctl{display:flex;flex-direction:column;gap:2px;min-width:200px;flex:1}
.ctl label{font-size:13px;color:var(--muted)}
.ctl label b{color:var(--ink);font-variant-numeric:tabular-nums;font-family:var(--mono);font-size:13px}
.ctl input[type=range]{width:100%;accent-color:var(--ink)}
.seg{display:inline-flex;border:1px solid var(--line);border-radius:8px;overflow:hidden;flex-wrap:wrap}
.seg button{font:inherit;font-size:13px;padding:5px 11px;border:0;background:var(--panel);color:var(--ink);cursor:pointer}
.seg button+button{border-left:1px solid var(--line)}
.seg button.on{background:var(--ink);color:var(--panel)}
.btn{font:inherit;font-size:13px;padding:6px 16px;border:1px solid var(--line);border-radius:8px;background:var(--panel);color:var(--ink);cursor:pointer}
.btn:hover{background:var(--soft)}
.btn.on{background:var(--ink);color:var(--panel);border-color:var(--ink)}
.note{font-size:12.5px;color:var(--muted);margin:8px 0 0}
.legend{display:flex;flex-wrap:wrap;gap:6px 16px;color:var(--muted);font-size:13px;margin:8px 0 0;align-items:center}
.sw{display:inline-block;width:18px;height:3px;border-radius:2px;vertical-align:3px;margin-right:6px}
.dot{display:inline-block;width:9px;height:9px;border-radius:50%;vertical-align:0;margin-right:6px}
.chip{display:inline-block;width:14px;height:14px;border-radius:3px;vertical-align:-2px;margin-right:6px}
.facts div{margin:5px 0;font-size:14px}
.stats{display:grid;grid-template-columns:repeat(auto-fit,minmax(150px,1fr));gap:10px}
.stat{background:var(--panel);border:1px solid var(--line);border-radius:10px;padding:8px 14px;min-width:0}
.stat b{display:block;font-size:19px;font-weight:650;font-variant-numeric:tabular-nums;font-family:var(--mono)}
.stat span{color:var(--muted);font-size:12.5px}
.cvwrap{position:relative}
canvas.pc{display:block;width:100%;border-radius:8px}
#tip{position:fixed;z-index:20;pointer-events:none;background:var(--panel);color:var(--ink);border:1px solid var(--line);border-radius:8px;padding:8px 10px;font-size:13px;max-width:360px;box-shadow:0 4px 18px rgba(0,0,0,.14);display:none}
footer{color:var(--muted);font-size:12.5px;border-top:1px solid var(--line);padding-top:12px}
</style>
</head>
<body>
<header>
  <h1>Flip, flow, triangles</h1>
  <nav class="sec"><a href="#flip-s">The flip on ζ and the primes</a><a href="#orb-s">Prime orbits</a><a href="#ricci-s">Ricci flow</a><a href="#tri-s">(2,3,n) triangles</a></nav>
  <details><summary>Pages ▾</summary><nav><a href="math.html">RH as mathematics</a><a href="routes.html">Routes</a><a href="zeros.html">Zeros</a><a href="cusp.html">Photon and cusp</a><a href="holes.html">Holes</a><a href="brandt.html">Brandt joins</a><a href="geometry.html">Geometry</a><a href="kerr.html">Kerr</a><a href="new.html">New in Lean</a><a href="results.html">New results</a><a href="loops.html">Loops</a><a href="orbits.html">Orbits</a><a href="step.html">Step</a><a href="levels.html">Levels</a><a href="unfold.html">Unfold</a><a href="codes.html">Codes</a><a href="index.html#/live">Statement graph →</a></nav></details>
</header>
<main>

<section id="flip-s">
  <h2>The Kerr flip acting on the rung, on ζ and on the primes</h2>
  <p class="lede">The flip that swaps the two horizons of rung D is the mirror w ↦ D/2 − w in the line Re w = D/4, the corner. On the strip it carries
  each zero of ζ on the inner line ½ to its copy on the outer line (D − 1)/2. On the primes it acts one prime at a time: the photon part of a weight-D/2
  theta function gives each prime p a pair of Satake numbers p<sup>±(D/2 − 1)/2</sup>, one inside the unit circle and one outside, and the flip swaps them,
  α ↦ 1/α. Their log-ratio is D/2 − 1, the horizon gap r₊ − r₋. A cusp form's pair lies on the unit circle itself, and the flip only swaps it with its
  conjugate: those primes sit on the corner.</p>
  <div class="card facts" id="flip-facts" style="margin-bottom:14px"></div>
  <div class="card" style="margin-bottom:14px"><div class="controls" style="margin:0">
    <div class="ctl"><label for="fd">rung D = <b id="fdv"></b></label><input id="fd" type="range" min="2" max="32" step="0.01" value="24"></div>
    <div class="ctl"><label for="fp">primes: the first <b id="fpv"></b>, up to p = <b id="fpmax"></b></label><input id="fp" type="range" min="3" max="109" step="1" value="12"></div>
    <div><span class="seg" id="fseg"></span></div>
    <button class="btn" id="fplay" type="button">Flip</button><button class="btn" id="floop" type="button">Keep flipping</button>
  </div></div>
  <div class="grid2">
    <div class="chart"><h4>The strip of rung D and its mirror</h4><div class="cap" id="strip-cap"></div><div id="c-strip"></div>
      <div class="legend"><span><span class="dot" style="background:var(--c1)"></span>ζ's zeros on ½</span><span><span class="dot" style="background:var(--panel);box-shadow:inset 0 0 0 1.5px var(--c1)"></span>their copies on (D − 1)/2</span><span><span class="sw" style="background:repeating-linear-gradient(90deg,var(--c2) 0 5px,transparent 5px 8px)"></span>the corner D/4, the mirror</span><span>▲ ζ's trivial zeros carried in, on the real axis</span></div></div>
    <div class="chart"><h4>Each prime's Satake pair, and the flip α ↦ 1/α</h4><div class="cap" id="sat-cap"></div><div id="c-sat"></div>
      <div class="legend"><span><span class="dot" style="background:var(--c1)"></span>photon part: p<sup>±(D/2 − 1)/2</sup>, at radius on a log scale</span><span><span class="dot" style="background:var(--c2)"></span>cusp form (Leech's Δ, dimension 32's ΔE₄): on the unit circle</span><span>circle: |α| = 1</span></div>
      <div id="st-wrap" style="margin-top:10px"><h4 style="margin:0;font-size:13.5px">The cusp angles θ<sub>p</sub> as the primes increase</h4><div class="cap" id="st-cap"></div><div id="c-st"></div></div></div>
  </div>
  <div class="stats" id="flip-stats" style="margin-top:14px"></div>
  <p class="note" id="flip-note"></p>
</section>

<section id="orb-s">
  <h2>The Kerr involution on the prime orbits</h2>
  <p class="lede">Each prime p is a closed orbit of length log p, and its m-th winding carries the weight log p · p<sup>−m/2</sup> in the Weil form
  (the intake's <span class="mono">orbit_weight</span>; the windings ±m weigh the same, which is the 2 in −2·primeComb). On rung D the prime sum
  splits into two copies, −M<sub>D</sub>′/M<sub>D</sub> = L(Λ, w) + L(Λ, w − D/2 + 1), so on the corner line the m-th winding of p carries the pair
  log p · p<sup>−mD/4</sup> and log p · p<sup>−m(1 − D/4)</sup>. Their exponents average to ½, so on a log scale the pair sits symmetrically about the
  orbit weight, and the Kerr involution w ↦ D/2 − w reflects one onto the other through it. At D = 2 both copies sit on the orbit weight; as D
  grows they spread, and the second copy's prime sum never converges.</p>
  <div class="card facts" id="orb-facts" style="margin-bottom:14px"></div>
  <div class="card" style="margin-bottom:14px"><div class="controls" style="margin:0">
    <div class="ctl"><label for="orbd">rung D = <b id="orbdv"></b></label><input id="orbd" type="range" min="2" max="8" step="0.05" value="4"></div>
    <div class="ctl"><label for="orbm">winding m = <b id="orbmv"></b></label><input id="orbm" type="range" min="1" max="3" step="1" value="1"></div>
    <button class="btn" id="orbflip" type="button">Flip w ↦ D/2 − w</button><button class="btn" id="orbloop" type="button">Keep flipping</button>
  </div></div>
  <div class="chart"><h4>Each prime's two copies, and the orbit weight they mirror about</h4><div class="cap">log scale; ◆ the orbit weight log p · p<sup>−m/2</sup>; ● the copy at exponent mD/4; ○ the copy at exponent m(1 − D/4)</div><div id="c-orb"></div></div>
  <p class="note" id="orb-note"></p>
</section>

<section id="ricci-s">
  <h2>How the Ricci flow acts</h2>
  <p class="lede">The repo's sealed Ricci flow lives on the level-167 Brandt graph: 15 vertices, each joined to three others, the 3-regular graph whose photon is the
  eigenvalue 3. One step is x ↦ x − dt·Mx with M = 3D − BD, B the Brandt matrix and D the Eichler weights. M is symmetric, its kernel is the photon direction 1/w, and on
  everything orthogonal to it M is at least 3 − 2√2. So the flow drains every cusp mode, whatever you start from, and leaves only the photon. The rate 3 − 2√2 = (√2 − 1)²
  is the Ramanujan gap of a 3-regular graph, the same number as the magic angle's gap. Click a vertex to start the flow there.</p>
  <div class="card facts" id="ricci-facts" style="margin-bottom:14px"></div>
  <div class="card" style="margin-bottom:14px"><div class="controls" style="margin:0">
    <div><span style="font-size:13px;color:var(--muted);margin-right:8px">start</span><span class="seg" id="rstart"><button type="button" data-s="vertex" class="on">one vertex</button><button type="button" data-s="random">random</button><button type="button" data-s="slow">slowest mode</button></span></div>
    <div class="ctl"><label for="rdt">step dt = <b id="rdtv"></b> (Lean allows dt ≤ 1/18)</label><input id="rdt" type="range" min="0.005" max="0.0555" step="0.0005" value="0.05"></div>
    <button class="btn" id="rplay" type="button">Run the flow</button><button class="btn" id="rreset" type="button">Reset</button>
    <label style="font-size:13px;color:var(--muted)"><input type="checkbox" id="rthesis"> show the thesis edge flow (receipt, not Lean)</label>
  </div></div>
  <div class="grid2">
    <div class="chart"><h4>The level-167 Brandt graph, coloured by x − (photon part)</h4><div class="cap" id="rg-cap"></div><div id="c-rgraph"></div>
      <div class="legend"><span>blue above, red below the photon level; fading to grey as the flow drains it</span><span>node size: Eichler weight</span><span id="rthesis-leg"></span></div></div>
    <div><div class="chart"><h4>Distance from the photon, against the step N</h4><div class="cap">log₁₀ ‖x<sub>N</sub> − c·photon‖ / ‖x₀‖; dashed: the sealed bound (1 − dt(3 − 2√2))<sup>N</sup>; dotted: the actual slowest rate</div><div id="c-rdecay"></div></div>
      <div class="chart" style="margin-top:14px"><h4>The spectrum of M</h4><div class="cap">one eigenvalue 0 (the photon); every other is at least 3 − 2√2 (dashed)</div><div id="c-rspec"></div></div></div>
  </div>
  <div class="stats" id="ricci-stats" style="margin-top:14px"></div>
  <p class="note" id="ricci-note"></p>
</section>

<section id="tri-s">
  <h2>The (2,3,n) triangles</h2>
  <p class="lede">The triangle with angles π/2, π/3, π/n tiles the sphere for n ≤ 5, the plane for n = 6, and the hyperbolic plane for n ≥ 7; at n = ∞ one corner
  goes off to infinity and the tiling is the modular one of PSL₂(ℤ), with a cusp. Below, the hyperbolic tilings in the Poincaré disk, made by reflecting one
  triangle in its sides. The repo carries this ladder through its kernels: each n has an elliptic kernel, and as n → ∞ it tends, after subtracting log n/π, to the
  middle kernel −(Re ψ(½ + ir) + log 2π)/π, the contKernel of the Wick split. E8 sits at n = 5: its Dynkin diagram is the T-shape with arms 2, 3, 5.</p>
  <div class="card facts" id="tri-facts" style="margin-bottom:14px"></div>
  <div class="card" style="margin-bottom:14px"><div class="controls" style="margin:0">
    <div><span style="font-size:13px;color:var(--muted);margin-right:8px">n</span><span class="seg" id="nseg"></span></div>
  </div></div>
  <div class="grid2">
    <div class="chart"><h4 id="tile-h"></h4><div class="cap" id="tile-cap"></div><div class="cvwrap" id="w-tile"><canvas class="pc" id="c-tile"></canvas></div>
      <div class="legend"><span><span class="chip" style="background:var(--c1);opacity:.35"></span><span class="chip" style="background:var(--panel);box-shadow:inset 0 0 0 1px var(--line)"></span>the two orientations of the triangle</span><span>outlined: the fundamental triangle</span></div></div>
    <div>
      <div class="chart"><h4>The elliptic kernel of order n, minus log n/π, and its limit</h4><div class="cap">ellipticKernel n r − log n/π against r, for n = 2, 3, 5, 7, 12, 30, 100; dashed: the limit −(Re ψ(½ + ir) + log 2π)/π</div><div id="c-ker"></div></div>
      <div class="chart" style="margin-top:14px"><h4>E8's Dynkin diagram is T<sub>2,3,5</sub></h4><div class="cap">read from Mathlib's E₈ Cartan matrix: three arms of 2, 3 and 5 nodes, counting the branch node</div><div id="c-dyn"></div></div>
    </div>
  </div>
  <div class="stats" id="tri-stats" style="margin-top:14px"></div>
  <p class="note" id="tri-note"></p>
</section>

<footer>Generated by <span class="mono">scripts/flowview.py</span>; statuses from <span class="mono">dag/routes.jsonl</span>. ζ's zeros by sign changes of Hardy's Z (Euler–Maclaurin);
τ(n) by the exact recurrence (n − 1)τ(n) = −24Σσ₁(m)τ(n − m); the tilings by reflecting one hyperbolic triangle in its sides; all in this browser: pictures of the
definitions, not receipts and not statuses.</footer>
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
const tip = $('tip');
function showTip(html, ev){ tip.innerHTML = html; tip.style.display = 'block'; const pad = 14, r = tip.getBoundingClientRect();
  let L = ev.clientX + pad, T = ev.clientY + pad; if (L + r.width > innerWidth - 8) L = ev.clientX - r.width - pad; if (T + r.height > innerHeight - 8) T = ev.clientY - r.height - pad;
  tip.style.left = Math.max(8, L) + 'px'; tip.style.top = Math.max(8, T) + 'px'; }
function hideTip(){ tip.style.display = 'none'; }
document.addEventListener('pointermove', ev => { const el = ev.target.closest && ev.target.closest('[data-tip]'); if (el) showTip(el.getAttribute('data-tip'), ev); else hideTip(); });
const sup = s => String(s).replace(/-/g, '−');
const css = v => getComputedStyle(document.documentElement).getPropertyValue(v).trim();
function niceTicks(lo, hi, n){ const span = hi - lo || 1, s0 = span / n, p = Math.pow(10, Math.floor(Math.log10(s0))), e = s0 / p;
  const st = (e >= 5 ? 10 : e >= 2 ? 5 : e >= 1 ? 2 : 1) * p, out = []; for (let v = Math.ceil(lo / st) * st; v <= hi + 1e-12; v += st) out.push(+v.toPrecision(12)); return out; }
const fmtT = v => Math.abs(v) >= 1e4 || (Math.abs(v) < 1e-2 && v !== 0) ? v.toExponential(0) : +v.toPrecision(3) + '';
function frame(W, H, m, x, y, opt){ opt = opt || {};
  const sx = v => m.l + (v - x[0]) / (x[1] - x[0]) * (W - m.l - m.r), sy = v => m.t + (1 - (v - y[0]) / (y[1] - y[0])) * (H - m.t - m.b);
  let s = '<g class="ax">';
  for (const v of (opt.yt || niceTicks(y[0], y[1], opt.ny || 4))){ const Y = sy(v); s += `<line x1="${m.l}" x2="${W - m.r}" y1="${Y}" y2="${Y}"/><text x="${m.l - 6}" y="${Y + 3.5}" text-anchor="end">${sup(fmtT(v))}</text>`; }
  for (const v of (opt.xt || niceTicks(x[0], x[1], Math.max(3, Math.floor(W / 80))))){ const X = sx(v); s += `<text x="${X}" y="${H - m.b + 16}" text-anchor="middle">${opt.xfmt ? opt.xfmt(v) : sup(fmtT(v))}</text>`; }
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

// ---------- Γ, ψ, ζ ----------
const LNPI = Math.log(Math.PI), TAU = 2 * Math.PI;
function lgam(x, y){ let sr = 0, si = 0; while (x < 10){ sr += 0.5 * Math.log(x * x + y * y); si += Math.atan2(y, x); x += 1; }
  const lr = 0.5 * Math.log(x * x + y * y), li = Math.atan2(y, x); let re = (x - 0.5) * lr - y * li - x + 0.5 * Math.log(TAU), im = (x - 0.5) * li + y * lr - y;
  const d = x * x + y * y, ir = x / d, ii = -y / d, z2r = ir * ir - ii * ii, z2i = 2 * ir * ii;
  let pr = ir, pi = ii; for (const c of [1/12, -1/360, 1/1260, -1/1680, 1/1188, -691/360360, 1/156]){ re += c * pr; im += c * pi; const nr = pr * z2r - pi * z2i; pi = pr * z2i + pi * z2r; pr = nr; }
  return [re - sr, im - si]; }
function digammaRe(x, y){ let acc = 0; while (x < 12){ acc -= x / (x * x + y * y); x += 1; }
  const r2 = x * x + y * y, ix = x / r2, iy = -y / r2; let re = 0.5 * Math.log(r2) - 0.5 * ix;
  const w2r = ix * ix - iy * iy, w2i = 2 * ix * iy, C = [1/12, -1/120, 1/252, -1/240, 1/132, -691/32760, 1/12];
  let pr = w2r, pi = w2i; for (const c of C){ re -= c * pr; const nr = pr * w2r - pi * w2i; pi = pr * w2i + pi * w2r; pr = nr; } return re + acc; }
const BERN = [1/6, -1/30, 1/42, -1/30, 5/66, -691/2730, 7/6, -3617/510, 43867/798, -174611/330, 854513/138, -236364091/2730];
const FACT = [1]; for (let i = 1; i <= 30; i++) FACT[i] = FACT[i - 1] * i;
const BF = BERN.map((b, k) => b / FACT[2 * k + 2]);
function zetaHalf(t){ const sr = 0.5, si = t, N = Math.floor(t / Math.PI) + 12; let re = 0, im = 0;
  for (let n = 1; n < N; n++){ const l = Math.log(n), m = 1 / Math.sqrt(n); re += m * Math.cos(t * l); im -= m * Math.sin(t * l); }
  const lN = Math.log(N), mN = 1 / Math.sqrt(N), Nsr = mN * Math.cos(t * lN), Nsi = -mN * Math.sin(t * lN);
  const ar = N * Nsr, ai = N * Nsi, dr = -0.5, di = t, dd = dr * dr + di * di;
  re += (ar * dr + ai * di) / dd; im += (ai * dr - ar * di) / dd; re += Nsr / 2; im += Nsi / 2;
  let pr = sr, pi = si, Tr = Nsr / N, Ti = Nsi / N;
  for (let k = 0; k < 12; k++){ re += BF[k] * (pr * Tr - pi * Ti); im += BF[k] * (pr * Ti + pi * Tr);
    for (const j of [2 * k + 1, 2 * k + 2]){ const qr = sr + j, nr = pr * qr - pi * si, ni = pr * si + pi * qr; pr = nr; pi = ni; }
    Tr /= N * N; Ti /= N * N; }
  return [re, im]; }
const Zh = t => { const [r, i] = zetaHalf(t), th = lgam(0.25, t / 2)[1] - t / 2 * LNPI; return Math.cos(th) * r - Math.sin(th) * i; };
const ZZ = []; { let t = 1, prev = Zh(t); while (t < 50){ const st = Math.min(0.05, 0.08 * TAU / Math.log(Math.max(t, 7) / TAU)), t2 = Math.min(50, t + st), z2 = Zh(t2);
  if (prev * z2 < 0){ let a = t, b = t2, fa = prev; for (let i = 0; i < 46; i++){ const m = (a + b) / 2, fm = Zh(m); if (fa * fm <= 0) b = m; else { a = m; fa = fm; } } ZZ.push((a + b) / 2); } t = t2; prev = z2; } }
// τ(n) exactly, and ΔE₄ = Σ a(n)qⁿ
const NT = 600, TAUB = [0n, 1n]; { const s1 = [0n]; for (let m = 1; m <= NT; m++){ let v = 0n; for (let k = 1; k <= m; k++) if (m % k === 0) v += BigInt(k); s1.push(v); }
  for (let n = 2; n <= NT; n++){ let acc = 0n; for (let m = 1; m < n; m++) acc += s1[m] * TAUB[n - m]; TAUB.push(-24n * acc / BigInt(n - 1)); } }
const TAUN = TAUB.map(Number), sig3 = n => { let s = 0; for (let k = 1; k <= n; k++) if (n % k === 0) s += k ** 3; return s; };
const E4B = [1n]; for (let m = 1; m <= NT; m++) E4B.push(240n * BigInt(sig3(m)));
const DE4B = [0n]; for (let n = 1; n <= NT; n++){ let v = 0n; for (let m = 0; m < n; m++) v += E4B[m] * TAUB[n - m]; DE4B.push(v); }
const DE4 = DE4B.map(Number);   // exact in BigInt; Number only for the angles
const PRIMES = []; for (let n = 2; n <= NT; n++){ let ok = true; for (let q = 2; q * q <= n; q++) if (n % q === 0){ ok = false; break; } if (ok) PRIMES.push(n); }
let FPN = 12; let PR = PRIMES.slice(0, FPN);
const latName = d => ({2: 'Z²', 4: 'Z⁴', 8: 'E8', 16: 'D16⁺', 24: 'Leech', 32: 'E8⁴, BW32'})[Math.round(d * 100) / 100] || null;

// ---------- the flip ----------
let FD = 24, FPLAY = 0, FPH = 0;  // FPH ∈ [0, 1]: how far the flip has turned
function renderFlipFacts(){
  $('flip-facts').innerHTML = `<div>${ref('RH.FoldOrbits.re_rungRefl')}: the mirror w ↦ D/2 − w sends Re w to D/2 − Re w; ${ref('RH.FoldOrbits.rungRefl_fixed_iff')}: it fixes exactly the corner line Re w = D/4;
      ${ref('RH.FoldOrbits.rungM_rungRefl')}: it turns ζ(w)ζ(w − D/2 + 1) into ζ(D/2 − w)ζ(1 − w); ${ref('RH.FoldOrbits.rungM_copy_zero')}: each zero of ζ appears on the inner line and again on the outer one.</div>
    <div>${ref('RH.FoldOrbits.rungM_eq_spin')} and ${ref('RH.FoldOrbits.eis_dirichlet')}: Σσ<sub>m</sub>(n)n<sup>−w</sup> = ζ(w)ζ(w − m), the photon part of the theta function, so its prime p contributes the two factors
      (1 − p<sup>−w</sup>)<sup>−1</sup>(1 − p<sup>m−w</sup>)<sup>−1</sup>, m = D/2 − 1; normalised by p<sup>m/2</sup> the pair is p<sup>±m/2</sup>. ${ref('RH.FoldOrbits.levelOne_funcEq')}: a level-one form's Λ(k − s) = i<sup>k</sup>Λ(s);
      ${ref('RH.FoldOrbits.discriminant_funcEq')}: Δ's mirror is s ↦ 12 − s. The Kerr reading (intake <span class="mono">kerr_complex_time</span>, not in the DAG): this mirror is the swap of the inner horizon ½ and the outer horizon (D − 1)/2.</div>`; }
function cuspStatus(Dd){ // level-one cusp forms of weight k = D/2 exist exactly for k = 12 and even k ≥ 16 (dim S_k = 0 for k < 12 and k = 14)
  const k = Dd / 2; if (Math.abs(k - Math.round(k)) > 1e-9 || Math.round(k) % 2) return 'no level-one theta function at this D (D/2 is not an even integer)';
  const kk = Math.round(k); if (kk < 12 || kk === 14) return `pure photon: there is no cusp form of weight ${kk} for SL₂(ℤ), so nothing sits on the circle (the first is Δ, weight 12: Leech)`;
  return `a cusp form of weight ${kk} exists; only Δ (D = 24) and ΔE₄ (D = 32) are computed here`; }
function renderFlip(){
  $('fdv').textContent = FD.toFixed(2) + (latName(FD) ? ' (' + latName(FD) + ')' : '');
  $('fpv').textContent = FPN; $('fpmax').textContent = PR[PR.length - 1];
  $('fseg').innerHTML = [2, 4, 8, 16, 24, 32].map(d => `<button type="button" class="${Math.abs(FD - d) < 0.005 ? 'on' : ''}" data-d="${d}">${latName(d).split(',')[0]}</button>`).join('');
  $('fseg').querySelectorAll('button').forEach(b => b.onclick = () => { FD = +b.dataset.d; $('fd').value = FD; renderFlip(); });
  const Dd = FD, half = Dd / 2, mid = Dd / 4, spin = (Dd - 1) / 2, mm = Dd / 2 - 1;
  // strip: points move under the flip by FPH: w ↦ (1 − FPH)·w + FPH·(D/2 − w̄) on the real part
  const box = $('c-strip'), W = Math.max(280, box.clientWidth), H = 330, m = {l: 40, r: 12, t: 14, b: 32}, HT = 50;
  const f = frame(W, H, m, [-1, half + 1], [0, HT], {xlab: 'Re w', xt: [...new Set([0, 0.5, mid, spin, half].map(v => +v.toFixed(2)))]});
  let s = `<svg viewBox="0 0 ${W} ${H}">` + f.s + `<rect x="${f.sx(0)}" y="${m.t}" width="${f.sx(half) - f.sx(0)}" height="${H - m.t - m.b}" style="fill:var(--band)"/>`;
  for (const [x, c, d] of [[0.5, 'var(--c1)', ''], [spin, 'var(--c1)', ''], [mid, 'var(--c2)', '6 4']]) s += `<line x1="${f.sx(x)}" x2="${f.sx(x)}" y1="${m.t}" y2="${H - m.b}" style="stroke:${c};stroke-width:1.4;opacity:.7;${d ? 'stroke-dasharray:' + d : ''}"/>`;
  const mv = x => (1 - FPH) * x + FPH * (half - x);
  for (const g of ZZ){ const a = mv(0.5), b = mv(spin);
    s += `<path d="M${f.sx(0.5)},${f.sy(g)} Q${f.sx(mid)},${f.sy(g) - 14} ${f.sx(spin)},${f.sy(g)}" style="fill:none;stroke:var(--c2);stroke-width:1;opacity:.35"/>`;
    s += `<circle cx="${f.sx(a)}" cy="${f.sy(g)}" r="4" style="fill:var(--c1);stroke:var(--panel);stroke-width:1.3" data-tip="${esc(`ζ's zero ½ + ${g.toFixed(4)}i; the flip sends it to ${spin.toFixed(2)} + ${g.toFixed(4)}i (with conjugation)`)}"/>`;
    s += `<circle cx="${f.sx(b)}" cy="${f.sy(g)}" r="4" style="fill:var(--panel);stroke:var(--c1);stroke-width:1.8"/>`; }
  for (let j = 1; half - 1 - 2 * j > 1; j++){ const x = mv(half - 1 - 2 * j); s += `<path d="M${f.sx(x)},${f.sy(0) - 9} l5,9 h-10 z" style="fill:var(--ink)" data-tip="${esc(`w = ${half - 1 - 2 * j}: the copy of ζ's trivial zero −${2 * j}; its mirror is ${1 + 2 * j}`)}"/>`; }
  box.innerHTML = s + '</svg>';
  $('strip-cap').textContent = `rung D = ${Dd.toFixed(2)}: inner line ½, corner ${mid.toFixed(2)}, outer line ${spin.toFixed(2)}; ${ZZ.length} zeros of ζ with γ < ${HT}` + (FPH > 0 && FPH < 1 ? '; flipping…' : FPH === 1 ? '; flipped: inner and outer have swapped' : '');
  // Satake: log-polar plane, radius R0·(1 + log|α|/L)
  const b2 = $('c-sat'), W2 = Math.max(280, Math.min(b2.clientWidth, 520)), H2 = W2, c = W2 / 2, R0 = W2 * 0.22, pmaxShown = PR[PR.length - 1], Lmax = Math.max(1, mm / 2 * Math.log(pmaxShown)), Rm = W2 / 2 - 16;
  const many = PR.length > 24, labEvery = Math.ceil(PR.length / 18), dr = many ? 2.6 : 4.5;
  const rad = la => la >= 0 ? R0 + (Rm - R0) * la / Lmax : R0 * Math.exp(la / Lmax * 3) ;   // outside: linear in log|α|; inside: squeezed toward 0
  let t = `<svg viewBox="0 0 ${W2} ${H2}" style="max-width:${W2}px;margin:0 auto"><circle cx="${c}" cy="${c}" r="${R0}" style="fill:none;stroke:var(--ink);stroke-width:1.4"/>`;
  t += `<line x1="${c - Rm}" x2="${c + Rm}" y1="${c}" y2="${c}" style="stroke:var(--grid)"/><line x1="${c}" x2="${c}" y1="${c - Rm}" y2="${c + Rm}" style="stroke:var(--grid)"/>`;
  t += `<text x="${c + R0 * 0.71 + 4}" y="${c - R0 * 0.71 - 4}" class="lbl muted halo" style="font-size:10.5px">|α| = 1</text>`;
  const cusp = Math.abs(Dd - 24) < 0.005 ? {a: TAUN, k: 12, name: 'Δ'} : Math.abs(Dd - 32) < 0.005 ? {a: DE4, k: 16, name: 'ΔE₄'} : null;
  PR.forEach((p, i) => { const ang = -Math.PI / 2 + TAU * (i + 0.5) / PR.length, la = mm / 2 * Math.log(p);   // each prime on its own ray, for legibility
    const lin = (1 - FPH) * la + FPH * (-la), lout = (1 - FPH) * (-la) + FPH * la;
    const p1 = [c + rad(lin) * Math.cos(ang), c + rad(lin) * Math.sin(ang)], p2 = [c + rad(lout) * Math.cos(ang), c + rad(lout) * Math.sin(ang)];
    t += `<line x1="${p1[0]}" y1="${p1[1]}" x2="${p2[0]}" y2="${p2[1]}" style="stroke:var(--c1);stroke-width:1;opacity:${many ? 0.2 : 0.35}"/>`;
    t += `<circle cx="${p1[0]}" cy="${p1[1]}" r="${dr}" style="fill:var(--c1);stroke:var(--panel);stroke-width:${many ? 0.6 : 1.2}" data-tip="${esc(`p = ${p}: p^(+${(mm / 2).toFixed(2)}) = ${Math.exp(la).toPrecision(4)} (outer)<br>its partner p^(−${(mm / 2).toFixed(2)}) = ${Math.exp(-la).toPrecision(4)} (inner)<br>log_p ratio = ${mm.toFixed(2)} = r₊ − r₋`)}"/>`;
    t += `<circle cx="${p2[0]}" cy="${p2[1]}" r="${many ? 2.2 : 3.6}" style="fill:var(--panel);stroke:var(--c1);stroke-width:${many ? 1 : 1.6}"/>`;
    if (i % labEvery === 0 || i === PR.length - 1){ const lx = c + (rad(Math.max(la, 0)) + 13) * Math.cos(ang), ly = c + (rad(Math.max(la, 0)) + 13) * Math.sin(ang) + 4; t += `<text x="${lx}" y="${ly}" text-anchor="middle" class="lbl muted" style="font-size:${many ? 9 : 10}px">${p}</text>`; }
    if (cusp && p <= NT){ const ct = cusp.a[p] / (2 * Math.pow(p, (cusp.k - 1) / 2)), th = Math.acos(Math.max(-1, Math.min(1, ct)));
      for (const sg of [1, -1]){ const a2 = ang + sg * th * 0.18 * (1 - 2 * FPH * (sg > 0 ? 1 : 0) * 0), q = [c + R0 * Math.cos(ang + sg * (1 - 2 * FPH) * th * 0.18), c + R0 * Math.sin(ang + sg * (1 - 2 * FPH) * th * 0.18)];
        t += `<circle cx="${q[0]}" cy="${q[1]}" r="${many ? 2.4 : 3.8}" style="fill:var(--c2);stroke:var(--panel);stroke-width:${many ? 0.6 : 1.2}" data-tip="${esc(`${cusp.name} at p = ${p}: Satake e^(±iθ), cos θ = a(p)/(2p^(${(cusp.k - 1) / 2})) = ${ct.toFixed(4)}; the flip swaps the two conjugates`)}"/>`; } } });
  b2.innerHTML = t + '</svg>';
  $('sat-cap').textContent = mm === 0 ? `D = 2 exactly: m = D/2 − 1 = 0, so every photon pair is p^(±0) = (1, 1), both members on the circle; the flip fixes every prime: the two horizons have merged`
    : `rung D = ${Dd.toFixed(2)}: the first ${PR.length} primes, each on its own ray; photon pairs p^(±${(mm / 2).toFixed(2)})` + (cusp ? `; ${cusp.name}'s pairs on the circle (angles drawn at 0.18× scale around each ray)` : '; ' + cuspStatus(Dd));
  const pmax = cusp ? Math.max(...PR.filter(p => p <= NT).map(p => Math.abs(cusp.a[p]) / (2 * Math.pow(p, (cusp.k - 1) / 2)))) : null;
  // the cusp angles θ_p in [0, π], against the Sato–Tate density (2/π) sin²θ
  if (cusp){ $('st-wrap').style.display = ''; const ths = PR.map(p => Math.acos(Math.max(-1, Math.min(1, cusp.a[p] / (2 * Math.pow(p, (cusp.k - 1) / 2)))))), NB = Math.max(6, Math.min(18, Math.round(Math.sqrt(PR.length) * 1.6)));
    const cnt = Array(NB).fill(0); ths.forEach(th => cnt[Math.min(NB - 1, Math.floor(th / Math.PI * NB))]++);
    const b3 = $('c-st'), W3 = Math.max(260, b3.clientWidth), H3 = 150, m3 = {l: 36, r: 10, t: 8, b: 26}, dens = cnt.map(k => k / PR.length / (Math.PI / NB)), ym = Math.max(0.9, ...dens) * 1.1;
    const f3 = frame(W3, H3, m3, [0, Math.PI], [0, ym], {xt: [0, Math.PI / 2, Math.PI], xfmt: v => v === 0 ? '0' : v < 2 ? 'π/2' : 'π', ny: 3}), bw = (W3 - m3.l - m3.r) / NB;
    let h = `<svg viewBox="0 0 ${W3} ${H3}">` + f3.s;
    dens.forEach((d, i) => h += `<rect x="${f3.sx(i * Math.PI / NB) + 1}" y="${f3.sy(d)}" width="${bw - 2}" height="${f3.sy(0) - f3.sy(d)}" rx="2" style="fill:var(--c2);opacity:.75" data-tip="${esc(`θ in [${(i / NB).toFixed(2)}π, ${((i + 1) / NB).toFixed(2)}π): ${cnt[i]} primes`)}"/>`);
    const st = []; for (let j = 0; j <= 100; j++){ const th = Math.PI * j / 100; st.push([th, 2 / Math.PI * Math.sin(th) ** 2]); } h += `<path d="${path(st, f3.sx, f3.sy)}" style="fill:none;stroke:var(--ink);stroke-width:1.8;stroke-dasharray:5 4"/>`;
    b3.innerHTML = h + '</svg>';
    $('st-cap').textContent = `${cusp.name}: the angles of the first ${PR.length} primes (bars), against the Sato–Tate density (2/π)sin²θ (dashed); more primes, closer fit`; }
  else $('st-wrap').style.display = 'none';
  $('flip-stats').innerHTML = [[Dd.toFixed(2), 'rung D' + (latName(Dd) ? ': ' + latName(Dd) : '')], [mid.toFixed(3), 'the corner D/4, the mirror'], [mm.toFixed(2), 'm = D/2 − 1: horizon gap = log_p of each photon pair'],
    ['2^(±' + (mm / 2).toFixed(2) + ')', 'the photon pair at p = 2: ' + Math.pow(2, mm / 2).toPrecision(4) + ' and ' + Math.pow(2, -mm / 2).toPrecision(4)],
    [cusp ? pmax.toFixed(4) : '—', cusp ? `largest |cos θ_p| for ${cusp.name}, p ≤ ${pmaxShown}: inside 1, so on the circle` : (Math.round(Dd / 2) < 12 && Math.abs(Dd / 2 - Math.round(Dd / 2)) < 1e-9 ? 'no cusp modes: pure photon below Leech' : 'no cusp form computed at this D')]]
    .map(([v, l]) => `<div class="stat"><b>${v}</b><span>${l}</span></div>`).join('');
  $('flip-note').innerHTML = `Press <b>Flip</b> and watch both pictures turn at once: on the strip the zeros on ½ and their copies on (D − 1)/2 trade places through the corner; on the primes every
    photon pair trades its inner and outer member through the unit circle. The log-ratio of each photon pair is exactly m = D/2 − 1, the gap between the horizons: 3 for E8, 7 for D16⁺,
    11 for Leech, 15 for dimension 32; at D = 2 exactly it is 0 and every pair sits at 1, on the circle. The cusp forms' pairs never leave the circle (Deligne's bound, a classical theorem, seen here as |cos θ<sub>p</sub>| ≤ 1 for the primes drawn); the flip
    only exchanges each with its conjugate, and as the primes increase their angles spread out with the Sato–Tate density (2/π)sin²θ (a classical theorem for Δ). So the photon carries the horizon gap prime by prime, and the cusp part lives on the corner. There is no cusp part at all below Leech: level-one cusp forms start at weight 12 (Δ, D = 24), with none at weights 4 and 8 (E8, D16⁺), so those rungs are pure photon, which is why their spectra are ζ alone.`; }
$('fd').addEventListener('input', e => { FD = +e.target.value; renderFlip(); });
$('fp').addEventListener('input', e => { FPN = +e.target.value; PR = PRIMES.slice(0, FPN); renderFlip(); });
let FLOOP = 0, FLOOPON = false;
$('floop').addEventListener('click', () => { FLOOPON = !FLOOPON; $('floop').textContent = FLOOPON ? 'Stop flipping' : 'Keep flipping'; $('floop').classList.toggle('on', FLOOPON);
  cancelAnimationFrame(FPLAY); cancelAnimationFrame(FLOOP); if (!FLOOPON) return;
  const t0 = performance.now() - Math.acos(1 - 2 * FPH) / Math.PI * 1800; let last = 0;   // start from the current position
  const step = now => { if (now - last > 33){ last = now; FPH = 0.5 - 0.5 * Math.cos(Math.PI * (now - t0) / 1800); renderFlip(); } if (FLOOPON) FLOOP = requestAnimationFrame(step); };
  FLOOP = requestAnimationFrame(step); });
$('fplay').addEventListener('click', () => { cancelAnimationFrame(FPLAY); if (FLOOPON){ FLOOPON = false; cancelAnimationFrame(FLOOP); $('floop').textContent = 'Keep flipping'; $('floop').classList.remove('on'); } const from = FPH > 0.5 ? 1 : 0, to = 1 - from, t0 = performance.now();
  const step = now => { const u = Math.min(1, (now - t0) / 1800); FPH = from + (to - from) * (0.5 - 0.5 * Math.cos(Math.PI * u)); renderFlip(); if (u < 1) FPLAY = requestAnimationFrame(step); else { FPH = to; renderFlip(); } };
  FPLAY = requestAnimationFrame(step); });

// ---------- the Ricci flow on level 167 ----------
const RB = D.ricci.B, RW = D.ricci.w, RN = 15, RM = RB.map((row, i) => row.map((b, j) => (i === j ? 3 * RW[j] : 0) - b * RW[j]));   // M = 3D − BD
const RPH = RW.map(x => 1 / x), RPHN = Math.sqrt(RPH.reduce((a, b) => a + b * b, 0));
function jacobiEig(A0){ const n = A0.length, A = A0.map(r => r.slice()), V = A.map((r, i) => r.map((_, j) => +(i === j)));
  for (let sweep = 0; sweep < 100; sweep++){ let off = 0; for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) off += A[i][j] ** 2; if (off < 1e-26) break;
    for (let p = 0; p < n; p++) for (let q = p + 1; q < n; q++){ if (Math.abs(A[p][q]) < 1e-300) continue; const th = 0.5 * Math.atan2(2 * A[p][q], A[q][q] - A[p][p]), c = Math.cos(th), s = Math.sin(th);
      for (let k = 0; k < n; k++){ const akp = A[k][p], akq = A[k][q]; A[k][p] = c * akp - s * akq; A[k][q] = s * akp + c * akq; }
      for (let k = 0; k < n; k++){ const apk = A[p][k], aqk = A[q][k]; A[p][k] = c * apk - s * aqk; A[q][k] = s * apk + c * aqk; }
      for (let k = 0; k < n; k++){ const vkp = V[k][p], vkq = V[k][q]; V[k][p] = c * vkp - s * vkq; V[k][q] = s * vkp + c * vkq; } } }
  const ev = A.map((r, i) => r[i]), idx = ev.map((_, i) => i).sort((a, b) => ev[a] - ev[b]); return {vals: idx.map(i => ev[i]), vecs: idx.map(i => V.map(r => r[i]))}; }
const REIG = jacobiEig(RM), RGAP = 3 - 2 * Math.SQRT2;
const RPOS = (() => { // a deterministic spring layout of the 15 vertices
  const E = []; for (let i = 0; i < RN; i++) for (let j = i + 1; j < RN; j++) if (RB[i][j] > 0) E.push([i, j]);
  let P = [...Array(RN)].map((_, i) => [Math.cos(TAU * i / RN), Math.sin(TAU * i / RN)]);
  for (let it = 0; it < 900; it++){ const F = P.map(() => [0, 0]), k = 0.55, cool = 0.08 * (1 - it / 900) + 0.004;
    for (let i = 0; i < RN; i++) for (let j = 0; j < RN; j++){ if (i === j) continue; const dx = P[i][0] - P[j][0], dy = P[i][1] - P[j][1], d = Math.hypot(dx, dy) + 1e-6, rep = k * k / d; F[i][0] += dx / d * rep; F[i][1] += dy / d * rep; }
    for (const [i, j] of E){ const dx = P[i][0] - P[j][0], dy = P[i][1] - P[j][1], d = Math.hypot(dx, dy) + 1e-6, att = d * d / k; F[i][0] -= dx / d * att; F[i][1] -= dy / d * att; F[j][0] += dx / d * att; F[j][1] += dy / d * att; }
    P = P.map((p, i) => { const f = Math.hypot(F[i][0], F[i][1]) + 1e-9, st = Math.min(f, cool); return [p[0] + F[i][0] / f * st, p[1] + F[i][1] / f * st]; }); }
  const mx = Math.max(...P.map(p => Math.abs(p[0]))), my = Math.max(...P.map(p => Math.abs(p[1]))); return P.map(p => [p[0] / mx, p[1] / my]); })();
let RSTART = 'vertex', RV = 3, RDT = 0.05, RX0 = null, RX = null, RNS = 0, RHIST = [], RPLAY = 0;
function rInit(){ let x;
  if (RSTART === 'vertex'){ x = Array(RN).fill(0); x[RV] = 1; }
  else if (RSTART === 'random'){ let sd = 12345; const rnd = () => { sd = (sd * 1103515245 + 12345) % 2147483648; return sd / 2147483648 - 0.5; }; x = [...Array(RN)].map(rnd); }
  else x = REIG.vecs[1].slice();
  RX0 = x.slice(); RX = x.slice(); RNS = 0; RHIST = [[0, 0]]; }
const rDev = x => { const c = x.reduce((a, v, i) => a + v * RPH[i], 0) / (RPHN * RPHN); return {c, d: x.map((v, i) => v - c * RPH[i])}; };
const rNorm = v => Math.sqrt(v.reduce((a, b) => a + b * b, 0));
function rStep(){ const y = RX.map((_, i) => RX[i] - RDT * RM[i].reduce((a, m, j) => a + m * RX[j], 0)); RX = y; RNS++; RHIST.push([RNS, Math.log10(Math.max(1e-300, rNorm(rDev(RX).d) / rNorm(RX0)))]); }
function renderRicciFacts(){
  $('ricci-facts').innerHTML = `<div>${ref('RH.Thesis.RicciBrandt167.ricci_flow_gap_167')}: for 0 ≤ dt ≤ 1/18 there is a c with ‖x<sub>N</sub> − c·photon‖ ≤ (1 − dt(3 − 2√2))<sup>N</sup>‖x‖;
      ${ref('RH.Thesis.RicciBrandt167.ricci_flow_tendsto_167')}: the flow converges to c·photon. ${ref('RH.Thesis.RicciBrandt167.M167R_quad_lower')}: (3 − 2√2)|x|² ≤ xᵀMx when x is orthogonal to the masses.</div>
    <div>${ref('RH.Thesis.RicciBrandt167.ricci_gap_eigen')} and ${ref('RH.Thesis.RicciBrandt167.concrete_ramanujan_eigen')}: every other eigenvalue l of B has |l| ≤ 2√2, so 3 − l ≥ 3 − 2√2;
      ${ref('RH.Thesis.RicciBrandt167.ricci_fixed_space_167')}: what the normalised Laplacian kills is exactly the photon line; ${ref('RH.Thesis.RicciBrandt167.brandt167_annihilated')}: B satisfies (B − 3)(B² + B − 1)Q₁₂(B) = 0, the photon, the golden pair and a degree-12 block.</div>
    <div>${ref('RH.WalkAngle.gap_eq_angle')} at q = 2 and ${ref('RH.WalkAngle.magic_angle')}: the gap (√2 − 1)² = 3 − 2√2 is the magic angle's, the walk angle of the 3-regular tree.</div>`; }
function renderRicci(){
  $('rdtv').textContent = RDT.toFixed(4);
  const {c, d} = rDev(RX), d0 = rNorm(rDev(RX0).d) || 1, scale = Math.max(...rDev(RX0).d.map(Math.abs)) || 1;
  const box = $('c-rgraph'), W = Math.max(280, Math.min(box.clientWidth, 520)), H = Math.round(W * 0.86), pad = 34, X = p => pad + (p[0] + 1) / 2 * (W - 2 * pad), Y = p => pad + (p[1] + 1) / 2 * (H - 2 * pad);
  const neg = css('--div-neg'), pos = css('--div-pos'), midc = css('--div-mid'), hex = v => [1, 3, 5].map(i => parseInt(v.slice(i, i + 2), 16)), mix = (a, b, u) => 'rgb(' + a.map((x, i) => Math.round(x + (b[i] - x) * u)).join(',') + ')';
  const thesis = $('rthesis').checked, dead = new Set(D.ricci.dead.map(([a, b]) => a + '-' + b)), shed = new Set(D.ricci.shed);
  let s = `<svg viewBox="0 0 ${W} ${H}" style="max-width:${W}px;margin:0 auto">`;
  for (let i = 0; i < RN; i++) for (let j = i + 1; j < RN; j++) if (RB[i][j] > 0){ const isDead = thesis && (dead.has(i + '-' + j) || dead.has(j + '-' + i));
    s += `<line x1="${X(RPOS[i])}" y1="${Y(RPOS[i])}" x2="${X(RPOS[j])}" y2="${Y(RPOS[j])}" style="stroke:${isDead ? 'var(--div-neg)' : 'var(--muted)'};stroke-width:${isDead ? 2 : 1.4};${isDead ? 'stroke-dasharray:4 3' : ''};opacity:${isDead ? 1 : 0.7}" ${isDead ? `data-tip="${esc(`edge (${i}, ${j}): its weight goes to 0 under the thesis's Ollivier flow (receipt ricci_levels)`)}"` : ''}/>`; }
  for (let i = 0; i < RN; i++) if (RB[i][i] > 0) s += `<circle cx="${X(RPOS[i])}" cy="${Y(RPOS[i]) - 14}" r="9" style="fill:none;stroke:var(--muted);stroke-width:1.2" data-tip="vertex ${i}: a loop of weight ${RB[i][i]}"/>`;
  for (let i = 0; i < RN; i++){ const u = Math.max(-1, Math.min(1, d[i] / scale)), col = u >= 0 ? mix(hex(midc), hex(pos), u) : mix(hex(midc), hex(neg), -u), r = 6 + 3 * RW[i];
    s += `<g style="cursor:pointer" data-v="${i}" data-tip="${esc(`vertex ${i}: Eichler weight ${RW[i]}, mass ${D.ricci.mass[i]}<br>x = ${RX[i].toFixed(5)}, photon part ${(c * RPH[i]).toFixed(5)}<br>x − photon part = ${d[i].toExponential(2)}`)}"><circle cx="${X(RPOS[i])}" cy="${Y(RPOS[i])}" r="${r}" style="fill:${col};stroke:${thesis && shed.has(i) ? 'var(--div-neg)' : 'var(--ink)'};stroke-width:${thesis && shed.has(i) ? 2.6 : 1.2}"/>
      <text x="${X(RPOS[i])}" y="${Y(RPOS[i]) + 3.5}" text-anchor="middle" class="lbl" style="font-size:10px;font-weight:650">${i}</text></g>`; }
  box.innerHTML = s + '</svg>';
  box.querySelectorAll('[data-v]').forEach(g => g.addEventListener('click', () => { RSTART = 'vertex'; RV = +g.dataset.v; $('rstart').querySelectorAll('button').forEach(b => b.classList.toggle('on', b.dataset.s === 'vertex')); cancelAnimationFrame(RPLAY); rInit(); renderRicci(); }));
  $('rthesis-leg').innerHTML = thesis ? `<span style="color:var(--div-neg)">red dashed: the four edges the thesis's Ollivier flow kills; red rings: the shed vertices {${D.ricci.shed.join(', ')}} (receipt verdict for the general claim: ${esc(D.ricci.verdict)})</span>` : '';
  $('rg-cap').textContent = `step N = ${RNS}, dt = ${RDT.toFixed(4)}; started from ${RSTART === 'vertex' ? 'vertex ' + RV : RSTART === 'random' ? 'a random vector' : 'the slowest mode'}; ‖x − c·photon‖/‖x₀‖ = ${(rNorm(d) / rNorm(RX0)).toExponential(2)}`;
  // decay chart
  const b2 = $('c-rdecay'), W2 = Math.max(280, b2.clientWidth), H2 = 200, m = {l: 44, r: 12, t: 10, b: 30}, Nmax = Math.max(60, RNS);
  const f = frame(W2, H2, m, [0, Nmax], [-6, 0.3], {xlab: 'N', yt: [-6, -4, -2, 0]});
  const bound = [[0, 0], [Nmax, Nmax * Math.log10(1 - RDT * RGAP)]].map(([x, y]) => [x, Math.max(-6, y)]), mu1 = REIG.vals[1], slow = [[0, Math.log10(d0 / rNorm(RX0))], [Nmax, Math.log10(d0 / rNorm(RX0)) + Nmax * Math.log10(1 - RDT * mu1)]];
  let t = `<svg viewBox="0 0 ${W2} ${H2}">` + f.s + `<path d="${path(bound, f.sx, f.sy)}" style="fill:none;stroke:var(--ink);stroke-width:1.4;stroke-dasharray:5 4"/><path d="${path(slow.map(([x, y]) => [x, Math.max(-6, y)]), f.sx, f.sy)}" style="fill:none;stroke:var(--muted);stroke-width:1.4;stroke-dasharray:2 3"/>`;
  t += `<path d="${path(RHIST.map(([x, y]) => [x, Math.max(-6, y)]), f.sx, f.sy)}" style="fill:none;stroke:var(--c1);stroke-width:2.2"/>`;
  b2.innerHTML = t + '</svg>';
  // spectrum chart
  const b3 = $('c-rspec'), W3 = Math.max(280, b3.clientWidth), H3 = 170, m3 = {l: 40, r: 10, t: 10, b: 26}, ymax = Math.max(...REIG.vals) * 1.1;
  const f3 = frame(W3, H3, m3, [-0.5, RN - 0.5], [0, ymax], {xt: [], ny: 4}), bw = (W3 - m3.l - m3.r) / RN - 3;
  let u2 = `<svg viewBox="0 0 ${W3} ${H3}">` + f3.s + `<line x1="${m3.l}" x2="${W3 - m3.r}" y1="${f3.sy(RGAP)}" y2="${f3.sy(RGAP)}" style="stroke:var(--ink);stroke-dasharray:5 4"/><text x="${W3 - m3.r}" y="${f3.sy(RGAP) - 4}" text-anchor="end" class="lbl halo" style="font-size:10.5px">3 − 2√2 = ${RGAP.toFixed(4)}</text>`;
  REIG.vals.forEach((v, i) => { const X0 = f3.sx(i) - bw / 2, hgt = Math.max(1.5, f3.sy(0) - f3.sy(Math.max(0, v))); u2 += `<rect x="${X0}" y="${f3.sy(0) - hgt}" width="${bw}" height="${hgt}" rx="2" style="fill:${i === 0 ? 'var(--ink)' : 'var(--c1)'}" data-tip="${esc(i === 0 ? `0 (${v.toExponential(1)}): the photon, kept by the flow` : `${v.toFixed(5)}: a cusp mode, shrinks by 1 − dt·${v.toFixed(4)} each step`)}"/>`; });
  b3.innerHTML = u2 + '</svg>';
  $('ricci-stats').innerHTML = [[`${RNS}`, 'steps taken'], [RGAP.toFixed(5), '3 − 2√2 = (√2 − 1)²: the sealed gap'], [mu1.toFixed(5), 'the actual smallest nonzero eigenvalue of M'],
    [(1 - RDT * RGAP).toFixed(5), 'sealed rate per step, 1 − dt(3 − 2√2)'], [(1 - RDT * mu1).toFixed(5), 'actual slowest rate, 1 − dt·μ₁'], [c.toFixed(5), 'c: the photon part the flow keeps']]
    .map(([v, l]) => `<div class="stat"><b>${v}</b><span>${l}</span></div>`).join('');
  $('ricci-note').innerHTML = `What the flow does: it is heat flow for the graph's weighted Laplacian. Whatever you start with, the photon part c·(1/w) is kept and every cusp mode shrinks by the factor
    1 − dt·μ each step, μ its eigenvalue of M. The slowest is μ₁ = ${mu1.toFixed(4)}, above the sealed floor 3 − 2√2 = ${RGAP.toFixed(4)}, so the blue curve always stays under the dashed bound. That floor is
    where the Ramanujan bound 2√2 enters, the same 2√2 as the cusp band of the cusp page and the end of the band in the walk-angle ellipse. Two of M's eigenvalues, computed here, are
    ${REIG.vals.filter(v => Math.abs(v - (7 - Math.sqrt(5)) / 2) < 1e-9 || Math.abs(v - (7 + Math.sqrt(5)) / 2) < 1e-9).map(v => v.toFixed(5)).join(' and ')} = (7 ∓ √5)/2 = 3 − (−1 ± √5)/2: the golden pair of B² + B − 1, whose modes sit on vertices of Eichler weight 1, where M acts as 3 − B. The thesis's edge flow (Ollivier curvature, Sage, the receipt
    <span class="mono">${esc(D.ricci.rec)}</span>) is a different flow on the edges, not in Lean: at 167 it kills four edges and sheds the vertices ${D.ricci.shed.join(', ')}; the receipt's verdict on the thesis's general claim is
    ${esc(D.ricci.verdict)}.`; }
$('rstart').querySelectorAll('button').forEach(b => b.addEventListener('click', () => { RSTART = b.dataset.s; $('rstart').querySelectorAll('button').forEach(x => x.classList.toggle('on', x === b)); cancelAnimationFrame(RPLAY); rInit(); renderRicci(); }));
$('rdt').addEventListener('input', e => { RDT = +e.target.value; cancelAnimationFrame(RPLAY); rInit(); renderRicci(); });
$('rreset').addEventListener('click', () => { cancelAnimationFrame(RPLAY); rInit(); renderRicci(); });
$('rthesis').addEventListener('change', renderRicci);
$('rplay').addEventListener('click', () => { cancelAnimationFrame(RPLAY); let last = performance.now();
  const step = now => { if (now - last > 40){ last = now; rStep(); renderRicci(); } if (RNS < 400) RPLAY = requestAnimationFrame(step); }; RPLAY = requestAnimationFrame(step); });

// ---------- (2,3,n) ----------
let NN = 7;
const NOPTS = [7, 8, 9, 12, 24, Infinity];
// complex helpers
const cadd = (a, b) => [a[0] + b[0], a[1] + b[1]], csub = (a, b) => [a[0] - b[0], a[1] - b[1]], cmul = (a, b) => [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]];
const cconj = a => [a[0], -a[1]], cdiv = (a, b) => { const d = b[0] * b[0] + b[1] * b[1]; return [(a[0] * b[0] + a[1] * b[1]) / d, (a[1] * b[0] - a[0] * b[1]) / d]; };
function geodesicReflect(p, q){ // reflection of the disk in the geodesic through p and q
  const cr = p[0] * q[1] - p[1] * q[0];
  if (Math.abs(cr) < 1e-12){ const th = Math.atan2(Math.abs(p[0]) + Math.abs(p[1]) > 1e-12 ? p[1] : q[1], Math.abs(p[0]) + Math.abs(p[1]) > 1e-12 ? p[0] : q[0]), e2 = [Math.cos(2 * th), Math.sin(2 * th)]; return z => cmul(e2, cconj(z)); }
  // circle through p, q and p* = p/|p|² (orthogonal to the unit circle)
  const ps = Math.abs(p[0]) + Math.abs(p[1]) > 1e-9 ? [p[0] / (p[0] ** 2 + p[1] ** 2), p[1] / (p[0] ** 2 + p[1] ** 2)] : [q[0] / (q[0] ** 2 + q[1] ** 2), q[1] / (q[0] ** 2 + q[1] ** 2)];
  const [ax, ay] = p, [bx, by] = q, [cx2, cy2] = ps, d = 2 * (ax * (by - cy2) + bx * (cy2 - ay) + cx2 * (ay - by));
  const ux = ((ax * ax + ay * ay) * (by - cy2) + (bx * bx + by * by) * (cy2 - ay) + (cx2 * cx2 + cy2 * cy2) * (ay - by)) / d, uy = ((ax * ax + ay * ay) * (cx2 - bx) + (bx * bx + by * by) * (ax - cx2) + (cx2 * cx2 + cy2 * cy2) * (bx - ax)) / d;
  const cen = [ux, uy], r2 = (ax - ux) ** 2 + (ay - uy) ** 2; return z => cadd(cen, cdiv([r2, 0], cconj(csub(z, cen)))); }
function geodesicPts(p, q, n){ // points along the geodesic from p to q
  const phi = z => cdiv(csub(z, p), csub([1, 0], cmul(cconj(p), z))), inv = w => cdiv(cadd(w, p), cadd([1, 0], cmul(cconj(p), w))), q2 = phi(q), out = [];
  for (let i = 0; i <= n; i++) out.push(inv([q2[0] * i / n, q2[1] * i / n])); return out; }
function baseTriangle(n){ // C (angle π/3) at the origin, B (π/2) on the real axis, O (π/n) at angle π/3
  const a = Math.acosh(2 * Math.cos(Math.PI / n) / Math.sqrt(3)), B = [Math.tanh(a / 2), 0];
  const rO = n === Infinity ? 1 : Math.tanh(Math.acosh(1 / (Math.tan(Math.PI / n) * Math.sqrt(3))) / 2), O = [rO * Math.cos(Math.PI / 3), rO * Math.sin(Math.PI / 3)];
  return [[0, 0], B, O]; }
function tile(n, maxT){ const T0 = baseTriangle(n), out = [{v: T0, par: 0}], seen = new Set(), key = v => { const cx = (v[0][0] + v[1][0] + v[2][0]) / 3, cy = (v[0][1] + v[1][1] + v[2][1]) / 3; return Math.round(cx * 4000) + ',' + Math.round(cy * 4000); };
  seen.add(key(T0)); for (let i = 0; i < out.length && out.length < maxT; i++){ const {v, par} = out[i];
    for (let s = 0; s < 3; s++){ const p = v[s], q = v[(s + 1) % 3], R = geodesicReflect(p, q), nv = v.map(R);
      const sz = Math.hypot(nv[0][0] - nv[1][0], nv[0][1] - nv[1][1]) + Math.hypot(nv[1][0] - nv[2][0], nv[1][1] - nv[2][1]);
      if (sz < 0.004 || nv.some(z => z[0] * z[0] + z[1] * z[1] > 0.99995)) continue; const k = key(nv); if (seen.has(k)) continue; seen.add(k); out.push({v: nv, par: 1 - par}); } }
  return out; }
const elliptic = (n, r) => { let s = 0; for (let k = 1; k < n; k++) s += Math.cosh((Math.PI - 2 * Math.PI * k / n) * r) / (2 * n * Math.sin(Math.PI * k / n)); return s / Math.cosh(Math.PI * r); };
const ellLimit = r => -(digammaRe(0.5, r) + Math.log(TAU)) / Math.PI;
function renderTriFacts(){
  $('tri-facts').innerHTML = `<div>${ref('ellipticKernel_limit')}: ellipticKernel n r − log n/π → −(Re ψ(½ + ir) + log 2π)/π as n → ∞; ${ref('RH.TriangleFamily.triangle_geometric_limit')}: the same limit for the whole
      triangle kernel against PSL₂(ℤ)'s, integrated against a test function; ${ref('RH.TriangleFamily.triKernel_sub_pslKernel')}: the difference is −r tanh(πr)/(2n) plus the order-n elliptic term.</div>
    <div>${ref('RH.HornWick.Wick.flipKernel_eq_ell2')}: the Wick split's flip kernel is 2π·ellipticKernel 2, the n = 2 member of the same ladder; ${ref('RH.GoldenDigamma.ellipticKernel_three')}: n = 3 in closed form.
      ${ref('RH.TriangleFamily.isHyperbolic_klein')}: (2,3,7) is hyperbolic; ${ref('RH.TriangleFamily.klein_riemann_hurwitz')}: 168 copies of the (2,3,7) orbifold make the genus-3 Klein quartic;
      ${ref('RH.TriangleFamily.bolza_riemann_hurwitz')}: 48 copies of (2,3,8) make the genus-2 Bolza surface. ${ref('RH.E8Hodge.e8_roots_card')}: E8's 240 roots.</div>`; }
function renderTri(){
  $('nseg').innerHTML = NOPTS.map(n => `<button type="button" class="${n === NN ? 'on' : ''}" data-n="${n}">${n === Infinity ? '∞' : n}</button>`).join('');
  $('nseg').querySelectorAll('button').forEach(b => b.onclick = () => { NN = b.dataset.n === 'Infinity' ? Infinity : +b.dataset.n; renderTri(); });
  const wrap = $('w-tile'), W = Math.max(260, Math.min(wrap.clientWidth, 540)), dpr = window.devicePixelRatio || 1, cv = $('c-tile'), c = W / 2, R = W / 2 - 6;
  cv.width = Math.round(W * dpr); cv.height = Math.round(W * dpr); cv.style.width = W + 'px'; cv.style.height = W + 'px'; wrap.style.width = W + 'px'; wrap.style.margin = '0 auto';
  const g = cv.getContext('2d'); g.setTransform(dpr, 0, 0, dpr, 0, 0); g.clearRect(0, 0, W, W);
  g.fillStyle = css('--panel'); g.beginPath(); g.arc(c, c, R, 0, TAU); g.fill();
  const tris = tile(NN, NN === Infinity ? 5000 : 6000), blue = css('--c1'), lineC = css('--line');
  const P = z => [c + R * z[0], c - R * z[1]];
  for (const {v, par} of tris){ g.beginPath(); for (let s = 0; s < 3; s++){ const pts = geodesicPts(v[s], v[(s + 1) % 3], 8); pts.forEach((z, i) => { const [x, y] = P(z); (s === 0 && i === 0) ? g.moveTo(x, y) : g.lineTo(x, y); }); }
    g.closePath(); if (par){ g.fillStyle = blue; g.globalAlpha = 0.32; g.fill(); g.globalAlpha = 1; } g.strokeStyle = lineC; g.lineWidth = 0.5; g.stroke(); }
  const T0 = baseTriangle(NN); g.beginPath(); for (let s = 0; s < 3; s++){ const pts = geodesicPts(T0[s], T0[(s + 1) % 3], 24); pts.forEach((z, i) => { const [x, y] = P(z); (s === 0 && i === 0) ? g.moveTo(x, y) : g.lineTo(x, y); }); }
  g.closePath(); g.strokeStyle = css('--ink'); g.lineWidth = 2.2; g.stroke();
  g.strokeStyle = css('--ink'); g.lineWidth = 1.2; g.beginPath(); g.arc(c, c, R, 0, TAU); g.stroke();
  const lab = (t, z, dx, dy) => { const [x, y] = P(z); g.font = '600 11.5px ' + css('--sans'); g.lineWidth = 3; g.strokeStyle = css('--panel'); g.strokeText(t, x + dx, y + dy); g.fillStyle = css('--ink'); g.fillText(t, x + dx, y + dy); };
  lab('π/3', T0[0], -26, 14); lab('π/2', T0[1], 4, 16); lab(NN === Infinity ? 'cusp' : 'π/' + NN, T0[2], 6, -6);
  const area = NN === Infinity ? 2 * Math.PI / 6 : 2 * Math.PI * (1 / 6 - 1 / NN);
  $('tile-h').textContent = NN === Infinity ? 'The (2,3,∞) tiling: the modular surface, with a cusp' : `The (2,3,${NN}) tiling of the hyperbolic plane`;
  $('tile-cap').textContent = `${tris.length} triangles drawn; angles π/2, π/3, ${NN === Infinity ? '0 (a cusp on the circle)' : 'π/' + NN}; orbifold area 2π(1/6 − 1/n) = ${area.toFixed(4)}` + (NN === Infinity ? ' = π/3, PSL₂(ℤ)' : '');
  // kernels
  const b2 = $('c-ker'), W2 = Math.max(280, b2.clientWidth), H2 = 230, m = {l: 44, r: 40, t: 10, b: 30}, f = frame(W2, H2, m, [0, 3], [-1.3, 0.3], {xlab: 'r'});
  let s = `<svg viewBox="0 0 ${W2} ${H2}">` + f.s; const ns = [2, 3, 5, 7, 12, 30, 100];
  ns.forEach((n, i) => { const pts = []; for (let j = 0; j <= 150; j++){ const r = 3 * j / 150; pts.push([r, elliptic(n, r) - Math.log(n) / Math.PI]); }
    const op = 0.3 + 0.7 * i / (ns.length - 1); s += `<path d="${path(pts, f.sx, f.sy)}" style="fill:none;stroke:var(--c1);stroke-width:${n === (NN === Infinity ? 100 : NN) ? 2.6 : 1.4};opacity:${op}"/>`;
    s += `<text x="${W2 - m.r + 4}" y="${f.sy(pts[150][1]) + 4 + (i % 2 ? 6 : -2)}" class="lbl muted" style="font-size:10px">n=${n}</text>`; });
  const lim = []; for (let j = 0; j <= 150; j++){ const r = 3 * j / 150; lim.push([r, ellLimit(r)]); } s += `<path d="${path(lim, f.sx, f.sy)}" style="fill:none;stroke:var(--ink);stroke-width:2;stroke-dasharray:5 4"/>`;
  b2.innerHTML = s + '</svg>';
  crosshair(b2, W2, m, [0, 3], r => `r = ${r.toFixed(2)}<br>` + ns.map(n => `n = ${n}: ${(elliptic(n, r) - Math.log(n) / Math.PI).toFixed(4)}`).join('<br>') + `<br>limit: ${ellLimit(r).toFixed(4)}`);
  // Dynkin T_{2,3,5}
  const C = D.E8, nn = 8, adj = [...Array(nn)].map((_, i) => [...Array(nn).keys()].filter(j => j !== i && C[i][j] === -1)), br = adj.findIndex(a => a.length === 3);
  const far = a0 => { const dist = Array(nn).fill(-1), par = Array(nn).fill(-1); dist[a0] = 0; const q = [a0]; while (q.length){ const u = q.shift(); for (const v of adj[u]) if (dist[v] < 0){ dist[v] = dist[u] + 1; par[v] = u; q.push(v); } } let b = 0; for (let i = 0; i < nn; i++) if (dist[i] > dist[b]) b = i; return {b, par}; };
  const A0 = far(0).b, {b: Bn, par} = far(A0), chain = []; for (let v = Bn; v >= 0; v = par[v]) chain.push(v);
  const pos = {}; chain.forEach((v, i) => pos[v] = [i, 0]); for (let i = 0; i < nn; i++) if (!(i in pos)){ const nb = adj[i].find(j => j in pos); pos[i] = [pos[nb][0], 1]; }
  const b3 = $('c-dyn'), W3 = Math.max(260, Math.min(b3.clientWidth, 460)), H3 = 96, gx = (W3 - 40) / (chain.length - 1), P2 = i => [20 + pos[i][0] * gx, 66 - pos[i][1] * 36];
  const armOf = {}; for (const start of adj[br]){ let prev = br, cur = start, len = 2; const nodes = [cur]; while (true){ const nx = adj[cur].filter(j => j !== prev); if (!nx.length) break; prev = cur; cur = nx[0]; nodes.push(cur); len++; } nodes.forEach(v => armOf[v] = len); }
  let d = `<svg viewBox="0 0 ${W3} ${H3}" style="max-width:${W3}px;margin:0 auto">`;
  for (let i = 0; i < nn; i++) for (const j of adj[i]) if (j > i){ const [x1, y1] = P2(i), [x2, y2] = P2(j); d += `<line x1="${x1}" y1="${y1}" x2="${x2}" y2="${y2}" style="stroke:var(--ink);stroke-width:1.6"/>`; }
  const armCol = {2: 'var(--c2)', 3: 'var(--muted)', 5: 'var(--c1)'};
  for (let i = 0; i < nn; i++){ const [x, y] = P2(i), col = i === br ? 'var(--ink)' : armCol[armOf[i]]; d += `<circle cx="${x}" cy="${y}" r="7" style="fill:${col};stroke:var(--panel);stroke-width:1.5" data-tip="${esc(i === br ? 'the branch node, shared by all three arms' : `on the arm of ${armOf[i]} nodes`)}"/>`; }
  d += `<text x="${W3 - 4}" y="${H3 - 6}" text-anchor="end" class="lbl muted" style="font-size:10.5px">arms ${D.arms.join(', ')}: 1/2 + 1/3 + 1/5 = 31/30 &gt; 1, spherical</text>`;
  b3.innerHTML = d + '</svg>';
  const n0 = NN === Infinity ? '∞' : NN, kind = NN === Infinity ? 'cusp' : 'hyperbolic';
  $('tri-stats').innerHTML = [[`(2,3,${n0})`, `the triangle group, ${kind}`], [area.toFixed(4), 'orbifold area 2π(1/6 − 1/n)'], [(Math.PI / 3).toFixed(4), 'π/3: PSL₂(ℤ), the n = ∞ limit'],
    [NN === 7 ? '168 · π/21 = 8π' : NN === 8 ? '48 · π/12 = 4π' : '—', NN === 7 ? 'Klein: genus 3 (klein_riemann_hurwitz)' : NN === 8 ? 'Bolza: genus 2 (bolza_riemann_hurwitz)' : 'a famous surface at n = 7 or 8'],
    [`${(elliptic(NN === Infinity ? 100 : NN, 0) - Math.log(NN === Infinity ? 100 : NN) / Math.PI).toFixed(4)}`, `kernel at r = 0 for n = ${NN === Infinity ? 100 : n0}; limit ${ellLimit(0).toFixed(4)}`]]
    .map(([v, l]) => `<div class="stat"><b>${v}</b><span>${l}</span></div>`).join('');
  $('tri-note').innerHTML = `What rung 3 is: in the repo the rungs of the dimension cascade sit at D = 8(k + 1), so rung 3 is D = 32, the rung that holds the level-167 Brandt data
    (LIVE_PROOF's <span class="mono">DimCascade</span> entry); the repo does not attach a triangle group to it, and none of E8 (T<sub>2,3,5</sub>), D16 (T<sub>2,2,14</sub>), Leech or BW32 (no roots of norm 2)
    has a Dynkin shape with an arm of 3 that would make it (3, ?, ?). The one link in the notes (prose, not Lean) reads the n → ∞ triangle limit as the D = 2 apex of the fan, where the kernel is
    Re ψ(½ + ir), the middle one. E8 itself sits at the spherical end of the ladder: T<sub>2,3,5</sub>, the icosahedral (2,3,5) triangle.`; }

// ---------- the Kerr involution on the prime orbits ----------
const ORB = {D: 4, m: 1, u: 0, loop: false, raf: 0, t0: 0}, OPR = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29];
const iref = n => { const i = (D.intake || {})[n]; if (!i) return ref(n);
  return `<span class="mono" style="font-size:11.5px" title="${esc(i.f)}">${esc(short(n))}</span> <span class="badge" style="color:var(--muted);border-color:var(--muted)">intake</span><span class="mono" style="font-size:11px;color:var(--muted)">${i.ax ? esc(i.ax) : ''}</span>`; };
function renderOrb(){
  const box = $('c-orb'), W = Math.max(320, box.clientWidth), rowH = 26, m = {l: 44, r: 16, t: 16, b: 34}, H = m.t + m.b + rowH * OPR.length;
  const lo = -8, hi = 5, X = v => m.l + (v - lo) / (hi - lo) * (W - m.l - m.r), e = 0.5 - 0.5 * Math.cos(Math.PI * ORB.u), Dd = ORB.D, k = ORB.m;
  let s = `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="prime orbit copies under the Kerr involution" style="display:block;width:100%">`;
  for (let v = lo; v <= hi; v++){ s += `<line x1="${X(v)}" x2="${X(v)}" y1="${m.t - 4}" y2="${H - m.b}" style="stroke:var(--grid,rgba(128,128,128,.2));stroke-width:1"/><text x="${X(v)}" y="${H - m.b + 16}" text-anchor="middle" font-size="11" fill="var(--muted)">10${v < 0 ? '⁻' : ''}${String(Math.abs(v)).split('').map(c => '⁰¹²³⁴⁵⁶⁷⁸⁹'[+c]).join('')}</text>`; }
  s += `<text x="${W - m.r}" y="${H - 4}" text-anchor="end" font-size="11" fill="var(--muted)">weight on the corner line (log scale)</text>`;
  OPR.forEach((p, i) => {
    const Y = m.t + rowH * i + rowH / 2, L = Math.log(p), o = Math.log10(L) - k / 2 * Math.log10(p);
    const a0 = Math.log10(L) - k * Dd / 4 * Math.log10(p), b0 = Math.log10(L) - k * (1 - Dd / 4) * Math.log10(p);
    const a = a0 + (b0 - a0) * e, b = b0 + (a0 - b0) * e, cl = v => Math.max(lo, Math.min(hi, v));
    s += `<text x="${m.l - 8}" y="${Y + 4}" text-anchor="end" font-size="11.5" fill="var(--ink)">${p}</text>`;
    s += `<line x1="${X(cl(a))}" x2="${X(cl(b))}" y1="${Y}" y2="${Y}" style="stroke:var(--muted);stroke-width:1.2;opacity:.6"/>`;
    s += `<rect x="${X(o) - 5}" y="${Y - 5}" width="10" height="10" transform="rotate(45 ${X(o)} ${Y})" style="fill:var(--ink)"><title>p = ${p}: orbit weight log p · p^(−${k}/2) = ${Math.pow(10, o).toPrecision(4)}</title></rect>`;
    s += `<circle cx="${X(cl(a))}" cy="${Y}" r="5" style="fill:var(--accent,#2a5bd7)"><title>copy at exponent ${k}D/4: ${Math.pow(10, a0).toPrecision(4)}</title></circle>`;
    s += `<circle cx="${X(cl(b))}" cy="${Y}" r="5" style="fill:var(--panel);stroke:var(--accent,#2a5bd7);stroke-width:2"><title>copy at exponent ${k}(1 − D/4): ${Math.pow(10, b0).toPrecision(4)}</title></circle>`;
  });
  box.innerHTML = s + '</svg>';
  $('orbdv').textContent = Dd.toFixed(2); $('orbmv').textContent = k;
  const p = 2, sum = Math.pow(p, Dd / 4) + Math.pow(p, 1 - Dd / 4);
  $('orb-note').innerHTML = `At p = 2 the photon eigenvalue p<sup>D/4</sup> + p<sup>1 − D/4</sup> is ${sum.toFixed(4)} (p + 1 = 3 at D = 4, 2√2 = ${(2 * Math.SQRT2).toFixed(4)} at D = 2, never below 2√p). `
    + (Math.abs(Dd - 2) < 0.03 ? 'D = 2: the two copies coincide with the orbit weight, the prime sum doubles. ' : '')
    + `For every prime the two copies are mirror images about the ◆: their log-weights average to log(log p) − (m/2) log p. The weights are computed in this browser from their definitions.`;
}
function renderOrbFacts(){
  $('orb-facts').innerHTML = [
    ['Each winding m of the orbit of p weighs Λ(p<sup>m</sup>)/√(p<sup>m</sup>) = log p · p<sup>−m/2</sup>, the windings ±m the same; the prime term is the sum over orbits', ['RH.KnotsPrimes.orbit_weight', 'RH.KnotsPrimes.orbit_two_windings', 'RH.KnotsPrimes.primeComb_eq_orbits']],
    ['On rung D the prime sum has two copies, at real parts D/4 and 1 − D/4, mirror images about ½; they merge only at D = 2', ['RH.PrimePath.neg_logDeriv_rungM', 'RH.PrimePath.copies_mirror', 'RH.PrimePath.copies_merge_iff']],
    ['The second copy never converges; the photon eigenvalue p<sup>D/4</sup> + p<sup>1 − D/4</sup> is p + 1 at rung 4, 2√p at rung 2, never below 2√p', ['RH.PrimePath.second_copy_not_summable', 'RH.PrimePath.photonEigen_four', 'RH.PrimePath.photonEigen_two', 'RH.PrimePath.two_sqrt_le_photonEigen']],
  ].map(([t, r]) => `<div>${t}<br>${r.map(iref).join(' · ')}</div>`).join('');
}
function orbFlip(){ ORB.loop = false; $('orbloop').textContent = 'Keep flipping'; const from = ORB.u, to = from > 0.5 ? 0 : 1, t0 = performance.now();
  const step = now => { const a = Math.min(1, (now - t0) / 1500); ORB.u = from + (to - from) * a; renderOrb(); if (a < 1) requestAnimationFrame(step); }; requestAnimationFrame(step); }
$('orbd').addEventListener('input', e => { ORB.D = +e.target.value; renderOrb(); });
$('orbm').addEventListener('input', e => { ORB.m = +e.target.value; renderOrb(); });
$('orbflip').addEventListener('click', orbFlip);
$('orbloop').addEventListener('click', () => { ORB.loop = !ORB.loop; $('orbloop').textContent = ORB.loop ? 'Stop flipping' : 'Keep flipping'; if (!ORB.loop) return;
  ORB.t0 = performance.now() - ORB.u * 1500; let last = 0; const step = now => { if (!ORB.loop) return; if (now - last > 33){ last = now; const c = ((now - ORB.t0) / 1500) % 2; ORB.u = c > 1 ? 2 - c : c; renderOrb(); } requestAnimationFrame(step); }; requestAnimationFrame(step); });

// ---------- wiring ----------
function renderAll(){ renderFlip(); renderOrb(); renderRicci(); renderTri(); }
rInit(); renderFlipFacts(); renderOrbFacts(); renderRicciFacts(); renderTriFacts(); renderAll();
let rz = 0; const onRZ = () => { clearTimeout(rz); rz = setTimeout(renderAll, 150); }; addEventListener('resize', onRZ); if (window.ResizeObserver) new ResizeObserver(onRZ).observe(document.querySelector('main'));

// the header: its height for anchors and sticky parts (--hdr); the Pages menu closes on a click elsewhere or on a link
{ const hd = document.querySelector('header'), setHdr = () => document.documentElement.style.setProperty('--hdr', hd.offsetHeight + 'px'); setHdr(); addEventListener('resize', setHdr);
  const dt = hd.querySelector('details'); if (dt){ document.addEventListener('click', e => { if (dt.open && !dt.contains(e.target)) dt.open = false; }); dt.querySelectorAll('nav a').forEach(a => a.addEventListener('click', () => { dt.open = false; })); } }
</script>
</body>
</html>
'''

if __name__ == '__main__':
    main()
