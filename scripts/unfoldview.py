#!/usr/bin/env python3
"""scripts/unfoldview.py — write dag/viewer/unfold.html: the derived pieces only (Tom 2026-11-18: "I just don't think its done geometrically
and mathetmically I think you're just showing me what you think I want to see", "Yes, derived only", "no the swap is part of the motiion of
th ejittbug", "and e8 the roots should follow it", "and the swp of the roots of the e series", "no it goes by [sevens] if you look at the e8
diagrams and sheet swaps", "and where is my torus").

Each panel is one construction computed in the browser from its definition. Where a picture needs a choice (a projection, an embedding),
the panel says which.
  0. One picture (Tom: "it should be one picture geometrically going from 0 dimensions to 36 and its doing a swap at every step trandstion as
     the math says", "the steps are a 1/4 a turn", "Build it"): one clock D from 0 to 36. In E₈ it is Σ^D, Σ a Weyl element carrying the plane
     of exponent m to that of 7m (order 8: it swaps the golden sheets, Σ² is a quarter turn that keeps them, Σ⁴ = −I); the jitterbug is at its
     icosahedron at even D and its great icosahedron at odd D; e^{iπD/4} and e^{iπD/6} are the quarter and sixth turns per weight; at even D
     the level-one forms of weight D/2; at D = 8, 16, 24, 32 the even self-dual lattices.
  1. The jitterbug's full turn: x = cos t + sin t/√3, y = 2 sin t/√3 runs once round x² − xy + y² = 1 (the Eisenstein norm). The motion is
     rigid at every t, passes the 6 units (cuboctahedron, octahedron), and crosses between the two roots y± of y² − xy + (x² − 1) = 0 where
     they meet (t = 30°, 210°). The swap (x, y) ↦ (x, x − y) is t ↦ 60° − t.
  2. The swap of roots in three quadratics: the jitterbug's (y), the E-series fold rung's (r² − (D/2) r + (D − 1)/4, roots ½ and
     (D − 1)/2, RH.FoldOrbits.rungRefl_axes, rungM_eq_eisL), and E₈'s golden one (λ² + λ − 1, roots 1/φ, −φ, swapped by sigma).
  3. E₈: the Coxeter element W, its exponents in the two golden sheets (parExp, perpExp; ×7 swaps them, RH.SheetSwap.seven_swaps_exps),
     the ring pictures in the planes of exponents 1 and 7, W stepping the roots (12° and 84°), and each W-orbit as a (1, 7) curve on a torus.
  4. The spheres S¹, S², S³, S⁷ with their kissing points and Hopf fibres.
  5. The Cayley–Dickson units of C, H, O.
  6. The record's Ricci flow on a Brandt level (Definitions/Def_RH_Tower_FillM8.lean through scripts/cuspview.py).
Statuses on the Lean card come from dag/routes.jsonl (sealed) and dag/intake_graph.jsonl (intake). Standard library only."""
import json, os, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import receiptlib as RL  # noqa: E402

P = RL.P
D_MOTION = 'intake/raw/plans_2026-11-18/d_motion'
RICCI = f'{D_MOTION}/scratch/ricci_levels.json'
NAMES = ['Thermo47.eunits_card', 'Thermo47.D3_min_eq_cuboct', 'Thermo47.octahedron_card', 'RH.FoldOrbits.rungRefl_axes',
         'RH.FoldOrbits.threeAxes_merge_iff', 'RH.EisensteinPoint.rungM_eq_eisL', 'RH.KerrComplexTime.foldKerr_horizons',
         'RH.SheetSwap.exps_disjoint', 'RH.SheetSwap.exps_are_units', 'RH.SheetSwap.seven_swaps_exps', 'RH.SheetSwap.sheets_goldE8',
         'RH.Connect.E8Fold.golden_split', 'RH.Connect.E8Fold.two_shells', 'RH.Connect.E8Fold.c5_roots_orbits', 'RH.Connect.E8Fold.c6_roots_orbits',
         'RH.Connect.E8Fold.c10_roots_orbits', 'RH.Connect.E8Fold.c15_roots_orbits', 'RH.HopfE8.e8_roots_eq', 'RH.HopfE8.fibres_spec',
         'RH.Connect.Octavians.product_on_lines', 'RH.Thesis.RicciBrandt167.ricci_flow_gap_167']


def main():
    cwd = os.getcwd()
    os.chdir(RL.ROOT)
    import cuspview  # noqa: E402
    L, bad, _ = cuspview.levels()
    os.chdir(cwd)
    R = {r['q']: r for r in json.load(open(P(*RICCI.split('/')), encoding='utf-8'))['levels']}
    blob = {'levels': [{'q': l['q'], 'n': l['n'], 'B': l['B'], 'm': l['m'], 'lam1': R[l['q']]['lam1'] if l['q'] in R else None} for l in L]}
    card = '<div class="card leancard">' + ''.join(f'<div class="ctx">{RL.stmt(n)}</div>' for n in NAMES) + '</div>'
    body = f'''
<style>
.cv3{{display:block;width:100%;height:auto;background:var(--panel);border:1px solid var(--line);border-radius:10px;cursor:grab;touch-action:none}}
.kv{{display:grid;grid-template-columns:auto 1fr;gap:2px 12px;font-size:13px}}
.kv span{{color:var(--muted)}}
.kv b{{font-family:var(--mono);font-weight:600}}
.leancard .ctx{{margin:5px 0}}
table.cd{{border-collapse:collapse;font:12px var(--mono);margin:6px 0}}
table.cd td,table.cd th{{border:1px solid var(--line);padding:2px 6px;text-align:center}}
table.cd th{{color:var(--muted);font-weight:600}}
.grid3q{{display:grid;grid-template-columns:repeat(auto-fit,minmax(260px,1fr));gap:12px}}
.onegrid{{display:grid;grid-template-columns:2fr 1fr;gap:12px}}
@media (max-width:820px){{.onegrid{{grid-template-columns:1fr}}}}
</style>
<section id="intro-s">
  <h2>Only what is derived</h2>
  <p class="lede">The first section puts the pieces on one clock, D from 0 to 36. The panels after it are the pieces, each computed here from
  its definition. Where a picture needs a choice (a projection to the screen, or how a torus sits in space) the panel says which. Links are made
  only where they are equalities. The jitterbug's two roots at the icosahedron are E₈'s golden pair. Its swap from icosahedron to great
  icosahedron is E₈'s sheet swap on a vertex figure. Both are σ: √5 ↦ −√5. The earlier staged
  animation, and the readings it carried, are listed in <span class="mono">{D_MOTION}/NOTES.md</span>.</p>
</section>
<section id="one-s">
  <h2>One picture: the clock D, the sheet swap in E₈, the jitterbug, the forms</h2>
  <p class="lede">One number D runs from 0 to 36 and everything here moves with it. In E₈ it is Σᴰ. Σ is a Weyl element (it maps the 240
  roots to roots) that carries the plane of each exponent m of W to the plane of 7m: the record's swap by sevens (seven_swaps_exps), made a
  rotation of ℝ⁸. So Σ swaps the golden sheets. At every odd D the roots that formed the inner 600-cell lie on the outer shell, and the red
  root's vertex figure is a great icosahedron. Σ² is a quarter turn (eigenvalues ±i) that keeps the sheets, Σ⁴ = −I and Σ⁸ = 1. No Weyl
  element of order 4 swaps the sheets (every lift of the four sheet-swapping maps is checked below), so a quarter turn is two steps with
  the swap at the step between. Between integers the roots move by e^(DX), X the logarithm of Σ, which is unique because Σ has no real
  eigenvalue. The jitterbug is at its icosahedron at even D and at its great icosahedron at odd D, which is the same swap σ: √5 ↦ −√5.
  Between, it runs its own curve through the cuboctahedron, the point where its two roots meet (at half-integer D) and the octahedron, at
  constant angular speed; the speed is the picture's choice. Below the pictures: e^(iπD/4) is an eigenvalue of Σᴰ and the quarter turn per
  weight at τ = i, which for a lattice of rank D is its theta multiplier. It is 1 exactly at D = 0, 8, 16, 24, 32, where even self-dual
  lattices exist. e^(iπD/6) is the sixth turn per weight at ω, the jitterbug's Eisenstein point. At even D the card lists the level-one forms
  of weight D/2 and where they must vanish. The three pictures turn together when dragged.</p>
  <div class="controls"><div class="ctl"><label for="oD">D = <b id="oDv"></b></label><input id="oD" type="range" min="0" max="36" step="0.01" value="0"></div>
    <button class="btn" id="oprev" type="button">◀ step</button><button class="btn" id="oplay" type="button">Play 0 → 36</button><button class="btn" id="onext" type="button">step ▶</button></div>
  <div class="onegrid"><div class="chart"><h4>E₈: the 240 roots under Σᴰ, seen in the golden sheet (blue: the inner 600-cell at D = 0; orange: the outer one)</h4><canvas class="cv3" id="o8"></canvas></div>
    <div><div class="chart"><h4>The jitterbug</h4><canvas class="cv3" id="oj"></canvas></div><div class="chart" style="margin-top:10px"><h4>E₈'s vertex figure: the red root's 12 neighbours</h4><canvas class="cv3" id="ov"></canvas></div></div></div>
  <div class="chart" id="ostrip" style="margin:10px 0"></div>
  <div class="card" id="ofacts"></div>
  <p class="lede" style="font-size:13px">Choices in the pictures: the E₈ view is the Coxeter plane (horizontal) with the first axis of the plane of exponent 11 (vertical); the
  vertex figure is drawn in the frame that Gram–Schmidt makes from the sheet's axes, scaled to radius 1; Σ is the first of the ten order-8 lifts of ×7 found
  (they differ by powers of W).</p>
</section>
<section id="jit-s">
  <h2>1. The jitterbug's full turn, and its two roots</h2>
  <p class="lede">Twelve points (0, ±x, ±y) and their cyclic shifts. The 8 triangles (0, e₂x, e₃y), (e₁y, 0, e₃x), (e₁x, e₂y, 0) have sides
  √(2(x² − xy + y²)), rigid with sides √2 exactly on the curve x² − xy + y² = 1 (the Eisenstein norm, RH.Lattice.ThermoPacking.enorm).
  With x = cos t + sin t/√3, y = 2 sin t/√3 the curve is run once round, so the motion is rigid for every t. It passes the 6 integer points
  (Thermo47.eunits_card): the cuboctahedron at t = 60° and 240° (D₃'s minimal vectors) and the octahedron at 0°, 120°, 180°, 300° (Z³'s first
  shell). Fuller's jitterbug is the arc from 60° to 120°. Over each x the curve gives the two roots y± of y² − xy + (x² − 1) = 0. The motion
  crosses from one root to the other where they meet, at t = 30° and 210° (4 − 3x² = 0). The swap (x, y) ↦ (x, x − y) exchanges the roots;
  on the turn it is t ↦ 60° − t. With tetrahedral symmetry the whole jitterbug comes from the corner P of one triangle, and it is rigid with every
  joint shut exactly when P lies on both cylinders of radius √(2/3) around (1, 1, 1) and (1, −1, −1). They meet in two ellipses: the twist
  above, and P = (cos u, sin u/√3, −sin u/√3), which passes the doubled tetrahedron (u = 60°) and four doubled faces of the octahedron
  (u = 0°). The two ellipses meet where every triangle passes through the centre (twist 150° and 330°). Choose the other ellipse there to
  go on to the tetrahedron. No other tetrahedrally symmetric rigid motion exists, so nothing symmetric goes below the tetrahedron.</p>
  <div class="grid2"><div class="chart"><canvas class="cv3" id="j3"></canvas>
      <div class="controls" style="margin:8px 0 0"><div class="ctl"><label for="jt">t = <b id="jtv"></b></label><input id="jt" type="range" min="0" max="360" step="0.05" value="60"></div>
        <div class="ctl"><label for="jbr">ellipse</label><select id="jbr" class="btn"><option value="twist">the twist, x² − xy + y² = 1</option><option value="tet">the tetrahedral one, p² + 3s² = 1</option></select></div>
        <button class="btn" id="jplay" type="button">Turn</button><button class="btn" id="jsw" type="button">Show the swap partner</button></div>
      <div class="controls" id="jstops" style="margin:4px 0 0"></div></div>
    <div class="chart"><h4>The curve and its two roots</h4><div id="jcurve"></div><div class="card" id="jfacts" style="margin:8px 0 0"></div></div></div>
</section>
<section id="quad-s">
  <h2>2. The swap of the roots, three times</h2>
  <p class="lede">Three quadratics, each with two roots whose sum is fixed, so each root goes to the other by the same reflection. The
  jitterbug's at the current x of panel 1. The fold rung's, whose roots are the two axes ½ and (D − 1)/2 of the Eisenstein L-function of
  the E-series (RH.EisensteinPoint.rungM_eq_eisL; RH.FoldOrbits.rungRefl_axes; they meet only at D = 2, threeAxes_merge_iff; they are the
  Kerr horizons r₋ and r₊, foldKerr_horizons). And E₈'s golden one, whose roots are the eigenvalues of the two sheets (panel 3).</p>
  <div class="controls"><div class="ctl"><label for="qd">D = <b id="qdv"></b></label><input id="qd" type="range" min="1" max="36" step="0.01" value="8"></div></div>
  <div class="grid3q" id="quads"></div>
</section>
<section id="e8-s">
  <h2>3. E₈: the two sheets, the swap by sevens, and the torus</h2>
  <p class="lede">W is a Coxeter element of the 240 roots (the product of the 8 simple reflections for a generic direction). It has order 30,
  and its eigenvalues are e^(2πik/30) for the exponents k = 1, 7, 11, 13, 17, 19, 23, 29. G = W⁶ + W²⁴ has eigenvalues 1/φ and −φ (golden_split).
  The exponents with G = 1/φ are parExp = {{1, 11, 19, 29}} and those with −φ are perpExp = {{7, 13, 17, 23}} (exps_disjoint, exps_are_units).
  Multiplication by 7 mod 30 sends each set onto the other (seven_swaps_exps): the sheet swap goes by sevens. On the plane of exponent 1
  (the Coxeter plane) W turns by 12°; on the plane of exponent 7 it turns by 84°. Each root's W-orbit, read in both planes at once, lies on
  a torus and winds (1, 7).</p>
  <div class="controls"><div class="ctl"><label for="wk">steps of W: k = <b id="wkv"></b></label><input id="wk" type="range" min="0" max="30" step="0.01" value="0"></div>
    <button class="btn" id="wfollow" type="button">Follow the jitterbug's turn</button>
    <div class="ctl"><label for="wring">orbit on the torus</label><select id="wring" class="btn"><option value="all">all 8 rings</option></select></div></div>
  <div class="grid2"><div class="chart"><h4>Plane of exponent 1 (sheet 1/φ)</h4><div id="e8u"></div></div><div class="chart"><h4>Plane of exponent 7 (sheet −φ)</h4><div id="e8w"></div></div></div>
  <div class="grid2"><div class="chart"><h4>The torus: angle in plane 1 around, angle in plane 7 through</h4><canvas class="cv3" id="tor"></canvas></div><div class="card" id="e8facts"></div></div>
</section>
<section id="sph-s">
  <h2>4. The spheres and their kissing points</h2>
  <p class="lede">The most points one radius apart on each unit sphere, and the Hopf fibrations they carry. S¹: the 6 Eisenstein units.
  S²: the 12 cuboctahedron vertices. S³: the 24 Hurwitz units, a group. S⁷: the 240 roots of E₈ as pairs of Hurwitz quaternions (a, b) of
  total norm 2 (intake HopfE8.e8_roots_eq). Hopf maps: z ↦ z², q ↦ q i q̄, (a, b) ↦ (N(a) − N(b), 2ab̄) (HopfE8.fibres_spec).</p>
  <div class="controls"><div class="ctl"><label for="ssel">sphere</label><select id="ssel" class="btn"><option value="1">S¹</option><option value="2">S²</option><option value="3" selected>S³</option><option value="7">S⁷</option></select></div>
    <button class="btn on" id="sfib" type="button">Hopf fibres</button></div>
  <div class="grid2"><div class="chart"><canvas class="cv3" id="s3d"></canvas></div><div class="card" id="sfacts"></div></div>
</section>
<section id="cd-s">
  <h2>5. The units of C, H and O</h2>
  <p class="lede">Doubling, (a, b)(c, d) = (ac − d̄b, da + bc̄), builds C, H, O from the reals. With basis e_a for a in F₂^m, the product of two
  basis units is ± the unit at a ⊕ b. So the imaginary units are the nonzero vectors of F₂^m: 1 for C, 3 for H, 7 for O. In O the units on a
  line {{a, b, a ⊕ b}} span, with 1, a copy of H (RH.Connect.Octavians.product_on_lines).</p>
  <div class="controls"><div class="ctl"><label for="cdm">algebra</label><select id="cdm" class="btn"><option value="1">C</option><option value="2">H</option><option value="3" selected>O</option></select></div></div>
  <div class="grid2"><div class="chart"><div id="cdtab"></div></div><div class="chart"><h4>The lines {{a, b, a ⊕ b}}</h4><div id="fano"></div><div class="card" id="cdfacts" style="margin:8px 0 0"></div></div></div>
</section>
<section id="flow-s">
  <h2>6. The Ricci flow on a Brandt level</h2>
  <p class="lede">The record's flow is x ↦ x − dt·H x with H = (3I − B)D: B is T₂ on the level's supersingular classes and D = diag(w) holds
  the Eichler weights (RH.Thesis.RicciClip). It fixes the photon 1/w and shrinks every other direction. Lean proves the rate 3 − 2√2 at level
  167 (ricci_flow_gap_167). Here H is built from the level's Lean data, its eigenvalues are computed (Jacobi), and the flow is run from a
  fixed start; the distance to the photon line is drawn against the bound (1 − dt(3 − 2√2))^N |x|.</p>
  <div class="controls"><div class="ctl"><label for="flev">level q</label><select id="flev" class="btn"></select></div></div>
  <div class="grid2"><div class="chart"><h4>The spectrum of H</h4><div id="fspec"></div></div><div class="chart"><h4>Distance to the photon line</h4><div id="fdist"></div></div></div>
  <div class="card" id="ffacts"></div>
</section>
<section id="lean-s">
  <h2>The record</h2>
  <p class="lede">The statements the panels stand on.</p>
  {card}
</section>
'''
    footer = ('Generated by <span class="mono">scripts/unfoldview.py</span> with <span class="mono">scripts/unfoldview.js</span>. Brandt levels: '
              '<span class="mono">Definitions/Def_RH_Tower_FillM8.lean</span> through <span class="mono">scripts/cuspview.py</span>. Everything else is computed '
              'in the browser from its definition. Statuses: <span class="mono">dag/routes.jsonl</span> and <span class="mono">dag/intake_graph.jsonl</span>.')
    out = RL.page('unfold.html', 'Derived: the jitterbug, the swaps, E₈', [('one-s', 'One picture'), ('jit-s', 'Jitterbug'), ('quad-s', 'Swaps'), ('e8-s', 'E₈ and torus'),
                                                                             ('sph-s', 'Spheres'), ('cd-s', 'C H O'), ('flow-s', 'Flow'), ('lean-s', 'Record')],
                  body, footer, blob, open(P('scripts', 'unfoldview.js'), encoding='utf-8').read())
    with open(P('dag', 'viewer', 'unfold.html'), 'w', encoding='utf-8') as f:
        f.write(out)
    print(f'unfold.html: {len(blob["levels"])} Brandt levels (rejected {len(bad)}), {len(NAMES)} statements; {len(out) // 1024} KB')


if __name__ == '__main__':
    main()
