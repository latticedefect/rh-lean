#!/usr/bin/env python3
"""scripts/unfoldview.py — write dag/viewer/unfold.html: one animation from the dot outward (Tom 2026-11-18: "can you have the cricle in the
middle and have it start to become a sphere and sphere 3 sphere 7 etc as well you might also want to make this a fully featured
antimation", "it the black hole/1 and the dimensions the spin axies and they at the edges that emerge and unfold", "Yes, own page").

The motion runs outward from the dot, the reverse of the jitterbug's collapse on the levels page:
  1 → C → H → O: the dot, then the line, then the triangle, driven by the record's Ricci flow run backwards (the level's two slowest
  modes, from intake/raw/plans_2026-11-18/d_motion/scratch/ricci_levels.json). The labels gain a dimension with the shape (F₂, F₂², F₂³:
  the imaginary units of C, H, O by Cayley–Dickson, spheres.py), and the circle in the middle grows into S¹ (6 Eisenstein units), S² (the
  octahedron, the Hopf base), S³ (24 Hurwitz units with their Hopf circles) and S⁷ (the 240 roots of E₈ as Hurwitz pairs, in their
  Coxeter-plane picture, coloured by the 10 Hopf fibres of hopf_e8/HopfE8.lean).
  Then the stacked triangle opens to the tetrahedron and the octahedron along the joint-shut path of jitterbug_fold.json (a computed path,
  one of many; triangles pass through each other, fold_check.py), and the jitterbug's formula opens the octahedron through the icosahedron
  to the cuboctahedron, whose 12 points are S²'s kissing configuration.
Everything but the keyframes and the flow rates is computed in the browser from its definition: pictures, not receipts, not statuses.
Statuses on the Lean card come from dag/routes.jsonl (sealed) and dag/intake_graph.jsonl (intake). Standard library only."""
import html, json, os, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import receiptlib as RL  # noqa: E402

P = RL.P
D_MOTION = 'intake/raw/plans_2026-11-18/d_motion'
FOLD = f'{D_MOTION}/scratch/jitterbug_fold.json'
RICCI = f'{D_MOTION}/scratch/ricci_levels.json'
NAMES = ['Thermo47.eunits_card', 'Thermo47.D3_min_eq_cuboct', 'Thermo47.octahedron_card', 'RH.Connect.Octavians.product_on_lines',
         'RH.Connect.Octavians.fano_aut_card', 'RH.Connect.Octavians.Omega_e8_distribution', 'RH.DLadder.thetaE8MF_eq_E4',
         'RH.EisensteinPoint.rungM_eq_eisL', 'RH.Connect.E8Fold.golden_split', 'RH.SheetSwap.sheets_goldE8',
         'RH.Thesis.RicciBrandt167.ricci_flow_tendsto_167', 'RH.KerrComplexTime.foldKerr_horizons', 'RH.FoldOrbits.threeAxes_merge_iff',
         'RH.WalkAngle.magic_angle', 'RH.HornWick.Ladder.order_ladder', 'RH.HopfE8.e8_roots_eq', 'RH.HopfE8.fibres_spec']


def main():
    F = json.load(open(P(*FOLD.split('/')), encoding='utf-8'))
    R = json.load(open(P(*RICCI.split('/')), encoding='utf-8'))
    r6 = lambda fr: [[round(v, 6) for v in tri] for tri in fr]
    blob = {'fold': {'path': FOLD, 'signs': F['signs'], 'free': F['stage1']['free'], 's1': [r6(f) for f in F['stage1']['frames']],
                     's2': [r6(f) for f in F['stage2']['frames']]},
            'ricci': {'path': RICCI, 'gap': R['gap'], 'levels': [{'q': L['q'], 'n': L['n'], 'lam1': L['lam1'], 'lam2': L['lam2']}
                                                                  for L in R['levels'] if L['lam2'] is not None]}}
    card = '<div class="card leancard">' + ''.join(f'<div class="ctx">{RL.stmt(n)}</div>' for n in NAMES) + '</div>'
    body = f'''
<style>
.stage{{position:relative;background:var(--panel);border:1px solid var(--line);border-radius:10px;overflow:hidden}}
.stage canvas{{display:block;width:100%;height:auto;cursor:grab;touch-action:none}}
.stage:fullscreen{{display:flex;flex-direction:column;justify-content:center;background:var(--bg)}}
.stage:fullscreen canvas{{max-height:100vh;object-fit:contain}}
.chap{{position:absolute;left:12px;top:10px;font:650 15px/1.3 var(--mono);color:var(--ink);pointer-events:none}}
.chap small{{display:block;font:12px/1.4 var(--sans,inherit);color:var(--muted);max-width:60ch}}
.tl{{display:flex;align-items:center;gap:10px;margin:10px 0 6px;flex-wrap:wrap}}
.tl input[type=range]{{flex:1;min-width:220px;accent-color:var(--ink)}}
.chips{{display:flex;flex-wrap:wrap;gap:4px;margin:4px 0 8px}}
.chips button{{font:12.5px var(--mono);padding:3px 8px;border:1px solid var(--line);background:var(--panel);color:var(--ink);border-radius:6px;cursor:pointer}}
.chips button.on{{background:var(--ink);color:var(--bg)}}
.toggles{{display:flex;flex-wrap:wrap;gap:6px;align-items:center}}
.leancard .ctx{{margin:5px 0}}
.kv{{display:grid;grid-template-columns:auto 1fr;gap:2px 12px;font-size:13px}}
.kv span{{color:var(--muted)}}
.kv b{{font-family:var(--mono);font-weight:600}}
</style>
<section id="anim-s">
  <h2>From the dot outward</h2>
  <p class="lede">The jitterbug of the levels page, run the other way: from the dot outward. The dot is the real unit 1. A line grows out
  of it, then a triangle, by the record's Ricci flow run backwards: the chosen Brandt level's slowest mode λ₁ opens the line and the next,
  λ₂, raises the apex. With each new dimension the labels gain one. The dot's one bit is the unit i of C, the line's 10, 01, 11 are i, j, k
  of H, and the triangle's 7 Fano points are the octonion units (e_a e_b = ±e_(a⊕b), the Cayley–Dickson doubling). In the middle the
  circle grows with them, through the unit spheres and their kissing points: S¹ with 6 Eisenstein units, S² with the octahedron, S³ with the
  24 Hurwitz units on their Hopf circles, and S⁷ with the 240 roots of E₈ in their Coxeter-plane picture, coloured by the 10 Hopf fibres of
  24. Then the stacked triangle opens to the tetrahedron and the octahedron, along the computed joint-shut path. Last, Fuller's formula
  opens the octahedron through the icosahedron to the cuboctahedron, whose 12 points are S²'s kissing configuration.</p>
  <p class="note">What each part is: the spheres, their kissing points, the Hopf fibres, the codes and Fuller's jitterbug are exact. The
  flow's rates are the record's H = (3I − B)D at the chosen level. The fold from the stack to the octahedron is a computed path, one of many,
  and triangles pass through each other along it (fold_check.py). Putting the flow's modes on the corners, and reading the dot as the black
  hole and the corners as spin axes, is this page's picture, not a Lean statement. Drag to turn the view, use the wheel to zoom, and
  double-click to reset.</p>
  <div class="stage" id="stage"><canvas id="cv"></canvas><div class="chap" id="chap"></div></div>
  <div class="tl"><button class="btn" id="play" type="button">Play</button><button class="btn" id="restart" type="button">Restart</button>
    <input id="tl" type="range" min="0" max="1000" step="1" value="0" aria-label="timeline">
    <select id="speed" class="btn" aria-label="speed"><option value="0.5">½×</option><option value="1" selected>1×</option><option value="2">2×</option><option value="4">4×</option></select>
    <button class="btn" id="fs" type="button">Fullscreen</button></div>
  <div class="chips" id="chips"></div>
  <div class="toggles"><button class="btn on" id="t-edge" type="button">Edges</button><button class="btn on" id="t-lab" type="button">Labels</button>
    <button class="btn on" id="t-hole" type="button">Hole</button><button class="btn on" id="t-fib" type="button">Hopf fibres</button>
    <button class="btn" id="t-trace" type="button">Trace</button><button class="btn on" id="t-rot" type="button">Turn</button>
    <label class="note" style="margin:0 0 0 8px">flow at level <select id="lev" class="btn"></select></label></div>
  <div class="toggles" style="margin-top:6px"><label class="note" style="margin:0">hole <select id="holesel" class="btn"><option value="auto" selected>auto (follows the chapters)</option>
      <option value="S1">S¹: 6 Eisenstein units</option><option value="S2">S²: the octahedron, the Hopf base</option><option value="S3">S³: 24 Hurwitz units</option><option value="S7">S⁷: 240 roots of E₈</option></select></label>
    <label class="note" style="margin:0 0 0 8px">roots coloured by <select id="colsel" class="btn"><option value="rings" selected>their ring in the 1/φ sheet</option><option value="fibres">their Hopf fibre</option><option value="plain">one colour</option></select></label>
    <label class="note" style="margin:0 0 0 8px">swap angle β <input id="beta" type="range" min="0" max="360" step="1" value="0" style="vertical-align:middle;accent-color:var(--ink)"> <b id="betav" class="mono">0°</b></label>
    <span class="note" style="margin:0 0 0 8px">0° and 180°: the 1/φ sheet; 90° and 270°: the −φ sheet</span></div>
  <p class="note" style="margin:4px 0 0">keys: space plays, ← → step, 1–6 chapters</p>
  <div class="grid2" style="margin-top:12px"><div class="card" id="facts"></div><div class="card" id="hole"></div></div>
</section>
<section id="lean-s">
  <h2>The record</h2>
  <p class="lede">The statements these pictures stand on. The jitterbug's equation x² − xy + y² = 1 is the Eisenstein norm; the dot,
  line and triangle labels are the Cayley–Dickson units (spheres.py); the S⁷ fibres are HopfE8's (intake); the flow's rate is proved at 167
  and measured at every level (ricci_levels.py). Quick tests in <span class="mono">{D_MOTION}/scratch/</span>; notes in
  <span class="mono">{D_MOTION}/NOTES.md</span>.</p>
  {card}
</section>
'''
    footer = (f'Generated by <span class="mono">scripts/unfoldview.py</span> with <span class="mono">scripts/unfoldview.js</span>. Keyframes: '
              f'<span class="mono">{FOLD}</span>; flow rates: <span class="mono">{RICCI}</span>. Everything else is computed in the browser from its '
              f'definition: pictures, not receipts, not statuses. Statuses: <span class="mono">dag/routes.jsonl</span> and '
              f'<span class="mono">dag/intake_graph.jsonl</span>.')
    out = RL.page('unfold.html', 'Unfold: from the dot to S⁷', [('anim-s', 'Animation'), ('lean-s', 'Record')], body, footer, blob,
                  open(P('scripts', 'unfoldview.js'), encoding='utf-8').read())
    with open(P('dag', 'viewer', 'unfold.html'), 'w', encoding='utf-8') as f:
        f.write(out)
    print(f'unfold.html: {len(blob["fold"]["s1"])} + {len(blob["fold"]["s2"])} keyframes, {len(blob["ricci"]["levels"])} flow levels, '
          f'{len(NAMES)} statements on the card; {len(out) // 1024} KB')


if __name__ == '__main__':
    main()
