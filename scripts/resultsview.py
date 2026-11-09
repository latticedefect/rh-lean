#!/usr/bin/env python3
"""scripts/resultsview.py — write dag/viewer/results.html, the intake results of 2026-11-08 read against the Kerr, RH and E8
pictures of the other pages.

Three pictures and a table: level 3 on the ladder of levels (with the steps of its kernel proof and its margin), the strip of
rung D drawn as a Kerr hole with a movable test zero (the mode map, the photon, helicity), and a level slider on which the prime
orbits switch on as the window widens (the Weil form as a Hodge index). Statuses of DAG statements come from dag/routes.jsonl.
Intake results are named with the axiom line of their recorded `lake env lean` output (the .out beside each file); the level-3
theorem is read from routes.jsonl when it is there and from its intake file otherwise. Numbers come from the receipts named.
ζ's zeros, the Hecke values and the orbit weights are computed in the browser (float64): pictures of the definitions, not
receipts and not statuses. No library: HTML, CSS and JS inline. Run from the repo root with /usr/bin/python3."""
import json, os, re
from fractions import Fraction

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
P = lambda *a: os.path.join(ROOT, *a)

I = 'intake/raw/plans_2026-11-08'
L3 = 'RH.LevelThree.KernelBlock.pfLevel_three_kernel'
L3_FILE = f'{I}/level_three/kernel_block/KernelBlock/LevelThree.lean'
NAMED = [
    'RH.Stitch.riemannHypothesis_of_widen_core', 'RH.Stitch.TransferStep.widen_core', 'RH.Stitch.TransferStep.widen_core_iff',
    'RH.Stitch.B2.photonFree_le_two', 'RH.Thesis.Transfer.pfLevel_mono', 'RH.Thesis.PhotonFree.photonFree_iff_rh',
    'RH.Hodge.weil_hodgeHyp_iff_index_le_one', 'RH.E8Hodge.lattice_hodge_index', 'RH.E8Hodge.lattice_signature_1_9',
    'RH.DLadder.ZE8_eq_zeta', 'RH.DimensionCollapse.rh_iff_e8Lines', 'RH.FoldOrbits.re_rungRefl', L3,
]
INTAKE = {
    'RH.KerrModeMap.omega_real_iff': f'{I}/kerr_superradiance/ModeMap',
    'RH.KerrModeMap.hecke_eq_cos': f'{I}/kerr_superradiance/ModeMap',
    'RH.KerrModeMap.omega_photon': f'{I}/kerr_superradiance/ModeMap',
    'RH.KerrSuperradiance.omegaH_rung': f'{I}/kerr_superradiance/Superradiance',
    'RH.KerrSuperradiance.not_superradiant_anti': f'{I}/kerr_superradiance/Superradiance',
    'RH.WardSpectral.spectral_iff_rh': f'{I}/kerr_superradiance/WardSpectral',
    'RH.PhotonRow.zetaZero_heckeEig_ne_photon': f'{I}/connes_quadratic/PhotonRow',
    'RH.Helicity.rh_iff_no_antiAligned': f'{I}/connes_quadratic/Helicity',
    'RH.KnotsPrimes.primeComb_eq_orbits': f'{I}/knots_primes/KnotsPrimes',
    'RH.KnotsPrimes.orbit_weight': f'{I}/knots_primes/KnotsPrimes',
}
WB = 'compute/receipts/2026-11-01_widen_budget'
KB = 'compute/receipts/2026-11-08_kernel_block_entries'


def verdict(rec):
    with open(P(rec, 'RESULTS.md'), encoding='utf-8') as f:
        m = re.search(r'VERDICT:\s*([A-Za-z]+)', f.read())
    return m.group(1) if m else None


def lam(path, n, J, comb):
    with open(P(path), encoding='utf-8') as f:
        rows = [json.loads(l) for l in f if l.strip()]
    hit = [r for r in rows if r['n'] == n and r['J'] == J and r['comb'] == comb]
    assert hit, (path, n, J, comb)
    return float(hit[0]['lam_n'])


def main():
    with open(P('dag', 'routes.jsonl'), encoding='utf-8') as f:
        R = {r['name']: r for r in (json.loads(l) for l in f if l.strip())}
    nodes = {n: {'o': R[n]['open'], 'd': R[n]['door'], 'e': R[n]['equiv'], 'l': R[n]['live'], 'ro': R[n]['reaches_open'],
                 'c': R[n]['concl']} for n in NAMED if n in R}
    missing = [n for n in NAMED if n not in R and n != L3]
    intake = {}
    for n, stem in INTAKE.items():
        with open(P(stem + '.out'), encoding='utf-8') as f:
            m = re.search(r"'" + re.escape(n) + r"' depends on axioms: (\[[^\]]*\])", f.read())
        intake[n] = {'f': stem + '.lean', 'ax': m.group(1) if m else None}
    with open(P(L3_FILE), encoding='utf-8') as f:
        assert re.search(r'theorem pfLevel_three_kernel\s*:\s*RH\.Thesis\.Transfer\.PFLevel 3', f.read()), L3_FILE
    with open(P(KB, 'data', 'entries.json'), encoding='utf-8') as f:
        E = json.load(f)
    kb = {'J': E['params']['J'], 'T': E['params']['T'], 'lam': float(Fraction(E['params']['LAM'])),
          'lmin': E['lambda_min_Bhat'], 'slack': E['gershgorin_slack_min'], 'dmin': E['defect_min'], 'dmax': E['defect_max'],
          'closes': E['certificate_closes'], 'rec': KB, 'verdict': verdict(KB)}
    wb = {'l2': lam(f'{WB}/data/widen_budget.jsonl', 2, 80, '1'), 'l3': lam(f'{WB}/data/widen_budget.jsonl', 3, 80, '1'),
          'l3c': lam(f'{WB}/data/control_comb101.jsonl', 3, 80, '101/100'), 'rec': WB, 'verdict': verdict(WB)}
    blob = json.dumps({'nodes': nodes, 'intake': intake, 'L3': L3, 'L3file': L3_FILE, 'kb': kb, 'wb': wb},
                      ensure_ascii=False, separators=(',', ':')).replace('</', '<\\/')
    out = P('dag', 'viewer', 'results.html')
    with open(out, 'w', encoding='utf-8') as f:
        f.write(TEMPLATE.replace('/*__DATA__*/', blob))
    na = sum(1 for v in intake.values() if v['ax'])
    print(f'resultsview: {len(nodes)} DAG statements found, missing: {missing or "none"}; level 3 '
          f'{"in routes.jsonl" if L3 in R else "from intake"}; {na}/{len(intake)} intake axiom lines; '
          f'receipts {KB.split("/")[-1]} {kb["verdict"]}, {WB.split("/")[-1]} {wb["verdict"]}; '
          f'wrote dag/viewer/results.html ({os.path.getsize(out) // 1024} KB)')


TEMPLATE = r'''<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>New results</title>
<style>
:root{
  --bg:#f7f7f5; --panel:#ffffff; --ink:#1d1f23; --muted:#62666e; --line:#d9dad6; --soft:#eeeeea; --grid:#e6e6e2;
  --accent:#2a5bd7; --open:#c2410c; --open-bg:#fff1e8; --sealed:#2f7d4f; --sealed-bg:#ecf6ef;
  --door:#2a5bd7; --equiv:#7c3aed; --equiv-bg:#f3edff; --live:#b7791f; --live-bg:#fff7e3;
  --hz:#1d9e75; --orb:#ba7517; --test:#d85a30;
  --mono:ui-monospace,SFMono-Regular,Menlo,Consolas,"DejaVu Sans Mono",monospace;
  --sans:-apple-system,BlinkMacSystemFont,"Segoe UI",Inter,Roboto,Helvetica,Arial,sans-serif;
}
@media (prefers-color-scheme: dark){
  :root:not([data-theme="light"]){
    --bg:#15171a; --panel:#1d2024; --ink:#e6e7e9; --muted:#9aa0a8; --line:#33373d; --soft:#25282d; --grid:#2a2d32;
    --accent:#7aa2ff; --open:#ff9b6a; --open-bg:#3a2419; --sealed:#6fcf97; --sealed-bg:#1b2d22;
    --door:#7aa2ff; --equiv:#b794f6; --equiv-bg:#2a2140; --live:#f2c35b; --live-bg:#33290f;
    --hz:#5dcaa5; --orb:#ef9f27; --test:#f0997b;
  }
}
:root[data-theme="dark"]{
  --bg:#15171a; --panel:#1d2024; --ink:#e6e7e9; --muted:#9aa0a8; --line:#33373d; --soft:#25282d; --grid:#2a2d32;
  --accent:#7aa2ff; --open:#ff9b6a; --open-bg:#3a2419; --sealed:#6fcf97; --sealed-bg:#1b2d22;
  --door:#7aa2ff; --equiv:#b794f6; --equiv-bg:#2a2140; --live:#f2c35b; --live-bg:#33290f;
  --hz:#5dcaa5; --orb:#ef9f27; --test:#f0997b;
}
*{box-sizing:border-box}
html,body{margin:0;background:var(--bg);color:var(--ink);font:15px/1.55 var(--sans)}
a{color:var(--accent);text-decoration:none} a:hover{text-decoration:underline}
header{position:sticky;top:0;z-index:5;background:var(--panel);border-bottom:1px solid var(--line);padding:10px 16px;
  display:flex;flex-wrap:wrap;gap:6px 18px;align-items:center}
header h1{font-size:16px;margin:0;font-weight:650}
header nav{display:flex;gap:4px;flex-wrap:wrap}
header nav a{padding:4px 10px;border-radius:6px;color:var(--ink);font-size:14px}
header nav a:hover{background:var(--soft);text-decoration:none}
.spacer{flex:1}
main{max-width:1180px;margin:0 auto;padding:22px 16px 80px}
section{margin:0 0 44px}
h2{font-size:21px;margin:0 0 4px;font-weight:650;letter-spacing:-.01em}
.lede{color:var(--muted);margin:0 0 14px;max-width:860px}
.mono,code{font-family:var(--mono);font-size:12.5px}
.badge{display:inline-block;font-size:11.5px;font-weight:600;padding:1px 7px;border-radius:999px;margin:0 4px 0 0;
  border:1px solid transparent;vertical-align:1px;white-space:nowrap;font-family:var(--sans)}
.b-open{color:var(--open);background:var(--open-bg);border-color:var(--open)}
.b-sealed{color:var(--sealed);background:var(--sealed-bg)}
.b-rests{color:var(--open);border-color:var(--open)}
.b-live{color:var(--live);background:var(--live-bg);border-color:var(--live)}
.b-door{color:var(--door);border-color:var(--door)}
.b-equiv{color:var(--equiv);background:var(--equiv-bg)}
.b-intake{color:var(--live);border-color:var(--live)}
.b-missing{color:var(--muted);border-color:var(--muted)}
.ax{color:var(--muted);font-family:var(--mono);font-size:11.5px}
.card{background:var(--panel);border:1px solid var(--line);border-radius:12px;padding:14px 16px}
.chart{background:var(--panel);border:1px solid var(--line);border-radius:12px;padding:12px 14px 10px;min-width:0}
.chart svg{display:block;width:100%}
.grid-sp{display:grid;grid-template-columns:minmax(0,1fr) minmax(0,1.2fr);gap:14px;align-items:start}
@media (max-width:860px){.grid-sp{grid-template-columns:1fr}}
.rung{border:1px solid var(--line);border-left:4px solid var(--muted);border-radius:0;background:var(--panel);padding:10px 14px;margin:0 0 6px}
.rung.sealed{border-left-color:var(--sealed)} .rung.intake{border-left-color:var(--live)} .rung.open{border-left-color:var(--open)}
.rung b{display:block;font-size:15px} .rung span{color:var(--muted);font-size:13px}
.rung .refs{margin-top:4px}
.arrow{color:var(--muted);text-align:center;font-size:13px;margin:-2px 0 4px}
.step{border:1px solid var(--line);border-radius:10px;background:var(--panel);padding:8px 12px;margin:0 0 8px}
.step b{display:block;font-size:14px} .step span{color:var(--muted);font-size:13px}
.controls{display:flex;flex-wrap:wrap;gap:12px 28px;align-items:center;margin:12px 0}
.ctl{display:flex;flex-direction:column;gap:2px;min-width:240px;flex:1}
.ctl label{font-size:13px;color:var(--muted)}
.ctl label b{color:var(--ink);font-variant-numeric:tabular-nums;font-family:var(--mono);font-size:13px}
.ctl input[type=range]{width:100%;accent-color:var(--ink)}
.stats{display:grid;grid-template-columns:repeat(auto-fit,minmax(220px,1fr));gap:10px;margin:0 0 12px}
.stat{background:var(--panel);border:1px solid var(--line);border-radius:10px;padding:8px 14px;min-width:0}
.stat b{display:block;font-size:17px;font-weight:650;font-variant-numeric:tabular-nums;font-family:var(--mono)}
.stat span{color:var(--muted);font-size:12.5px}
.facts div{margin:6px 0;font-size:14px}
.tw{overflow-x:auto}
table.dict{border-collapse:collapse;font-size:13.5px;width:100%;min-width:760px}
table.dict th,table.dict td{border:1px solid var(--line);padding:6px 9px;text-align:left;vertical-align:top}
table.dict th{color:var(--muted);font-weight:600;background:var(--panel)}
table.dict td{background:var(--panel)}
footer{color:var(--muted);font-size:12.5px;border-top:1px solid var(--line);padding-top:12px}
</style>
</head>
<body>
<header>
  <h1>New results</h1>
  <nav><a href="#ladder-s">Level 3</a><a href="#kerr-s">Kerr rung</a><a href="#orbits-s">Prime orbits</a><a href="#dict-s">Dictionary</a></nav>
  <span class="spacer"></span>
  <nav><a href="math.html">RH as mathematics</a><a href="cusp.html">Photon and cusp</a><a href="zeros.html">Zeros</a><a href="holes.html">Holes</a><a href="brandt.html">Brandt joins</a><a href="geometry.html">Geometry</a><a href="kerr.html">Kerr</a><a href="flow.html">Flow</a><a href="index.html#/live">Statement graph →</a></nav>
</header>
<main>
<p class="lede">The intake of 2026-11-08 against the pictures of the other pages: what each result says in the Kerr, RH and E8
languages, and where it sits on the proof. Intake results are not in the DAG; each is named with the axiom line of its recorded
<span class="mono">lake env lean</span> output.</p>

<section id="ladder-s">
  <h2>Level 3 on the ladder</h2>
  <p class="lede">RH needs the Weil form to be non-negative on photon-free windows at every level. Levels up to 2 are sealed; the
  one open statement, <span class="mono">widen_core</span>, takes each level to the next. Level 3 is now proved with no hypothesis,
  through the steps on the right. It is one rung: each level needs its own certificate.</p>
  <div class="grid-sp"><div id="ladder"></div><div id="chain"></div></div>
  <div class="stats" id="margin" style="margin-top:12px"></div>
</section>

<section id="kerr-s">
  <h2>The strip as a Kerr rung</h2>
  <p class="lede">Rung D read as a Kerr hole with M = D/4 and a = √(D − 1)/2: its inner horizon is the critical line Re w = ½,
  its outer horizon Re w = (D − 1)/2 carries ζ's copy, and the flip w ↦ D/2 − w swaps them (D = 8 is E8, whose spectrum is
  ζ(w)ζ(w − 3)). Move δ to see what an off-line zero would be on each side of the dictionary.</p>
  <div class="chart"><svg id="kz" viewBox="0 0 680 345"></svg></div>
  <div class="controls">
    <div class="ctl"><label>Rung D <b id="dO"></b></label><input type="range" id="dS" min="2" max="8" step="0.5" value="8"></div>
    <div class="ctl"><label>Test zero off the line, δ <b id="eO"></b></label><input type="range" id="eS" min="0" max="0.5" step="0.01" value="0"></div>
  </div>
  <div class="stats" id="kstats"></div>
  <div class="card facts" id="kfacts"></div>
</section>

<section id="orbits-s">
  <h2>Levels, prime orbits and the Hodge index</h2>
  <p class="lede">A window of level x reaches u = log x. Each prime power n enters the Weil form as a closed orbit of length
  log n and weight Λ(n)/√n once log n &lt; log x. Read through the Hodge statements, each level asks for at most one negative
  direction, the photon. Level 3 is the first level with a prime orbit switched on.</p>
  <div class="chart"><svg id="oz" viewBox="0 0 680 250"></svg></div>
  <div class="controls">
    <div class="ctl"><label>Level x <b id="xO"></b></label><input type="range" id="xS" min="1.1" max="12" step="0.05" value="3"></div>
  </div>
  <div class="stats" id="ostats"></div>
  <div class="card facts" id="ofacts"></div>
</section>

<section id="dict-s">
  <h2>The dictionary</h2>
  <p class="lede">Each row is one object in three languages, with the Lean statements behind it. The Kerr and Hodge rows that
  concern positivity are equivalences with RH: they translate the problem; they do not shrink it.</p>
  <div class="tw"><table class="dict" id="dict"></table></div>
</section>

<footer>Generated by <span class="mono">scripts/resultsview.py</span>; DAG statuses from <span class="mono">dag/routes.jsonl</span>;
intake results with the axiom line of their recorded <span class="mono">.out</span>; numbers from the receipts named. ζ's zeros by
sign changes of Hardy's Z(t) (Riemann–Siegel with one correction term), Hecke values and orbit weights from their definitions,
all float64 in this browser: pictures of the definitions, not receipts and not statuses.</footer>
</main>
<script>
const D = /*__DATA__*/;
const $ = id => document.getElementById(id);
const esc = s => String(s).replace(/[&<>"]/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c]));
const short = n => n.split('.').slice(-1)[0];
const NODE = n => D.nodes[n] || null;
const vlink = n => { const x = NODE(n); return 'index.html#/' + (x && (x.d || x.e) ? 'door' : 'node') + '/' + encodeURIComponent(n); };
function badges(x){ let s = x.o ? '<span class="badge b-open">open</span>' : '<span class="badge b-sealed">sealed</span>';
  if (!x.o && x.ro.length) s += `<span class="badge b-rests">rests on ${x.ro.length} open</span>`;
  if (x.l) s += '<span class="badge b-live">live</span>';
  if (x.e) s += '<span class="badge b-equiv">⟺ RH</span>'; else if (x.d) s += '<span class="badge b-door">door</span>'; return s; }
function ref(n){ const x = NODE(n);
  if (x) return `<a class="mono" style="font-size:11.5px" href="${vlink(n)}" title="${esc(x.c)}">${esc(short(n))}</a> ${badges(x)}`;
  const i = D.intake[n];
  if (i) return `<span class="mono" style="font-size:11.5px" title="${esc(i.f)}">${esc(short(n))}</span> <span class="badge b-intake">intake</span>` +
    (i.ax ? `<span class="ax">${esc(i.ax)}</span>` : '<span class="badge b-missing">no axiom line</span>');
  if (n === D.L3) return `<span class="mono" style="font-size:11.5px" title="${esc(D.L3file)}">${esc(short(n))}</span> <span class="badge b-intake">intake</span><span class="ax">not yet in dag/routes.jsonl · ${esc(D.L3file)}</span>`;
  return `<span class="mono" style="font-size:11.5px">${esc(short(n))}</span> <span class="badge b-missing">not in Lean data</span>`; }
const cls = n => { const x = NODE(n); return x ? (x.o ? 'open' : 'sealed') : (n === D.L3 ? 'intake' : ''); };
const fx = (v, n = 3) => Math.abs(v) >= 1e-2 && Math.abs(v) < 1e4 ? (+v).toFixed(n) : (+v).toExponential(n - 1);

// ---------- ladder ----------
function renderLadder(){
  const rows = [
    ['RH.Stitch.riemannHypothesis_of_widen_core', 'RiemannHypothesis', 'Mathlib’s statement, through the stitched door', ['RH.Stitch.riemannHypothesis_of_widen_core']],
    ['RH.Stitch.TransferStep.widen_core', 'Level n + 1 from level n, every n ≥ 2', 'the one open statement on the live path; at n it is PFLevel (n + 1)', ['RH.Stitch.TransferStep.widen_core', 'RH.Stitch.TransferStep.widen_core_iff']],
    [D.L3, 'Level 3', 'PFLevel 3, the n = 2 case: windows of support log 3; below 3 by monotonicity', [D.L3, 'RH.Thesis.Transfer.pfLevel_mono']],
    ['RH.Stitch.B2.photonFree_le_two', 'Levels up to 2', 'no prime term reaches these windows', ['RH.Stitch.B2.photonFree_le_two']],
  ];
  $('ladder').innerHTML = rows.map(([k, t, s, r], i) => (i ? '<div class="arrow">↑</div>' : '') +
    `<div class="rung ${cls(k)}"><b>${t}</b><span>${s}</span><div class="refs">${r.map(ref).join('<br>')}</div></div>`).join('');
  const k = D.kb, f = p => `<span class="mono">${esc(p)}</span>`, L = 'intake/raw/plans_2026-11-08/level_three';
  const steps = [
    ['The thesis band reduction, ported to the pin', `PFLevel 3 from six hypotheses at x = 7/2, T = ${k.T}, J = ${k.J}; its windows and Weil form are the DAG’s. ${f(L + '/band_port/')}`],
    ['Five scalar hypotheses, in the kernel', `${f(L + '/band_port/Scalars.lean')}, ${f(L + '/kernel_block/KernelBlock/LevelSmall.lean')}`],
    [`A minorant ℓ ≤ m − μ on (0, ${k.T}]`, `ten polynomial pieces from the sealed digamma series; the receipt samples the defect at ${fx(k.dmin)} to ${fx(k.dmax)}. ${f(L + '/kernel_block/KernelBlock/Minorant.lean')}`],
    ['Exact moments of ℓ', `the block entries as exact moments in even Legendre coordinates. ${f(L + '/kernel_block/KernelBlock/Moments.lean')}`],
    [`The block ${fx(k.lam, 1)}·‖p‖² ≤ Q(p), ${k.J} × ${k.J}`, `a rounded LDLᵀ with a diagonally dominant remainder, every table by decide +kernel. The receipt that sized it: λ_min = ${fx(k.lmin)}, Gershgorin slack ${fx(k.slack)}, closes: ${k.closes} (${f(k.rec)}, verdict ${esc(k.verdict)}).`],
  ];
  $('chain').innerHTML = '<div class="step" style="border-style:dashed"><b>How level 3 is proved</b><span>each step a module of the kernel proof, top to bottom, ending in ' + ref(D.L3) + '</span></div>' +
    steps.map(([t, s]) => `<div class="step"><b>${t}</b><span>${s}</span></div>`).join('');
  const w = D.wb;
  $('margin').innerHTML = [[fx(w.l2), 'λ(2): the level-2 margin'], [fx(w.l3), 'λ(3): the level-3 margin'],
    [fx(w.l3c), 'λ(3) with the prime-2 weight × 1.01']].map(([v, l]) => `<div class="stat"><b>${v}</b><span>${l}</span></div>`).join('') +
    `<div class="stat"><b style="font-size:13px;font-family:var(--sans);font-weight:500">${esc(w.rec)}</b><span>ground values at J = 80; that receipt’s own verdict, ${esc(w.verdict)}, is on its registered widening inequalities, not on these numbers</span></div>`;
}

// ---------- the Kerr rung ----------
function theta(t){ return t / 2 * Math.log(t / (2 * Math.PI)) - t / 2 - Math.PI / 8 + 1 / (48 * t) + 7 / (5760 * t * t * t); }
function hardyZ(t){ const a = Math.sqrt(t / (2 * Math.PI)), N = Math.floor(a), th = theta(t); let s = 0;
  for (let n = 1; n <= N; n++) s += Math.cos(th - t * Math.log(n)) / Math.sqrt(n);
  const p = a - N; let den = Math.cos(2 * Math.PI * p); if (Math.abs(den) < 1e-9) den = 1e-9;
  return 2 * s + ((N - 1) % 2 === 0 ? 1 : -1) * Math.pow(t / (2 * Math.PI), -0.25) * Math.cos(2 * Math.PI * (p * p - p - 1 / 16)) / den; }
const ZEROS = (() => { const z = []; let a = 10, fa = hardyZ(a);
  for (let b = 10.02; b <= 40; b += 0.02){ const fb = hardyZ(b);
    if (fa * fb < 0){ let lo = a, hi = b; for (let i = 0; i < 50; i++){ const m = (lo + hi) / 2; if (hardyZ(lo) * hardyZ(m) <= 0) hi = m; else lo = m; } z.push((lo + hi) / 2); }
    a = b; fa = fb; } return z; })();
const G0 = 18;
const KX = r => 60 + (r + 0.25) * 128.9, KY = i => 310 - i * (240 / 40);
const st = (x, y, s, a = 'middle', c = 'var(--muted)') => `<text x="${x}" y="${y}" text-anchor="${a}" font-size="12" fill="${c}" dominant-baseline="central" font-family="var(--sans)">${s}</text>`;
const f2 = (v, n = 2) => (+v).toFixed(n).replace(/\.?0+$/, '') || '0';
function renderKerr(){
  const Dd = +$('dS').value, d = +$('eS').value, inn = 0.5, cor = Dd / 4, out = (Dd - 1) / 2, ext = Dd === 2;
  let s = '';
  (ext ? [[0, 1]] : [[0, 1], [Dd / 2 - 1, Dd / 2]]).forEach(([a, b]) => s += `<rect x="${KX(a)}" y="70" width="${KX(b) - KX(a)}" height="240" fill="var(--hz)" opacity="0.09"/>`);
  s += `<line x1="60" y1="310" x2="640" y2="310" stroke="var(--grid)"/>`;
  [0, 1, 2, 3, 4].forEach(k => s += st(KX(k), 326, k));
  s += st(640, 340, 'Re w', 'end');
  ZEROS.forEach(g => s += st(54, KY(g), f2(g, 1), 'end'));
  s += st(54, 62, 'Im w', 'end');
  s += `<line x1="${KX(inn)}" y1="70" x2="${KX(inn)}" y2="310" stroke="var(--hz)" stroke-width="1.5"/>`;
  if (!ext){
    s += `<line x1="${KX(out)}" y1="70" x2="${KX(out)}" y2="310" stroke="var(--hz)" stroke-width="1.5"/>`;
    s += `<line x1="${KX(cor)}" y1="70" x2="${KX(cor)}" y2="310" stroke="var(--muted)" stroke-width="0.8" stroke-dasharray="4 4"/>`;
    s += st(KX(inn), 20, 'inner horizon r₋ = ½, the critical line', 'start', 'var(--hz)');
    s += st(KX(cor), 38, 'corner D/4 = ' + f2(cor) + ', the flip mirror');
    s += st(KX(out), 56, 'outer horizon r₊ = ' + f2(out) + ', ζ’s copy', KX(out) > 470 ? 'end' : 'middle', 'var(--hz)');
  } else s += st(KX(inn), 20, 'D = 2: both horizons meet at ½ (extremal), M₂ = ζ²', 'start', 'var(--hz)');
  ZEROS.forEach(g => { s += `<circle cx="${KX(inn)}" cy="${KY(g)}" r="4" fill="var(--hz)"/>`; if (!ext) s += `<circle cx="${KX(out)}" cy="${KY(g)}" r="4" fill="var(--hz)"/>`; });
  if (d > 0){
    const y = KY(G0);
    [[inn + d, true], [inn - d, false]].forEach(([p, al]) => { const q = Dd / 2 - p;
      if (!ext) s += `<line x1="${KX(p)}" y1="${y}" x2="${KX(q)}" y2="${y}" stroke="var(--test)" stroke-width="0.8" stroke-dasharray="2 3"/>`;
      [p, q].forEach(r => s += al ? `<circle cx="${KX(r)}" cy="${y}" r="5" fill="var(--test)"/>` : `<circle cx="${KX(r)}" cy="${y}" r="5" fill="none" stroke="var(--test)" stroke-width="1.5"/>`); });
    s += st(KX(inn), y + 16, d >= 0.5 ? 'Re ρ = 0 or 1: the photon, ruled out' : 'test zero at height 18 · filled aligned, hollow anti-aligned', 'start', 'var(--test)');
  }
  $('kz').innerHTML = s;
  $('dO').textContent = f2(Dd, 1) + ' · ' + (Dd === 2 ? 'Z², extremal' : Dd === 4 ? 'Z⁴' : Dd === 8 ? 'E8' : 'between lattices');
  $('eO').textContent = d === 0 ? '0 · on the line' : f2(d) + ' · off the line';
  const a = Math.sqrt(Dd - 1) / 2, Om = ext ? 1 : 2 / (Dd * Math.sqrt(Dd - 1));
  const A = G0 * Math.LN2, B = d * Math.LN2, k = 2 * Math.SQRT2, re = k * Math.cos(A) * Math.cosh(B), im = k * Math.sin(A) * Math.sinh(B);
  $('kstats').innerHTML = [
    ['M = ' + f2(Dd / 4, 3) + ', a = ' + f2(a, 3), 'the Kerr hole of the rung'],
    ['r₊ = ' + f2(out) + ', Ω_H = ' + f2(Om, 3), 'outer horizon and its spin rate'],
    [d === 0 ? 'ω = 18, real' : 'ω = 18 ∓ ' + f2(d) + 'i', d === 0 ? 'mode ω = −i(ρ − ½): a pure oscillation' : 'mode ω = −i(ρ − ½): one decays, one grows'],
    [d === 0 ? f2(re, 3) : f2(re, 3) + (im < 0 ? ' − ' : ' + ') + f2(Math.abs(im), 3) + 'i', 'Hecke value 2√2 cos(ω log 2); band ±2.83, real only on the line'],
  ].map(([v, l]) => `<div class="stat"><b>${v}</b><span>${l}</span></div>`).join('');
}
function renderKerrFacts(){
  $('kfacts').innerHTML = [
    ['A zero ρ is a mode ω = −i(ρ − ½); ω is real exactly when Re ρ = ½', ['RH.KerrModeMap.omega_real_iff']],
    ['Its Hecke value: ℓ^ρ + ℓ^(1−ρ) = 2√ℓ cos(ω log ℓ)', ['RH.KerrModeMap.hecke_eq_cos']],
    ['The photon is ω = −i/2; no zero of ζ with Re ρ > 0 takes the photon’s value p + 1 (this rules out Re ρ = 0 or 1 only)', ['RH.KerrModeMap.omega_photon', 'RH.PhotonRow.zetaZero_heckeEig_ne_photon']],
    ['Rung D spins at Ω_H = 2/(D√(D − 1)); anti-aligned modes are never superradiant', ['RH.KerrSuperradiance.omegaH_rung', 'RH.KerrSuperradiance.not_superradiant_anti']],
    ['RH holds exactly when no zero in the strip is anti-aligned (equivalent to RH)', ['RH.Helicity.rh_iff_no_antiAligned']],
    ['The spectral step is equivalent to RH', ['RH.WardSpectral.spectral_iff_rh']],
    ['E8’s spectrum is ζ(w) ζ(w − 3) up to its factor, and RH is the same as its zeros lying on its two lines; the flip is the rung reflection', ['RH.DLadder.ZE8_eq_zeta', 'RH.DimensionCollapse.rh_iff_e8Lines', 'RH.FoldOrbits.re_rungRefl']],
  ].map(([t, r]) => `<div>${t}<br>${r.map(ref).join(' · ')}</div>`).join('');
}

// ---------- levels and orbits ----------
const PP = [[2, 2], [3, 3], [4, 2], [5, 5], [7, 7], [8, 2], [9, 3], [11, 11]];
const OU = u => 60 + u * (560 / 2.6);
function renderOrbits(){
  const x = +$('xS').value, L = Math.log(x); let s = '';
  s += `<rect x="${OU(0)}" y="24" width="${OU(L) - OU(0)}" height="14" rx="3" fill="var(--orb)" opacity="0.25"/>`;
  s += st(OU(0) + 4, 12, 'reach of a level-x window: u up to log x = ' + L.toFixed(3), 'start');
  s += `<line x1="${OU(0)}" y1="200" x2="${OU(2.6)}" y2="200" stroke="var(--grid)"/>`;
  [0, 0.5, 1, 1.5, 2, 2.5].forEach(k => s += st(OU(k), 214, k));
  s += st(OU(2.6), 234, 'u = orbit length log n', 'end');
  const on = [];
  PP.forEach(([n, p]) => { const u = Math.log(n), w = Math.log(p) / Math.sqrt(n), h = w * 150, lit = n < x; if (lit) on.push(n);
    s += `<rect x="${OU(u) - 7}" y="${200 - h}" width="14" height="${h}" rx="2" fill="${lit ? 'var(--orb)' : 'var(--muted)'}" opacity="${lit ? 0.9 : 0.3}"/>`;
    s += st(OU(u), 200 - h - 10, n, 'middle', lit ? 'var(--ink)' : 'var(--muted)'); });
  s += `<line x1="${OU(L)}" y1="44" x2="${OU(L)}" y2="200" stroke="var(--orb)" stroke-dasharray="3 3"/>`;
  $('oz').innerHTML = s;
  $('xO').textContent = x.toFixed(2).replace(/\.?0+$/, '');
  const key = x <= 2 ? 'RH.Stitch.B2.photonFree_le_two' : x <= 3 ? D.L3 : 'RH.Stitch.TransferStep.widen_core';
  $('ostats').innerHTML = `<div class="stat"><b style="font-size:13px;font-family:var(--sans);font-weight:500">${ref(key)}</b><span>what covers this level</span></div>` +
    `<div class="stat"><b>${on.length ? on.join(', ') : 'none'}</b><span>prime powers n &lt; x switched on (bar height Λ(n)/√n)</span></div>` +
    `<div class="stat"><b>${x <= 2 ? '—' : x <= 3 ? fx(D.wb.l3) : '?'}</b><span>${x <= 2 ? 'no prime term at these levels' : x <= 3 ? 'λ(3), the margin with the prime-2 orbit on' : 'not certified here; the widen_budget receipt has λ(4) unconverged'}</span></div>`;
}
function renderOrbitFacts(){
  $('ofacts').innerHTML = [
    ['The prime term of the Weil form is a sum over closed orbits: the m-th winding of the orbit of p, length m log p, weighs Λ(p^m)/√(p^m)', ['RH.KnotsPrimes.primeComb_eq_orbits', 'RH.KnotsPrimes.orbit_weight']],
    ['On a finite family of windows, the Hodge hypothesis is the same as at most one negative direction', ['RH.Hodge.weil_hodgeHyp_iff_index_le_one']],
    ['The model: the lattice U ⊕ E8, its signature and its Hodge index', ['RH.E8Hodge.lattice_signature_1_9', 'RH.E8Hodge.lattice_hodge_index']],
    ['Photon-free positivity at every level is RH', ['RH.Thesis.PhotonFree.photonFree_iff_rh']],
  ].map(([t, r]) => `<div>${t}<br>${r.map(ref).join(' · ')}</div>`).join('');
}

// ---------- dictionary ----------
function renderDict(){
  const rows = [
    ['Inner horizon r₋ = ½', 'The critical line', 'E8’s first line, Re w = ½', ['RH.DimensionCollapse.rh_iff_e8Lines']],
    ['Outer horizon r₊ = (D − 1)/2', 'ζ’s copy on rung D', 'E8’s second line, Re w = 7/2, from ζ(w − 3)', ['RH.DLadder.ZE8_eq_zeta']],
    ['The flip swapping the horizons', 'w ↦ D/2 − w about the corner D/4', 's ↦ 8 − s on E8', ['RH.FoldOrbits.re_rungRefl']],
    ['A mode ω = −i(ρ − ½)', 'A zero ρ', '—', ['RH.KerrModeMap.omega_real_iff', 'RH.KerrModeMap.hecke_eq_cos']],
    ['The photon, ω = −i/2', 'The pole, Re ρ = 1', 'The class H with norm −2', ['RH.KerrModeMap.omega_photon', 'RH.PhotonRow.zetaZero_heckeEig_ne_photon', 'RH.E8Hodge.lattice_signature_1_9']],
    ['Aligned and anti-aligned', 'ρ and 1 − ρ̄, both present for an off-line zero', '—', ['RH.Helicity.rh_iff_no_antiAligned']],
    ['Spectral positivity', 'RH', 'Hodge index: nothing negative orthogonal to H', ['RH.WardSpectral.spectral_iff_rh', 'RH.Thesis.PhotonFree.photonFree_iff_rh', 'RH.Hodge.weil_hodgeHyp_iff_index_le_one']],
    ['—', 'A prime power n', 'A closed orbit of length log n in the prime term', ['RH.KnotsPrimes.primeComb_eq_orbits']],
    ['—', 'The level x', 'The Hodge index on windows of support log x', ['RH.Stitch.TransferStep.widen_core_iff', D.L3, 'RH.Stitch.TransferStep.widen_core']],
  ];
  $('dict').innerHTML = '<tr><th>Kerr</th><th>RH</th><th>E8 / Hodge</th><th>In Lean</th></tr>' +
    rows.map(([a, b, c, r]) => `<tr><td>${a}</td><td>${b}</td><td>${c}</td><td>${r.map(ref).join('<br>')}</td></tr>`).join('');
}

renderLadder(); renderKerr(); renderKerrFacts(); renderOrbits(); renderOrbitFacts(); renderDict();
$('dS').addEventListener('input', renderKerr); $('eS').addEventListener('input', renderKerr); $('xS').addEventListener('input', renderOrbits);
</script>
</body>
</html>
'''

if __name__ == '__main__':
    main()
