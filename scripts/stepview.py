#!/usr/bin/env python3
"""scripts/stepview.py — write dag/viewer/step.html: the runs of 2026-11-13 to 2026-11-15 on the level-to-level step of the
Weil form, and the two runs beside them.

The step: photon_inheritance (is the photon-free minimum one level up bounded below by the full form's least value),
photon_lock (the ratio of the photon-free minimum to the full form's second eigenvalue, against 16/25),
step_domination and its rerun step_domination_v2 (where the sealed step inequality fails as a form), prime_innovation (the
interval of weights a point mass at lag log n may carry). Beside them: ward_sections (the Ward-corrected Grassmann product
in the norm of the sections door) and linear_gram (the Gross Gram of level vectors linear in the window). door_births is
registered and not run. For each: its question and recorded verdict from compute/INDEX.md, the Lean statements that row
names with their status from Lean's output, charts drawn from its data files, and its RESULTS.md shown as written. Every
number on the page is read from those files when this script runs. No library: HTML, CSS and JS inline
(scripts/receiptlib.py). Run from the repo root with /usr/bin/python3 (standard library only)."""
import html, os, re, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import receiptlib as L  # noqa: E402

SEALED_UPTO = 'RH.LevelThree.Band.Wire.pfLevel_of_le_seven_halves'
STORY = ['RH.P2M.ConnesRZ.explicit_formula', 'RH.Thesis.PhotonFree.photonFree_iff_rh', 'RH.Hammer.WeilCohnElkies.weilForm_eq_Kx',
         'RH.Thesis.PhotonFree.poleMoment_annihilatorOp_eq_zero', SEALED_UPTO, 'RH.Stitch.TransferStep.widen_core_iff',
         'RH.Stitch.TransferStep.widen_core_two', 'RH.Stitch.TransferStep.widen_core_ge_three']
PI, PL, SD1, SD2, PR, WS, LG, DB = ('2026-11-15_photon_inheritance', '2026-11-15_photon_lock', '2026-11-14_step_domination',
                                    '2026-11-14_step_domination_v2', '2026-11-13_prime_innovation', '2026-11-14_ward_sections',
                                    '2026-11-14_linear_gram', '2026-11-13_door_births')
OPEN = 'RH.Stitch.TransferStep.widen_core_ge_three'
SIZE = '64'   # photon_inheritance: the basis size its tables use


def main():
    idx = L.index_rows()
    written = (PI, PL, SD1, SD2, PR, WS, LG)
    res = {r: L.results(r) for r in written}
    pi, pl, sd = L.data(PI, 'results.json'), L.data(PL, 'results.json'), L.data(SD2, 'results.json')

    # ---- photon_inheritance: the levels at the tables' basis size, only where the run calls the value resolved ----
    lev = sorted((v for k, v in pi['levels'].items() if k.endswith('|' + SIZE)), key=lambda v: v['x'])
    rf, rp = set(pi['resolved_full']), set(pi['resolved_PF'])
    d_pi = {'full': [[v['x'], v['lambda_full']] for v in lev if v['x'] in rf and v['lambda_full'] > 0],
            'pf': [[v['x'], v['lambda_PF']] for v in lev if v['x'] in rp and v['lambda_PF'] > 0],
            'margin': [[v['x'], v['margin']] for v in lev if v['x'] in rf and v['margin'] > 0],
            'pole': [[v['x'], v['pole_sq_over_norm_full_minimiser']] for v in lev],
            'h1': [[r['x'], r['ratio'], r['ratio_to_margin'], r['worth']] for r in pi['H1_rows']],
            'H1': pi['H1'], 'H2': pi['H2'], 'n_full': len(rf), 'n_pf': len(rp), 'size': SIZE}

    # ---- photon_lock ----
    d_pl = {'levels': [{'x': int(k), 'hi': float(v['q_Jhi']), 'lo': float(v['q_Jlo']), 'res': bool(v['resolved']),
                        'two': float(v['two_level']), 'l0': float(v['lam0']), 'l1': float(v['lam1']), 'pf': float(v['lam_pf']),
                        'dq': float(v['q_minus_16_25'])} for k, v in sorted(pl['levels'].items(), key=lambda kv: int(kv[0]))],
            'J': pl['J'], 'dps': pl['dps'], 'H1': pl['H1'], 'H2': pl['H2'], 'H3': pl['H3']}

    # ---- step_domination_v2 ----
    rows = []
    for k, v in sd['M2prime'].items():
        n, size = k.split('|')
        rows.append({'n': int(n), 'size': int(size), 'full': v['least_eig_A_full'], 'pf': v['least_eig_A_photon_free'],
                     'low': v['least_eig_B'], 'kappa': v['kappa'], 'half': v['least_eig_step_eps=0.5'], 'tenth': v['least_eig_step_eps=0.1']})
    d_sd = {'rows': sorted(rows, key=lambda r: (r['n'], r['size'])), 'H3': sd['H3prime'], 'controls': sd['controls_pass']}

    # ---- prime_innovation: the admissible interval of each position, on both grids ----
    prim = lambda v: v if isinstance(v, (bool, int, float, str)) else None
    grids = {}
    for name in sorted(n for n in os.listdir(L.P('compute', 'receipts', PR, 'data')) if n.startswith('grid_') and n.endswith('.json')):
        g = L.data(PR, name)
        rows_g = [{'pos': float(r['pos']), 'ct': float(r['c_true']), 'cp': float(r['c_plus']), 'cm': float(r['c_minus']), 'h': float(r['h']),
                   'up': r['upper'], 'lo': r['lower']} for r in g['rows'] if 'c_plus' in r and 'c_minus' in r]
        grids[f'{g["delta"]}|{g["dps"]}'] = {'delta': g['delta'], 'dps': g['dps'], 'rows': sorted(rows_g, key=lambda r: r['pos'])}
    d_pr = {'grids': grids}

    # ---- ward_sections ----
    ws, wsp = L.data(WS, 'results.json'), L.data(WS, 'posthoc.json')
    d_ws = {'J': {s: [[int(P_), v['J_ward'], v['J_raw']] for P_, v in sorted(row.items(), key=lambda kv: int(kv[0]))] for s, row in ws['J'].items()},
            'slopes': {s: [v['slope_logJ'], v['one_minus_two_sigma']] for s, v in wsp['lines'].items()},
            'reach': {k: v['reach'] for k, v in wsp['strips'].items()}, 'Ps': ws['Ps'],
            'H1': prim(ws['H1']), 'H2': prim(ws['H2']), 'H3': prim(ws['H3']), 'reach_max': prim(ws['reach_max']), 'controls': ws['controls_pass']}

    # ---- linear_gram: every candidate's distance at every level, and the post hoc photon functional ----
    lg_levels = sorted(int(n[len('results_'):-len('.json')]) for n in os.listdir(L.P('compute', 'receipts', LG, 'data')) if n.startswith('results_') and n.endswith('.json'))
    lg_pts = []
    for p in lg_levels:
        for span, sv in L.data(LG, f'results_{p}.json')['spans'].items():
            for cand, cv in sv['candidates'].items():
                # a candidate's distance is stored per target form, or as one number when it has a single target
                for target, dval in (cv['d'].items() if isinstance(cv['d'], dict) else [('its target', cv['d'])]):
                    if isinstance(dval, (int, float)):
                        lg_pts.append([p, dval, span, cand, target])
    lgp = L.data(LG, 'posthoc.json')['photon functional']
    d_lg = {'levels': lg_levels, 'pts': lg_pts,
            'pf': {e: [[int(p), v[e]['d of Phi Phi^T to the pole term']] for p, v in sorted(lgp.items(), key=lambda kv: int(kv[0]))] for e in next(iter(lgp.values()))}}

    # ---- the picture: what is sealed, where the open step starts, the measured minima, and STATE.md §3 as written ----
    Ld = L.lean()
    frac = re.search(r'≤\s*(\d+)\s*/\s*(\d+)', ' '.join(Ld['R'].get(SEALED_UPTO, {}).get('hyps', [])))
    frm = re.search(r'(\d+)\s*≤\s*n', ' '.join(Ld['R'].get(OPEN, {}).get('hyps', [])))
    d_story = {'sealed': int(frac.group(1)) / int(frac.group(2)) if frac else None, 'open_from': int(frm.group(1)) if frm else None,
               'fine': d_pi['pf'], 'lock': [[l['x'], l['pf'], l['res']] for l in d_pl['levels']]}
    state3 = ''.join(f'<details class="wr" open><summary>dag/STATE.md §{s["h"]}</summary>{s["html"]}</details>'
                     for s in L.sections('dag', 'STATE.md') if re.sub('<[^>]+>', '', s['h']).startswith('3.'))

    ctx = lambda rid: ''.join(f'<div class="ctx">{L.stmt(n)}</div>' for n in L.statements(idx[rid]['nodes'])) or '<div class="ctx note">none named that is in the Lean data</div>'
    order = (PI, PL, SD1, SD2, PR, WS, LG, DB)
    anchors = dict(zip(order, ('pi-s', 'pl-s', 'sd-s', 'sd-s', 'pr-s', 'ws-s', 'lg-s', 'db-s')))
    over = ''.join(f'<tr><td class="n">{idx[r]["date"]}</td><td><a class="mono" href="#{anchors[r]}">{html.escape(idx[r]["name"])}</a></td>'
                   f'<td><span class="badge {L.vclass(idx[r]["v"])}">{html.escape(idx[r]["v"])}</span></td><td>{ctx(r)}</td></tr>' for r in order)
    body = f'''
<section id="pic-s">
  <h2>Riemann's side, and where the mechanism acts</h2>
  <p class="lede">Think of ζ as an instrument. Its zeros are its notes: heights on the critical line, read as frequencies τ.
  Its primes are its closed orbits: the orbit that goes k times round p has length k log p and weight log p · p<sup>−k/2</sup>.
  The explicit formula says the two are one account: a smooth background (the archimedean kernel) minus the orbits is the
  notes. The Riemann hypothesis says every note is a real frequency, and Weil's criterion says that is the same as this
  balance never going negative on a test window that carries no pole moment (the photon). A window of level x is a
  listening time of log x. It hears only the orbits no longer than itself, and it cannot tell frequencies apart more
  finely than about 2π / log x.</p>
  <p class="lede">The mechanism is a ladder of levels. Between n and n + 1 the orbits are the same (those with n′ ≤ n) and
  only the window lengthens, from log n to log (n + 1); <span class="mono">widen_core_iff</span> says positivity of the
  level-n form on those longer windows is level n + 1. Lean has every level up to 7/2 and the step from 2 to 3. The open
  statement is that step from 3 on: positivity on the windows of length log n gives it on the windows of length
  log (n + 1).</p>
  <p class="lede">Both drawings below are the same number, the form on one window. On the right it is drawn the way the
  Lean definition is written: the window overlapped with a copy of itself shifted by t (<span class="mono">autocorr</span>),
  each prime power n taking Λ(n)/√n times that overlap at its own lag log n (<span class="mono">primeComb</span>), and the
  form is the archimedean background minus twice those bites (<span class="mono">weilForm</span>). On the left it is drawn
  in frequency (<span class="mono">weilForm_eq_Kx</span>): the window's light ĝ² resting on the level's kernel.</p>
  {L.lean_card(STORY)}
  <div class="controls">
    <div class="ctl"><label for="sx">level x = <b id="sxv"></b>: the window listens for log x = <b id="sLv"></b></label><input id="sx" type="range" min="1.5" max="60" step="0.1" value="3.5"></div>
    <div class="ctl"><label for="st">aim the window's light at τ₀ = <b id="stv"></b></label><input id="st" type="range" min="0" max="60" step="0.05" value="14.1"></div>
    <button class="btn" id="splay" type="button">Play: sweep the aim</button>
  </div>
  <div class="stats" id="sstats"></div>
  <div class="grid2">
    <div class="chart"><h4>In frequency: the level's kernel, the zeros, and the window's light</h4><div class="cap">K<sub>x</sub>(τ) = archimedean kernel − 2 Σ<sub>n ≤ x</sub> Λ(n)/√n · cos(τ log n). Raise the level and it rises at the heights of the zeros (ticks) and dips below zero between them. Dashed: the light ĝ(τ)² of the window, rescaled; the balance is K<sub>x</sub> averaged under it. Aim it at a zero, then between two zeros.</div><div id="s-kern"></div>
      <div class="legend"><span><i style="background:var(--accent)"></i>K<sub>x</sub>(τ)</span><span><i class="ln" style="color:var(--equiv)"></i>ĝ(τ)² of the window</span><span><i class="ln" style="color:var(--live)"></i>zeros of ζ on the line</span></div></div>
    <div class="chart"><h4>In lag: the window against its own shift, and each orbit's bite</h4><div class="cap">Dashed: the overlap A(t)/A(0) of the window with itself shifted by t; it ends at t = log x (the plain line). Each prime power n ≤ x stands at its lag log n and takes 2 Λ(n)/√n · A(log n)/A(0) from the background: orange where it takes, green where it gives back. Grey marks are the orbits still out of earshot.</div><div id="s-comb"></div>
      <div class="legend"><span><i class="ln" style="color:var(--equiv)"></i>overlap A(t)/A(0)</span><span><i style="background:var(--open)"></i>orbit takes</span><span><i style="background:var(--sealed)"></i>orbit gives back</span><span><i style="background:var(--muted)"></i>out of earshot</span></div></div>
  </div>
  <div class="chart" style="margin-bottom:14px"><h4>Ring the primes: the balance as the aim sweeps the frequencies</h4><div class="cap">W(g) / ‖g‖² for the same window aimed at each τ₀ in turn, at this level, from the primes alone. The dashed lines are ζ's zeros. Where the aim meets a zero the primes fall into the troughs of the window's wave and the balance rises; between zeros they sit on the crests and take almost all of it. Raise the level and the peaks sharpen onto the zeros. The dot is the window above; Play moves it.</div><div id="s-res"></div></div>
  <p class="note" style="margin:0 0 14px">The window drawn is one probe, not a Lean object: g = h/4 − h″ with h(w) = cos⁴(πw / log x) · cos(τ₀w) on |w| ≤ log x / 2,
  which is even, has no pole moment and is finitely smooth (<span class="mono">IsWindow</span> asks for smooth). Its numbers are computed in this page in
  float64; the zeros are found here from the Riemann–Siegel formula with one correction term and are good to about 0.01.</p>
  <div class="chart" style="margin-bottom:14px"><h4>The ladder of levels: what is sealed, where the open step starts, how thin the margin gets</h4><div class="cap">the photon-free minimum of the Weil form by level, as measured by <span class="mono">photon_inheritance</span> (fine grid) and <span class="mono">photon_lock</span> (integer levels; hollow where not resolved), on a log scale. Left of the green line every level is sealed in Lean. The open statement is the step from each integer level n to n + 1 from the orange line on. The plain line is the level of the slider.</div><div id="s-ladder"></div></div>
  <div class="written"><h4>Where it stands, in the record's words</h4>{state3}</div>
</section>

<section id="q-s">
  <h2>The step, and the runs that measure it</h2>
  <p class="lede">The root theorem rests on one open statement, the step from level n to level n + 1 for n ≥ 3:</p>
  <div class="ctx" style="margin:0 0 12px">{L.stmt(OPEN)}</div>
  <p class="lede">These runs measure pieces of that step and of two routes beside it. Each row is a run of
  <span class="mono">compute/INDEX.md</span> with its recorded verdict and the Lean statements its row names; a statement's
  status is read from Lean's output, not from the run. A run is a floating-point or high-precision computation with its
  own controls. None of them is a proof, and none changes the status of a statement.</p>
  <div class="tbl"><table><thead><tr><th>date</th><th>run</th><th>verdict</th><th>Lean statements its row names</th></tr></thead><tbody>{over}</tbody></table></div>
</section>

<section id="pi-s">
  <h2>What the photon does at the step</h2>
  {L.receipt_head(idx[PI], res[PI])}
  <div class="stats" id="pi-stats"></div>
  <div class="grid2">
    <div class="chart"><h4>The least values, level by level</h4><div class="cap">at basis size N = {SIZE}, where the run calls the value resolved: the full form's least value, the photon-free minimum, and the margin −(1 + 2R)</div><div id="c-pi-lev"></div>
      <div class="legend"><span><i style="background:var(--accent)"></i>photon-free minimum λ_PF</span><span><i style="background:var(--open)"></i>full form λ_full</span><span><i style="background:var(--muted)"></i>margin −(1 + 2R)</span></div></div>
    <div class="chart"><h4>H1: is λ_PF(x + 1) ≥ λ_full(x)?</h4><div class="cap">the ratio λ_PF(x + 1) / λ_full(x) at each resolved level; H1 asks for at least 1</div><div id="c-pi-h1"></div></div>
  </div>
  {L.written(res[PI], keep=('The levels', 'H1'))}
</section>

<section id="pl-s">
  <h2>The lock near 0.640</h2>
  {L.receipt_head(idx[PL], res[PL])}
  <div class="stats" id="pl-stats"></div>
  <div class="grid2">
    <div class="chart"><h4>q = λ_PF / λ₁ at the integer levels</h4><div class="cap">photon-free minimum over the full form's second eigenvalue, at both basis sizes; hollow where the run does not call the level resolved</div><div id="c-pl-q"></div>
      <div class="legend" id="pl-legend"></div></div>
    <div class="chart"><h4>What the ratio is a ratio of</h4><div class="cap">λ₀ and λ₁ of the full form and the photon-free minimum, by level (log scale)</div><div id="c-pl-lam"></div>
      <div class="legend"><span><i style="background:var(--muted)"></i>λ₁ (full)</span><span><i style="background:var(--accent)"></i>λ_PF</span><span><i style="background:var(--open)"></i>λ₀ (full)</span></div></div>
  </div>
  {L.written(res[PL], keep=('The lock',))}
</section>

<section id="sd-s">
  <h2>The sealed step, tested as a form</h2>
  {L.receipt_head(idx[SD2], res[SD2])}
  <div class="stats" id="sd-stats"></div>
  <div class="grid2">
    <div class="chart"><h4>Least eigenvalue of the step form</h4><div class="cap">W_(n+1) − (1 − ε)·W̃_n relative to the L² Gram matrix, at the three basis sizes; the step's hypothesis needs it nonnegative</div><div id="c-sd-step"></div>
      <div class="legend"><span><i style="background:var(--open)"></i>ε = 1/2</span><span><i style="background:var(--equiv)"></i>ε = 1/10</span></div></div>
    <div class="chart"><h4>κ_n: the largest weight on the level below</h4><div class="cap">as printed by the run at the three basis sizes (log scale). The write-up notes that at n = 3, 4 the printed value is the registered tolerance over the slope.</div><div id="c-sd-kappa"></div></div>
  </div>
  {L.written(res[SD2], keep=('The step as a form',))}
  <h4 style="margin:18px 0 6px;font-size:14px">The first run, which this one reruns</h4>
  {L.receipt_head(idx[SD1], res[SD1])}
  {L.written(res[SD1])}
</section>

<section id="pr-s">
  <h2>The weight each integer may carry</h2>
  {L.receipt_head(idx[PR], res[PR])}
  <div id="pr-charts"></div>
  {L.written(res[PR], keep=('H2', 'H3'))}
</section>

<section id="ws-s">
  <h2>Beside the step: the Ward-corrected Grassmann product</h2>
  {L.receipt_head(idx[WS], res[WS])}
  <div id="ws-charts"></div>
  {L.written(res[WS], keep=('H1',))}
</section>

<section id="lg-s">
  <h2>Beside the step: a Gram linear in the window</h2>
  {L.receipt_head(idx[LG], res[LG])}
  <div id="lg-charts"></div>
  {L.written(res[LG])}
</section>

<section id="db-s">
  <h2>Registered, not run</h2>
  <p class="rid"><span class="mono">{html.escape(idx[DB]["id"])}</span> <span class="badge {L.vclass(idx[DB]["v"])}">{html.escape(idx[DB]["v"])}</span></p>
  <p class="lede">Its row of <span class="mono">compute/INDEX.md</span> has no question and no verdict: the receipt folder holds a proposal and no results.</p>
</section>
'''
    footer = ('Generated by <span class="mono">scripts/stepview.py</span>. Questions, verdicts and the statements named: the rows of '
              '<span class="mono">compute/INDEX.md</span>. Statuses: <span class="mono">dag/routes.jsonl</span> and '
              '<span class="mono">dag/intake_graph.jsonl</span>. Charts: the <span class="mono">data/</span> files of each receipt, read when '
              'the page was generated. Findings: each receipt\'s <span class="mono">RESULTS.md</span>, as written. A measured value is not a status.')
    out = L.P('dag', 'viewer', 'step.html')
    with open(out, 'w', encoding='utf-8') as f:
        f.write(L.page('step.html', 'The step, measured',
                       [('pic-s', 'The picture'), ('q-s', 'The runs'), ('pi-s', 'Photon'), ('pl-s', 'Lock'), ('sd-s', 'Step form'), ('pr-s', 'Weights'), ('ws-s', 'Ward'), ('lg-s', 'Gram')],
                       body, footer, {'pi': d_pi, 'pl': d_pl, 'sd': d_sd, 'pr': d_pr, 'ws': d_ws, 'lg': d_lg, 'story': d_story}, SCRIPT))
    print(f'stepview: verdicts {[(idx[r]["name"], idx[r]["v"]) for r in order]}; '
          f'H1 ratios {[(r[0], round(r[1], 3)) for r in d_pi["h1"][:6]]}; lock q {[(l["x"], round(l["hi"], 6), l["res"]) for l in d_pl["levels"]]}; '
          f'step eps=1/2 {[(r["n"], r["size"], round(r["half"], 5)) for r in d_sd["rows"]]}; '
          f'context statements {[(idx[r]["name"], len(L.statements(idx[r]["nodes"]))) for r in order]}; '
          f'prime grids {[(k, len(v["rows"])) for k, v in grids.items()]}; ward J(0.6) {[round(x[1], 6) for x in d_ws["J"]["0.6"]]}; '
          f'gram: {len(lg_pts)} distances at {lg_levels}, least {min(x[1] for x in lg_pts):.3f}; photon functional 3/2 {[round(x[1], 3) for x in d_lg["pf"].get("3/2", [])]}; '
          f'wrote dag/viewer/step.html ({os.path.getsize(out) // 1024} KB)')


SCRIPT = r'''
const stat = (v, l) => `<div class="stat"><b>${v}</b><span>${l}</span></div>`;
const sci = v => v.toExponential(3);
const dec = (lo, hi, step) => { const t = []; for (let k = Math.ceil(lo / step) * step; k <= hi; k += step) t.push(Math.pow(10, k)); return t; };
const p10 = v => '1e' + Math.round(Math.log10(v));

// ---- photon_inheritance ----
(function(){ const k = D.pi, r = k.h1, below = r.filter(x => x[1] < 1);
  $('pi-stats').innerHTML = stat(k.H1 ? 'holds' : 'fails', 'H1 as registered') + stat(below.length + ' of ' + r.length, 'resolved levels where the ratio is below 1')
    + stat(Math.min(...r.map(x => x[1])).toFixed(3), `least ratio (at x = ${r.reduce((a, b) => a[1] < b[1] ? a : b)[0]})`)
    + stat(k.n_full, 'levels where λ_full is resolved') + stat(k.n_pf, 'levels where λ_PF is resolved');
  const all = k.full.concat(k.pf, k.margin).map(p => p[1]), lo = Math.floor(Math.log10(Math.min(...all))), hi = Math.ceil(Math.log10(Math.max(...all)));
  const xs = k.pf.map(p => p[0]);
  plot($('c-pi-lev'), {x: {min: Math.min(...xs) - 0.1, max: Math.max(...xs) + 0.1, label: 'level x'}, y: {min: Math.pow(10, lo), max: Math.pow(10, hi), log: true, label: 'least value (log scale)', ticks: dec(lo, hi, 2), fmt: p10},
    aria: 'least values by level', series: [
      {color: 'var(--muted)', r: 2, line: true, dash: true, pts: k.margin.map(p => [p[0], p[1], `x = ${p[0]}<br>margin −(1 + 2R) = ${sci(p[1])}`])},
      {color: 'var(--open)', r: 2.6, line: true, pts: k.full.map(p => [p[0], p[1], `x = ${p[0]}<br>λ_full = ${sci(p[1])}`])},
      {color: 'var(--accent)', r: 2.6, line: true, pts: k.pf.map(p => [p[0], p[1], `x = ${p[0]}<br>λ_PF = ${sci(p[1])}`])}]});
  plot($('c-pi-h1'), {x: {min: r[0][0] - 0.1, max: r[r.length - 1][0] + 0.1, label: 'level x'}, y: {min: 0, max: Math.ceil(Math.max(...r.map(x => x[1]))), label: 'λ_PF(x + 1) / λ_full(x)'},
    aria: 'the H1 ratio by level', hlines: [{y: 1, label: 'H1 asks for ≥ 1'}],
    series: [{line: true, pts: r.filter(x => x[1] >= 1).concat(r.filter(x => x[1] < 1)).sort((a, b) => a[0] - b[0]).map(x => [x[0], x[1], `x = ${x[0]}<br>λ_PF(x + 1) / λ_full(x) = ${x[1].toFixed(3)}<br>over the margin: ${x[2].toFixed(3)}`]), r: 0},
      {color: 'var(--accent)', pts: r.filter(x => x[1] >= 1).map(x => [x[0], x[1], `x = ${x[0]}<br>ratio ${x[1].toFixed(3)}<br>over the margin: ${x[2].toFixed(3)}`])},
      {color: 'var(--open)', r: 4, pts: below.map(x => [x[0], x[1], `x = ${x[0]}<br>ratio ${x[1].toFixed(3)}: below 1<br>over the margin: ${x[2].toFixed(3)}`])}]});
})();

// ---- photon_lock ----
(function(){ const k = D.pl, lv = k.levels, target = 16 / 25, res = lv.filter(l => l.res && l.x >= 4);
  $('pl-stats').innerHTML = stat(k.H1 === true ? 'holds' : String(k.H1), 'H1 (within 0.002 of 0.640 where resolved)') + stat(String(k.H2), 'H2 (is it 16/25)') + stat(k.H3 === true ? 'holds' : String(k.H3), 'H3 (the two-level value)')
    + stat(Math.min(...res.map(l => l.hi)).toFixed(6) + ' … ' + Math.max(...res.map(l => l.hi)).toFixed(6), `q at the resolved levels ${res[0].x} to ${res[res.length - 1].x}`)
    + stat(Math.max(...res.map(l => Math.abs(l.dq))).toExponential(2), 'largest |q − 16/25| there');
  const qs = lv.flatMap(l => [l.hi, l.lo]), pad = 0.0006;
  plot($('c-pl-q'), {x: {min: lv[0].x - 0.5, max: lv[lv.length - 1].x + 0.5, label: 'level', ticks: lv.map(l => l.x)}, y: {min: Math.min(...qs, target) - pad, max: Math.max(...qs) + pad, label: 'q = λ_PF / λ₁', fmt: v => v.toFixed(3)},
    aria: 'the ratio q by level', hlines: [{y: target, label: '16/25'}],
    series: [{color: 'var(--muted)', r: 3, open: true, pts: lv.map(l => [l.x, l.lo, `level ${l.x}, J = ${k.J[0]}<br>q = ${l.lo.toFixed(6)}`])},
      {color: 'var(--accent)', r: 3.6, pts: lv.filter(l => l.res).map(l => [l.x, l.hi, `level ${l.x}, J = ${k.J[1]}: resolved<br>q = ${l.hi.toFixed(6)}<br>q − 16/25 = ${l.dq.toExponential(2)}<br>two-level value ${l.two.toFixed(6)}`])},
      {color: 'var(--accent)', r: 3.6, open: true, pts: lv.filter(l => !l.res).map(l => [l.x, l.hi, `level ${l.x}, J = ${k.J[1]}: not resolved<br>q = ${l.hi.toFixed(6)}`])}]});
  $('pl-legend').innerHTML = `<span><i style="background:var(--accent)"></i>J = ${k.J[1]}</span><span><i style="background:var(--panel);border:1.5px solid var(--muted)"></i>J = ${k.J[0]}</span><span>${k.dps[k.dps.length - 1]} digits</span>`;
  const lo = Math.floor(Math.log10(Math.min(...lv.map(l => l.l0)))), hi = Math.ceil(Math.log10(Math.max(...lv.map(l => l.l1))));
  plot($('c-pl-lam'), {x: {min: lv[0].x - 0.5, max: lv[lv.length - 1].x + 0.5, label: 'level', ticks: lv.map(l => l.x)}, y: {min: Math.pow(10, lo), max: Math.pow(10, hi), log: true, label: 'eigenvalue (log scale)', ticks: dec(lo, hi, 10), fmt: p10},
    aria: 'the eigenvalues by level', series: [
      {color: 'var(--muted)', line: true, r: 2.6, pts: lv.map(l => [l.x, l.l1, `level ${l.x}<br>λ₁ = ${sci(l.l1)}`])},
      {color: 'var(--accent)', line: true, r: 2.6, pts: lv.map(l => [l.x, l.pf, `level ${l.x}<br>λ_PF = ${sci(l.pf)}`])},
      {color: 'var(--open)', line: true, r: 2.6, pts: lv.map(l => [l.x, l.l0, `level ${l.x}<br>λ₀ = ${sci(l.l0)}`])}]});
})();

// ---- step_domination_v2 ----
(function(){ const k = D.sd, rows = k.rows, ns = [...new Set(rows.map(r => r.n))], top = Math.max(...rows.map(r => r.size));
  $('sd-stats').innerHTML = ns.map(n => { const r = rows.find(x => x.n === n && x.size === top); return stat(r.half.toFixed(4), `n = ${n}: least eigenvalue of the step form at ε = 1/2 (size ${top})`); }).join('')
    + stat(k.H3 === true ? 'holds' : String(k.H3), 'H3′ (a window where the step form is negative)') + stat(k.controls ? 'pass' : 'fail', 'controls');
  const ymin = Math.floor(Math.min(...rows.map(r => r.tenth)) * 5) / 5;
  plot($('c-sd-step'), {x: {min: ns[0] - 0.5, max: ns[ns.length - 1] + 0.5, label: 'n (the step from level n to n + 1)', ticks: ns}, y: {min: ymin, max: 0.2, label: 'least eigenvalue'},
    aria: 'least eigenvalue of the step form', hlines: [{y: 0, label: 'the step needs ≥ 0'}],
    series: [{color: 'var(--open)', line: true, r: 3.4, pts: rows.filter(r => r.size === top).map(r => [r.n, r.half, `n = ${r.n}, ε = 1/2<br>` + rows.filter(x => x.n === r.n).map(x => `size ${x.size}: ${x.half.toFixed(5)}`).join('<br>')])},
      {color: 'var(--equiv)', line: true, r: 3.4, pts: rows.filter(r => r.size === top).map(r => [r.n, r.tenth, `n = ${r.n}, ε = 1/10<br>` + rows.filter(x => x.n === r.n).map(x => `size ${x.size}: ${x.tenth.toFixed(4)}`).join('<br>')])}]});
  const ks = rows.map(r => r.kappa).filter(v => v > 0), lo = Math.floor(Math.log10(Math.min(...ks))), hi = Math.ceil(Math.log10(Math.max(...ks)));
  plot($('c-sd-kappa'), {x: {min: ns[0] - 0.5, max: ns[ns.length - 1] + 0.5, label: 'n', ticks: ns}, y: {min: Math.pow(10, lo), max: Math.pow(10, hi), log: true, label: 'κ_n as printed (log scale)', ticks: dec(lo, hi, 1), fmt: p10},
    aria: 'kappa by n', series: [...new Set(rows.map(r => r.size))].map((s, i) => ({color: ['var(--muted)', 'var(--equiv)', 'var(--accent)'][i % 3], r: 3.4, open: s !== top,
      pts: rows.filter(r => r.size === s && r.kappa > 0).map(r => [r.n, r.kappa, `n = ${r.n}, size ${s}<br>κ = ${sci(r.kappa)}<br>level n + 1 form: ${sci(r.full)}<br>stretched level n: ${sci(r.low)}`])}))});
})();

// ---- prime_innovation ----
(function(){ const G = D.pr.grids, keys = Object.keys(G).sort((a, b) => G[a].delta - G[b].delta || G[b].dps - G[a].dps), fine = G[keys[0]], cols = ['var(--accent)', 'var(--equiv)', 'var(--muted)'];
  $('pr-charts').innerHTML = `<div class="grid2">
    <div class="chart"><h4>The interval each position leaves</h4><div class="cap">grid spacing ${fine.delta}: the weights a point mass at lag log n may carry with the form staying positive (bar), and the true weight Λ(n)/√n (dot)</div><div id="c-pr-int"></div></div>
    <div class="chart"><h4>How tightly each position is pinned</h4><div class="cap">half-width h of that interval, by position, on each grid (log scale)</div><div id="c-pr-h"></div><div class="legend" id="pr-legend"></div></div></div>`;
  const R = fine.rows, lo = Math.min(...R.map(r => r.cm)), hi = Math.max(...R.map(r => r.cp)), xs = R.map(r => r.pos);
  const tipR = r => `position n = ${r.pos}<br>interval ${r.cm.toPrecision(6)} … ${r.cp.toPrecision(6)}<br>true weight ${r.ct.toPrecision(8)}<br>half-width h = ${r.h.toExponential(3)}<br>upper end closes in the ${esc(r.up)} sector, lower in the ${esc(r.lo)} sector`;
  plot($('c-pr-int'), {x: {min: Math.min(...xs) - 1, max: Math.max(...xs) + 1, label: 'position n (the lag is log n)'}, y: {min: Math.floor(lo * 10) / 10, max: Math.ceil(hi * 10) / 10, label: 'weight'}, aria: 'admissible interval by position',
    ranges: [{pts: R.map(r => [r.pos, r.cm, r.cp, tipR(r)])}], series: [{color: 'var(--open)', r: 3, pts: R.map(r => [r.pos, r.ct, tipR(r)])}]});
  const hs = keys.flatMap(k => G[k].rows.map(r => r.h)).filter(v => v > 0), l10 = Math.floor(Math.log10(Math.min(...hs))), h10 = Math.ceil(Math.log10(Math.max(...hs)));
  plot($('c-pr-h'), {x: {min: Math.min(...xs) - 1, max: Math.max(...xs) + 1, label: 'position n'}, y: {min: Math.pow(10, l10), max: Math.pow(10, h10), log: true, label: 'half-width h (log scale)', ticks: dec(l10, h10, 2), fmt: p10}, aria: 'interval half-width by position',
    series: keys.map((k, i) => ({color: cols[i % 3], line: true, r: 2.8, open: i > 0, pts: G[k].rows.filter(r => r.h > 0).map(r => [r.pos, r.h, `spacing ${G[k].delta}, ${G[k].dps} digits<br>n = ${r.pos}<br>h = ${r.h.toExponential(3)}`])}))});
  $('pr-legend').innerHTML = keys.map((k, i) => `<span><i style="background:${i ? 'var(--panel)' : cols[0]};border:1.5px solid ${cols[i % 3]}"></i>spacing ${G[k].delta}, ${G[k].dps} digits</span>`).join('');
})();

// ---- ward_sections ----
(function(){ const k = D.ws, sig = Object.keys(k.J).sort((a, b) => a - b), col = s => `hsl(${215 - 170 * (s - 0.5) / 0.45} 62% 50%)`, strips = Object.keys(k.reach);
  $('ws-charts').innerHTML = `<div class="stats">${[['H1', k.H1], ['H2', k.H2], ['H3', k.H3]].filter(x => x[1] !== null).map(x => stat(x[1] === true ? 'holds' : x[1] === false ? 'fails' : esc(String(x[1])), x[0] + ' as registered')).join('')}${k.reach_max !== null ? stat((+k.reach_max).toFixed(3), 'greatest height the certificate reaches') : ''}${stat(k.controls ? 'pass' : 'fail', 'controls')}</div>
    <div class="grid2">
    <div class="chart"><h4>Distance from the ground state as P grows</h4><div class="cap">J_σ(P): the mean square of KΓ_ℝ(s)(ζ(s)R_P(s) − 1) on the line Re s = σ, for the Ward-corrected product (log–log); hover for the uncorrected product's value</div><div id="c-ws-j"></div><div class="legend" id="ws-legend"></div></div>
    <div class="chart"><h4>The height the certificate reaches</h4><div class="cap">by P, for each strip, as stored in <span class="mono">data/posthoc.json</span></div><div id="c-ws-reach"></div><div class="legend" id="ws-legend2"></div></div></div>`;
  const all = sig.flatMap(s => k.J[s].map(p => p[1])), lo = Math.floor(Math.log10(Math.min(...all))), hi = Math.ceil(Math.log10(Math.max(...all)));
  plot($('c-ws-j'), {x: {min: k.Ps[0] / 1.5, max: k.Ps[k.Ps.length - 1] * 1.5, log: true, label: 'P (log scale)', ticks: k.Ps, fmt: p10}, y: {min: Math.pow(10, lo), max: Math.pow(10, hi), log: true, label: 'J_σ(P) (log scale)', ticks: dec(lo, hi, 1), fmt: p10}, aria: 'J by P for each sigma',
    series: sig.map(s => ({color: col(+s), line: true, r: 2.6, pts: k.J[s].map(p => [p[0], p[1], `σ = ${s}, P = ${p10(p[0])}<br>Ward-corrected: ${p[1].toExponential(3)}<br>uncorrected: ${p[2].toExponential(3)}<br>slope of log J: ${k.slopes[s] ? k.slopes[s][0].toFixed(3) : '—'} (1 − 2σ = ${k.slopes[s] ? k.slopes[s][1].toFixed(2) : '—'})`])}))});
  $('ws-legend').innerHTML = [sig[0], sig[Math.floor(sig.length / 2)], sig[sig.length - 1]].map(s => `<span><i style="background:${col(+s)}"></i>σ = ${s}</span>`).join('');
  const cs = ['var(--accent)', 'var(--equiv)', 'var(--sealed)', 'var(--live)'], rs = strips.flatMap(s => k.reach[s]);
  plot($('c-ws-reach'), {x: {min: k.Ps[0] / 1.5, max: k.Ps[k.Ps.length - 1] * 1.5, log: true, label: 'P (log scale)', ticks: k.Ps, fmt: p10}, y: {min: 0, max: Math.ceil(Math.max(...rs)), label: 'height reached'}, aria: 'certificate reach by P',
    series: strips.map((s, i) => ({color: cs[i % 4], line: true, r: 3, pts: k.reach[s].map((v, j) => [k.Ps[j], v, `strip ${s}, P = ${p10(k.Ps[j])}<br>height ${v.toFixed(3)}`])}))});
  $('ws-legend2').innerHTML = strips.map((s, i) => `<span><i style="background:${cs[i % 4]}"></i>strip ${s}</span>`).join('');
})();

// ---- linear_gram ----
(function(){ const k = D.lg, L = k.levels, least = k.pts.reduce((a, b) => a[1] < b[1] ? a : b), cands = [...new Set(k.pts.map(p => p[3]))], ex = Object.keys(k.pf), cs = ['var(--muted)', 'var(--equiv)', 'var(--open)', 'var(--sealed)'];
  $('lg-charts').innerHTML = `<div class="stats">${stat(k.pts.length, 'distances computed (candidate × target × span × level)')}${stat(least[1].toFixed(3), `least distance: ${esc(least[3])} against ${esc(least[4])}, ${esc(least[2])} span, p = ${least[0]}`)}</div>
    <div class="grid2">
    <div class="chart"><h4>Every candidate's distance to its target form</h4><div class="cap">d between the Gram of the linear level vectors and the target form, one dot per candidate, target and span, at each level p; 0 would be equality</div><div id="c-lg-d"></div><div class="legend"><span><i style="background:var(--accent)"></i>cosine span</span><span><i style="background:var(--panel);border:1.5px solid var(--accent)"></i>sine span</span></div></div>
    <div class="chart"><h4>After the run: the photon's Gram against the pole term</h4><div class="cap">post hoc, from <span class="mono">data/posthoc.json</span>: distance of ΦΦᵀ to the pole term, by level, for each exponent</div><div id="c-lg-pf"></div><div class="legend">${ex.map((e, i) => `<span><i style="background:${cs[i % 4]}"></i>exponent ${esc(e)}</span>`).join('')}</div></div></div>`;
  const xi = p => L.indexOf(p), jit = c => (cands.indexOf(c) / Math.max(1, cands.length - 1) - 0.5) * 0.6, ymax = Math.ceil(Math.max(...k.pts.map(p => p[1])) * 10) / 10;
  const mk = span => k.pts.filter(p => p[2] === span).map(p => [xi(p[0]) + jit(p[3]), p[1], `p = ${p[0]}, ${esc(p[2])} span<br>${esc(p[3])}<br>against ${esc(p[4])}: d = ${p[1].toFixed(4)}`]);
  plot($('c-lg-d'), {x: {min: -0.5, max: L.length - 0.5, label: 'level p', ticks: L.map((_, i) => i), fmt: v => String(L[v])}, y: {min: 0, max: ymax, label: 'distance d'}, aria: 'distances by level',
    series: [{color: 'var(--accent)', r: 2.6, pts: mk('cosine')}, {color: 'var(--accent)', r: 2.6, open: true, pts: mk('sine')}]});
  plot($('c-lg-pf'), {x: {min: -0.5, max: L.length - 0.5, label: 'level p', ticks: L.map((_, i) => i), fmt: v => String(L[v])}, y: {min: 0, max: Math.ceil(Math.max(...ex.flatMap(e => k.pf[e].map(p => p[1]))) * 10) / 10, label: 'distance to the pole term'}, aria: 'photon functional against the pole term',
    series: ex.map((e, i) => ({color: cs[i % 4], line: true, r: 3, pts: k.pf[e].map(p => [xi(p[0]), p[1], `exponent ${esc(e)}, p = ${p[0]}<br>d = ${p[1].toFixed(4)}`])}))});
})();

// ---------- the picture: the zeros, the level's kernel, the window, the ladder (all computed here, float64) ----------
(function(){
  const cinv = z => { const d = z[0] * z[0] + z[1] * z[1]; return [z[0] / d, -z[1] / d]; }, cmul = (a, b) => [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]];
  // archKernel τ = Re ψ(1/4 + iτ/2) − log π   (RH.Thesis.archKernel); ψ by its recurrence and asymptotic series
  const arch = tau => { let z = [0.25, tau / 2], acc = 0; while (z[0] < 8){ acc -= cinv(z)[0]; z = [z[0] + 1, z[1]]; }
    const i1 = cinv(z), i2 = cmul(i1, i1), i4 = cmul(i2, i2), i6 = cmul(i4, i2);
    return acc + Math.log(Math.hypot(z[0], z[1])) - i1[0] / 2 - i2[0] / 12 + i4[0] / 120 - i6[0] / 252 - Math.log(Math.PI); };
  const NMAX = 60, LAM = []; for (let n = 2; n <= NMAX; n++){ let p = 0; for (let q = 2; q <= n; q++) if (n % q === 0){ p = q; break; } let m = n; while (m % p === 0) m /= p; if (m === 1) LAM.push([n, Math.log(p), Math.log(n), Math.log(p) / Math.sqrt(n)]); }
  const DT = 0.02, TMAX = 300, AR = new Float64Array(Math.round(TMAX / DT) + 1); for (let i = 0; i < AR.length; i++) AR[i] = arch(i * DT);
  const Kx = (x, tau, a) => { let s = 0; for (const l of LAM){ if (l[0] > x) break; s += l[3] * Math.cos(tau * l[2]); } return a - 2 * s; };
  // the zeros on the line, as sign changes of Hardy's Z by the Riemann–Siegel formula (one correction term)
  const Z = t => { const th = t / 2 * Math.log(t / (2 * Math.PI)) - t / 2 - Math.PI / 8 + 1 / (48 * t) + 7 / (5760 * t * t * t), a = Math.sqrt(t / (2 * Math.PI)), N = Math.floor(a), p = a - N;
    let s = 0; for (let n = 1; n <= N; n++) s += Math.cos(th - t * Math.log(n)) / Math.sqrt(n); const c = Math.cos(2 * Math.PI * p);
    return 2 * s + (N % 2 ? 1 : -1) * Math.pow(a, -0.5) * (Math.abs(c) < 1e-9 ? 0 : Math.cos(2 * Math.PI * (p * p - p - 1 / 16)) / c); };
  const ZEROS = []; for (let t = 10, prev = Z(10); t < 62; t += 0.02){ const v = Z(t + 0.02); if (prev * v < 0){ let lo = t, hi = t + 0.02, flo = prev; for (let k = 0; k < 30; k++){ const m = (lo + hi) / 2, fm = Z(m); if (flo * fm <= 0) hi = m; else { lo = m; flo = fm; } } ZEROS.push((lo + hi) / 2); } prev = v; }
  // the window: h(w) = cos⁴(πw/L) cos(τ₀w) on |w| ≤ L/2, g = h/4 − h″, so that g has no pole moment; ĝ(τ) = (1/4 + τ²) ĥ(τ)
  const I = (u, L) => Math.abs(u) < 1e-9 ? L : 2 * Math.sin(u * L / 2) / u;
  const hb = (tau, L) => { const w = 2 * Math.PI / L; return 0.375 * I(tau, L) + 0.25 * (I(tau - w, L) + I(tau + w, L)) + 0.0625 * (I(tau - 2 * w, L) + I(tau + 2 * w, L)); };
  const ghat = (tau, L, t0) => (0.25 + tau * tau) * 0.5 * (hb(tau - t0, L) + hb(tau + t0, L));
  function draw(){
    const x = +$('sx').value, t0 = +$('st').value, L = Math.log(x); $('sxv').textContent = x.toFixed(1); $('sLv').textContent = L.toFixed(3); $('stv').textContent = t0.toFixed(2);
    // frequency side (weilForm_eq_Kx): the light ĝ² resting on K_x
    let num = 0, den = 0, ar = 0; for (let i = 0; i < AR.length; i++){ const tau = i * DT, g2 = (i ? 1 : 0.5) * ghat(tau, L, t0) ** 2; num += g2 * Kx(x, tau, AR[i]); ar += g2 * AR[i]; den += g2; }
    // lag side (the definition): g in closed form, its overlap A(t) = ∫ g(w) g(w + t) dw, and each orbit's bite
    const k = Math.PI / L, gw = w => { if (Math.abs(w) >= L / 2) return 0; const c = Math.cos(k * w), s = Math.sin(k * w), u = c ** 4, u1 = -4 * k * c ** 3 * s, u2 = k * k * (12 * c * c * s * s - 4 * u); return Math.cos(t0 * w) * (u * (0.25 + t0 * t0) - u2) + 2 * t0 * u1 * Math.sin(t0 * w); };
    // trapezoid on [−L/2, L/2 − t]; the integrand and its slope vanish at both ends
    const cyc = (t0 + 4 * k) * L / (2 * Math.PI), NF = Math.max(1000, Math.ceil(24 * cyc)), NC = Math.max(80, Math.ceil(10 * cyc));
    const A = (t, N) => { if (t >= L) return 0; const h = (L - t) / N; let s = 0; for (let i = 1; i < N; i++){ const w = -L / 2 + i * h; s += gw(w) * gw(w + t); } return s * h; }, A0 = A(0, NF);
    const heard = LAM.filter(l => l[0] <= x), bites = heard.map(l => [l, 2 * l[3] * A(l[2], NF) / A0]), took = bites.reduce((s, b) => s + b[1], 0), back = ar / den, bal = back - took;
    const nh = Math.min(900, Math.max(120, Math.ceil(12 * cyc))), hump = [[0, 1]]; for (let i = 1; i <= nh; i++){ const t = i * L / nh; hump.push([t, A(t, NC) / A0]); } hump.push([Math.log(NMAX) + 0.1, 0]);
    const W = num / den, tol = 20 * Math.max(Math.abs(bal - W), 1e-9), sg = v => (v < 0 ? '−' : '') + Math.abs(v).toPrecision(4), pts = [], gl = []; let lo = 0, hi = 0, gm = 0;
    for (let i = 0; i <= 620; i++){ const tau = i * 0.1, v = Kx(x, tau, arch(tau)); pts.push([tau, v]); lo = Math.min(lo, v); hi = Math.max(hi, v); gm = Math.max(gm, ghat(tau, L, t0) ** 2); }
    lo = Math.floor(lo); hi = Math.ceil(hi); for (let i = 0; i <= 620; i++){ const tau = i * 0.1; gl.push([tau, 0.85 * hi * ghat(tau, L, t0) ** 2 / gm]); }
    $('sstats').innerHTML = stat(heard.length, 'prime powers within earshot (n ≤ x)') + stat((2 * Math.PI / L).toFixed(2), 'finest spacing in τ this window can tell apart, about 2π / log x')
      + stat(sg(back), 'the background on this window: (1/π) ∫ ĝ² · archKernel / ‖g‖²') + stat(sg(took), 'what the orbits take: 2 Σ Λ(n)/√n · A(log n) / A(0)')
      + stat(Math.abs(bal) < tol ? '0 ± ' + tol.toExponential(0) : (bal > 0 ? '+' : '') + sg(bal), `the balance, background − orbits = W(g) / ‖g‖²; the K<sub>x</sub> side gives the same to ${Math.abs(bal - W).toExponential(1)}`)
      + stat(D.story.sealed !== null && x <= D.story.sealed ? 'sealed' : 'not sealed', D.story.sealed !== null ? `this level (every level up to ${D.story.sealed} is sealed)` : 'this level');
    plot($('s-kern'), {h: 340, x: {min: 0, max: 62, label: 'τ: height on the critical line, read as a frequency'}, y: {min: lo, max: hi, label: 'K_x(τ)'}, aria: 'the level kernel and the zeros', hlines: [{y: 0, label: '', color: 'var(--muted)'}],
      series: ZEROS.map(z => ({color: 'var(--live)', line: true, dash: true, r: 0, pts: [[z, lo], [z, hi]]})).concat([{color: 'var(--equiv)', line: true, dash: true, r: 0, pts: gl}, {color: 'var(--accent)', line: true, r: 0, pts}])});
    const tip = b => `n = ${b[0][0]}: lag log n = ${b[0][2].toFixed(3)}, weight Λ(n)/√n = ${b[0][3].toFixed(4)}<br>${b[1] >= 0 ? 'takes' : 'gives back'} ${Math.abs(b[1]).toPrecision(3)}`;
    plot($('s-comb'), {h: 340, x: {min: 0, max: Math.log(NMAX) + 0.1, label: 'lag t: an orbit of n stands at t = log n'}, y: {min: -1.5, max: 1.5, label: 'overlap, and each bite'}, aria: 'the window against its own shift and the bite of each prime power', hlines: [{y: 0, label: '', color: 'var(--muted)'}],
      ranges: [{color: 'var(--muted)', w: 2, pts: LAM.filter(l => l[0] > x).map(l => [l[2], -0.06, 0.06, `n = ${l[0]}: out of earshot<br>lag log n = ${l[2].toFixed(3)}, weight Λ(n)/√n = ${l[3].toFixed(4)}`])},
        {color: 'var(--open)', w: 5, pts: bites.filter(b => b[1] >= 0).map(b => [b[0][2], 0, b[1], tip(b)])}, {color: 'var(--sealed)', w: 5, pts: bites.filter(b => b[1] < 0).map(b => [b[0][2], b[1], 0, tip(b)])}],
      series: [{color: 'var(--ink)', line: true, r: 0, pts: [[L, -1.5], [L, 1.5]]}, {color: 'var(--equiv)', line: true, dash: true, r: 0, pts: hump}]});
    const S = D.story, all = S.fine.map(p => p[1]).concat(S.lock.map(p => p[1])), l10 = Math.floor(Math.log10(Math.min(...all))), xm = Math.max(...S.lock.map(p => p[0])) + 0.5, vl = (v, c) => ({color: c, line: true, r: 0, pts: [[v, Math.pow(10, l10)], [v, 1]]});
    plot($('s-ladder'), {w: 1100, h: 300, x: {min: 1.5, max: xm, label: 'level x', ticks: [...Array(Math.floor(xm) - 1)].map((_, i) => i + 2)}, y: {min: Math.pow(10, l10), max: 1, log: true, label: 'photon-free minimum (log scale)', ticks: dec(l10, 0, 10), fmt: p10}, aria: 'the ladder of levels',
      series: [S.sealed !== null ? vl(S.sealed, 'var(--sealed)') : null, S.open_from !== null ? vl(S.open_from, 'var(--open)') : null, x <= xm ? vl(x, 'var(--ink)') : null].filter(Boolean).concat([
        {color: 'var(--muted)', line: true, r: 2, pts: S.fine.map(p => [p[0], p[1], `x = ${p[0]}<br>λ_PF = ${p[1].toExponential(3)} (photon_inheritance)`])},
        {color: 'var(--accent)', r: 4, pts: S.lock.filter(p => p[2]).map(p => [p[0], p[1], `level ${p[0]}<br>λ_PF = ${p[1].toExponential(3)} (photon_lock, resolved)`])},
        {color: 'var(--accent)', r: 4, open: true, pts: S.lock.filter(p => !p[2]).map(p => [p[0], p[1], `level ${p[0]}<br>λ_PF = ${p[1].toExponential(3)} (photon_lock, not resolved)`])}])});
  }
  // ring the primes: the balance against the aim τ₀. The integrand is band-limited, so the τ grid of step 0.1 loses nothing against 0.02.
  let RES = {x: null, pts: []}, rt = 0, run = 0;
  function curve(){ const x = +$('sx').value, L = Math.log(x), n = Math.round(TMAX / 0.1), K = new Float64Array(n + 1), pts = []; for (let i = 0; i <= n; i++) K[i] = Kx(x, i * 0.1, AR[i * 5]);
    for (let j = 0; j <= 240; j++){ const t0 = j * 0.25; let nu = 0, de = 0; for (let i = 0; i <= n; i++){ const g2 = (i ? 1 : 0.5) * ghat(i * 0.1, L, t0) ** 2; nu += g2 * K[i]; de += g2; } pts.push([t0, nu / de]); }
    RES = {x, pts}; drawRes(); }
  function drawRes(){ if (!RES.pts.length) return; const t0 = +$('st').value, ys = RES.pts.map(p => p[1]), lo = Math.min(0, ...ys), hi = Math.max(...ys) * 1.05, p = RES.pts[Math.min(240, Math.round(t0 / 0.25))];
    plot($('s-res'), {w: 1100, h: 270, x: {min: 0, max: 60, label: 'τ₀: where the window is aimed'}, y: {min: lo, max: hi, label: 'the balance W(g) / ‖g‖²'}, aria: 'the balance against the aim of the window', hlines: [{y: 0, label: '', color: 'var(--muted)'}],
      series: ZEROS.map(z => ({color: 'var(--live)', line: true, dash: true, r: 0, pts: [[z, lo], [z, hi]]})).concat([{color: 'var(--accent)', line: true, r: 0, pts: RES.pts}, {color: 'var(--open)', r: 6, pts: [[p[0], p[1], `aimed at τ₀ = ${p[0].toFixed(2)}<br>balance ${p[1].toPrecision(4)}`]]}])}); }
  const drawAll = () => { draw(); if (RES.x !== +$('sx').value){ clearTimeout(rt); rt = setTimeout(curve, 140); } drawRes(); };
  $('splay').addEventListener('click', () => { if (run){ cancelAnimationFrame(run); run = 0; $('splay').textContent = 'Play: sweep the aim'; return; } $('splay').textContent = 'Stop';
    const step = () => { const e = $('st'), v = +e.value + 0.06; e.value = v > 60 ? 0 : v; drawAll(); run = requestAnimationFrame(step); }; run = requestAnimationFrame(step); });
  ['sx', 'st'].forEach(id => $(id).addEventListener('input', drawAll)); drawAll(); window.__zeros = ZEROS;
})();
'''

if __name__ == '__main__':
    main()
