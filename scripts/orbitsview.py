#!/usr/bin/env python3
"""scripts/orbitsview.py — write dag/viewer/orbits.html: the runs of 2026-11-15 that ask where the orbital frequencies of a
black hole are proportional to log 2, log 3, log 5.

Five receipts: kerr_orbital_235 (circular orbits of a Kerr hole on the record's ladder of spins), kerr_ecc_111 (elliptical
and tilted Kerr orbits, the [111] tilt), mp_orbital_235 and its rerun mp_orbital_235_v2 (Myers–Perry holes, dimension by
dimension), slot_rule (one slot per prime at extremal cells of even dimension). For each: its question and recorded
verdict from compute/INDEX.md, charts drawn from its data/*.json, and its RESULTS.md shown as written. Every number on the
page is read from those files when this script runs; nothing is typed in. The receipts edited no Lean statement and say
nothing about RH; the page does not either. No library: HTML, CSS and JS inline (scripts/receiptlib.py).
Run from the repo root with /usr/bin/python3 (standard library only)."""
import html, os, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import receiptlib as L  # noqa: E402

KO, KE, MP1, MP2, SR = ('2026-11-15_kerr_orbital_235', '2026-11-15_kerr_ecc_111', '2026-11-15_mp_orbital_235',
                        '2026-11-15_mp_orbital_235_v2', '2026-11-15_slot_rule')
NATURAL = ['r', 'th', 'ph']   # kerr_ecc_111: radial, polar, azimuthal on log 2, log 3, log 5


def main():
    idx = L.index_rows()
    res = {r: L.results(r) for r in (KO, KE, MP1, MP2, SR)}
    ko, ke, mp, sr = L.data(KO, 'results.json'), L.data(KE, 'results.json'), L.data(MP2, 'results.json'), L.data(SR, 'results.json')
    mp_ph, sr_ph = L.data(MP2, 'posthoc.json'), L.data(SR, 'posthoc.json')

    # ---- kerr_orbital_235 ----
    best = ko['best']
    d_ko = {
        'target': [best['target_r'], best['target_theta']],
        'rungs': sorted(([float(k), v['delta'], v['x']] for k, v in best['named_rungs'].items())),
        'ladder': [{'a': l['assignment'], 's': l['spin_sign'], 'd': l['best_delta'], 'D': l['best_D'], 'x': l['best_x']} for l in ko['ladder']],
        'best': {'d': best['best_delta'], 'D': best['best_D'], 'x': best['best_x'], 'a': best['a']},
        'exact': [{'as': k, 'a': s['a'], 'x': s['x'], 'sub': s['sub_extremal']} for k, v in ko['exact_solutions'].items() for s in v],
        'controls': ko['controls_pass'],
    }

    # ---- kerr_ecc_111 ----
    tilts = {}
    for key, v in ke['every_tilt'].items():
        pts = [[s['e'], s['a'], s['L_sign'], s['r_peri'], s['r_apo']] for s in v['solutions']
               if s['log2_log3_log5'] == NATURAL and s['direction'] == 'pro']
        tilts[key] = sorted(pts)
    # the spin the circle needs at each tilt: the least spin among the natural-order solutions of least eccentricity
    circle = []
    for key, pts in tilts.items():
        if pts:
            e0 = min(p[0] for p in pts)
            circle.append([float(key), min(p[1] for p in pts if p[0] == e0 and p[2] > 0)])
    allnat = [(p[1], p[0], float(k)) for k, pts in tilts.items() for p in pts]
    amin = min(allnat)
    d_ke = {'tilts': {k: [[p[0], p[1], p[2], p[3], p[4]] for p in v] for k, v in tilts.items()}, 'circle': sorted(circle),
            'least': {'a': amin[0], 'e': amin[1], 'tilt': amin[2]},
            'f1': ke['F1_count_111_with_horizon'], 'f2': ke['F2_count_any_tilt_with_horizon'], 'n111': ke['count_111_any_spin'],
            'named': ke['named_spins']['spins'], 'named_solutions': len(ke['named_spins']['solutions']), 'controls': ke['controls_pass']}

    # ---- mp_orbital_235_v2 ----
    cells = []
    for d, v in mp['M3'].items():
        # a stored mismatch of 1 is a frequency that is zero (d = 5: the radial one at every radius), not a near match:
        # the write-up's table lists those cells as "none", and so does the chart
        st = [r for r in v['rows'] if r['stable_orbit'] and r['delta'] < 0.999]
        un = [r for r in v['rows'] if not r['stable_orbit'] and r['delta'] < 0.999]
        b = min(st, key=lambda r: r['delta']) if st else None
        ex = [r for r in mp['M2'] if r['d'] == int(d) and r['case'] == ('A' if d == '4' else 'E') and r['stable_orbit']]
        ratio = lambda r: r.get('a_over_aext', r.get('a_over_M', r['a'] / v['a_ext']))
        near = min(ex, key=ratio) if ex else None
        cells.append({'d': int(d), 'rows': len(v['rows']), 'band': v['stable_root+1'], 'r_ext': v['r_ext'],
                      'stable': None if b is None else {'d': b['delta'], 'as': b['log2_log3_log5'], 'rr': b['r_over_rext']},
                      'unstable': min(r['delta'] for r in un) if un else None,
                      'near': None if near is None else {'q': ratio(near), 'as': near['log2_log3_log5'], 'h': near['horizon']}})
    six = [{'a': r['a'], 'r': r['r'], 'as': r['log2_log3_log5']} for r in mp['M2'] if r['d'] == 6 and r['horizon'] and r['stable_orbit']]
    d_mp = {'cells': cells, 'six': six, 'n_h': mp['F2_count_horizon'], 'n_hs': mp['F2_count_horizon_stable_orbit'],
            'matches': len(mp['M2']), 'posthoc': mp_ph, 'controls': mp['controls_pass']}

    # ---- slot_rule: the exact solutions on stable orbits, the spin of each prime's plane in units of r_e ----
    sols = []
    for x in sr_ph['N6_every_order_fine_search']:
        if x['stable_orbit']:
            half, plane, orbit = x['primes_on_half_plane_orbit']
            sols.append({'N': 6, 'half': half, 'orbit': orbit, 're': x['r_e'], 'rr': x['r_over_r_e'],
                         'spin': {str(plane): x['a2'], str(orbit): x['a1']}})
    for x in sr['N8']:
        if x['stable_orbit']:
            half, p2, p3, orbit = x['primes_on_half_plane2_plane3_orbit']
            sols.append({'N': 8, 'half': half, 'orbit': orbit, 're': x['r_e'], 'rr': x['r_over_r_e'],
                         'spin': {str(p2): x['a2'], str(p3): x['a3'], str(orbit): x['a1']}})
    unstable = ([x['primes_on_half_plane_orbit'] for x in sr_ph['N6_every_order_fine_search'] if not x['stable_orbit']]
                + [x['primes_on_half_plane2_plane3_orbit'] for x in sr['N8'] if not x['stable_orbit']])
    d_sr = {'sols': sols, 'unstable': unstable, 'null6': sr['null6'], 'null8': sr['null8'], 'controls': sr['controls_pass']}

    runs = [idx[r] for r in (KO, KE, MP1, MP2, SR)]
    over = ''.join(f'<tr><td class="n">{r["date"]}</td><td><a class="mono" href="#{a}">{html.escape(r["name"])}</a></td>'
                   f'<td><span class="badge {L.vclass(r["v"])}">{html.escape(r["v"])}</span></td><td>{res[r["id"]]["verdict"]}</td></tr>'
                   for r, a in zip(runs, ('ko-s', 'ke-s', 'mp-s', 'mp-s', 'sr-s')))
    body = f'''
<section id="q-s">
  <h2>Three frequencies and three primes</h2>
  <p class="lede">A bound orbit around a rotating black hole has three frequencies. These five runs ask where they are in
  the ratio log 2 : log 3 : log 5 (each prime's term in the Weil form is 2 cos(τ log p), so these are the frequencies of the
  first three prime terms). Each run is a computation with its own controls; none edits a Lean statement. Below, each
  run's question and recorded verdict come from <span class="mono">compute/INDEX.md</span>, the charts from its data files,
  and its findings are its <span class="mono">RESULTS.md</span>, as written, including what each run does not say.</p>
  <div class="tbl" style="margin-bottom:14px"><table><thead><tr><th>date</th><th>run</th><th>verdict</th><th>its VERDICT line</th></tr></thead><tbody>{over}</tbody></table></div>
  <div class="chart" style="max-width:560px"><h4>The target</h4><div class="cap">the two ratios the runs solve for, as stored in <span class="mono">kerr_orbital_235</span>: log 2 / log 5 and log 3 / log 5</div><div id="c-target"></div></div>
</section>

<section id="ko-s">
  <h2>Circular orbits of a Kerr hole on the ladder</h2>
  {L.receipt_head(idx[KO], res[KO])}
  <div class="stats" id="ko-stats"></div>
  <div class="grid2">
    <div class="chart"><h4>Mismatch along the ladder</h4><div class="cap">natural assignment (radial, vertical, azimuthal on log 2, log 3, log 5), turning with the hole: least mismatch δ over the radius at each named rung D. δ is the larger of the two relative errors of the frequency ratios.</div><div id="c-ko-rungs"></div></div>
    <div class="chart"><h4>Every assignment</h4><div class="cap">least mismatch δ over the radius and the rungs 2 ≤ D ≤ 40, for each of the six assignments and both directions</div><div id="c-ko-assign"></div>
      <div class="legend"><span><i style="background:var(--accent)"></i>turning with the hole</span><span><i style="background:var(--muted)"></i>against it</span></div></div>
  </div>
  {L.written(res[KO], keep=('The ladder', 'The exact solutions'))}
</section>

<section id="ke-s">
  <h2>Elliptical and tilted Kerr orbits</h2>
  {L.receipt_head(idx[KE], res[KE])}
  <div class="controls">
    <div class="ctl"><label for="ot">tilt of the orbit = <b id="otv"></b></label><input id="ot" type="range" min="0" max="1" step="1" value="0"></div>
    <div class="ctl"><label for="oe">eccentricity e = <b id="oev"></b></label><input id="oe" type="range" min="0" max="1" step="1" value="0"></div>
    <button class="btn" id="oplay">Run the orbit</button>
  </div>
  <div class="stats" id="ostats"></div>
  <div class="grid2">
    <div class="chart"><h4>The orbit that carries log 2, log 3, log 5</h4><div class="cap">the stored match of least spin at this tilt and eccentricity: the path runs between its stored pericentre and apocentre once per radial period, between its turning latitudes once per polar period, and once round per azimuthal period, the three rates in the ratio log 2 : log 3 : log 5. Drawn from the frequencies and the stored radii, not integrated from the metric.</div><div id="opic" class="pic"></div>
      <div class="legend"><span><i style="background:var(--open)"></i>the ring singularity, radius a (no horizon at this spin)</span><span><i class="ln" style="color:var(--muted)"></i>r = M, the horizon of the extremal hole</span><span><i class="ln" style="color:var(--accent)"></i>turning latitudes</span></div></div>
    <div class="chart"><h4>Three motions, three primes</h4><div class="cap">the phase of each motion: in and out (radial), up and down (polar), round (azimuthal)</div><div id="odials" class="pic"></div></div>
  </div>
  <div class="stats" id="ke-stats"></div>
  <div class="grid2">
    <div class="chart"><h4>The spin an exact match needs, against eccentricity</h4><div class="cap">every solution of the natural order found at each tilt; one dot per solution, coloured by tilt. Above a = M there is no horizon.</div><div id="c-ke-ecc"></div>
      <div class="legend" id="ke-legend"></div></div>
    <div class="chart"><h4>The spin the circle needs, by tilt</h4><div class="cap">at each tilt, the least spin among the natural-order solutions of least eccentricity</div><div id="c-ke-tilt"></div></div>
  </div>
  {L.written(res[KE], keep=('Finds',))}
</section>

<section id="mp-s">
  <h2>Myers–Perry holes, dimension by dimension</h2>
  {L.receipt_head(idx[MP2], res[MP2])}
  <div class="stats" id="mp-stats"></div>
  <div class="grid2">
    <div class="chart"><h4>How close each extremal equal-spin cell comes</h4><div class="cap">least mismatch δ on a stable orbit of the extremal cell, by spacetime dimension; hollow where the least is on an unstable orbit</div><div id="c-mp-cell"></div>
      <div class="legend"><span><i style="background:var(--accent)"></i>stable orbit</span><span><i style="background:var(--panel);border:1.5px solid var(--muted)"></i>unstable orbit</span></div></div>
    <div class="chart"><h4>The nearest exact match above each extremal cell</h4><div class="cap">spin of the nearest exact match on a stable orbit, as its excess over the extremal spin, a / a_ext − 1 (d = 4: over M)</div><div id="c-mp-near"></div></div>
  </div>
  <div class="chart" style="margin-bottom:14px"><h4>Six dimensions: the exact matches on stable orbits outside a horizon</h4><div class="cap">one spin, the orbit in the plane that does not spin: spin a and orbit radius r of each match (units μ = 1); hover for the three frequencies it uses</div><div id="c-mp-six"></div></div>
  {L.written(res[MP2], keep=('Finds',))}
  <h4 style="margin:18px 0 6px;font-size:14px">The first run, which this one reruns</h4>
  {L.receipt_head(idx[MP1], res[MP1])}
  {L.written(res[MP1])}
</section>

<section id="sr-s">
  <h2>One slot per prime</h2>
  {L.receipt_head(idx[SR], res[SR])}
  <div class="chart" style="margin-bottom:14px"><h4>The slots: rotation planes and the half</h4><div class="cap">each exact solution on a stable orbit of an extremal cell: a circle for each rotation plane, a line for the leftover direction (the half), each carrying one prime and turning at the rate log p; a circle's radius is its plane's spin in units of r_e, and the orbit's own plane is drawn solid</div><div id="slots" class="pic"></div></div>
  <div class="stats" id="sr-stats"></div>
  <div class="grid2">
    <div class="chart"><h4>The spin of each prime's plane</h4><div class="cap">the exact solutions on stable orbits of extremal cells: spin of the plane that carries each prime, in units of the horizon radius r_e (the half carries log 2 and has no spin)</div><div id="c-sr-spin"></div>
      <div class="legend" id="sr-legend"></div></div>
    <div class="chart"><h4>How often random numbers fit as well</h4><div class="cap">share of random target sets (ratios within ±50% of the primes' own) with a stable extremal solution in the same assignment; the write-up calls these lower bounds</div><div id="c-sr-null"></div></div>
  </div>
  {L.written(res[SR], keep=('Finds',))}
</section>
'''
    footer = ('Generated by <span class="mono">scripts/orbitsview.py</span>. Questions and verdicts: the rows of <span class="mono">compute/INDEX.md</span>. '
              'Charts: <span class="mono">data/results.json</span> and <span class="mono">data/posthoc.json</span> of each receipt under '
              '<span class="mono">compute/receipts/2026-11-15_*</span>, read when the page was generated. Findings: each receipt\'s '
              '<span class="mono">RESULTS.md</span>, as written. No number on this page is a status of a Lean statement.')
    out = L.P('dag', 'viewer', 'orbits.html')
    with open(out, 'w', encoding='utf-8') as f:
        f.write(L.page('orbits.html', 'Orbits and log 2, log 3, log 5',
                       [('q-s', 'Question'), ('ko-s', 'Kerr, circular'), ('ke-s', 'Kerr, elliptical'), ('mp-s', 'Myers–Perry'), ('sr-s', 'Slot rule')],
                       body, footer, {'ko': d_ko, 'ke': d_ke, 'mp': d_mp, 'sr': d_sr}, SCRIPT))
    print(f'orbitsview: verdicts {[idx[r]["v"] for r in (KO, KE, MP1, MP2, SR)]}; kerr ladder least {d_ko["best"]["d"]:.5f} at D = {d_ko["best"]["D"]}; '
          f'ecc least spin {d_ke["least"]["a"]:.5f} (e = {d_ke["least"]["e"]}, tilt {d_ke["least"]["tilt"]}), circle by tilt '
          f'{[(t, round(a, 5)) for t, a in d_ke["circle"] if t in (0, 15, 30, 45, 54.7356, 60, 75, 85)]}; '
          f'MP cells {[(c["d"], round(c["stable"]["d"], 5) if c["stable"] else None, round(c["near"]["q"], 5) if c["near"] else None) for c in cells]}; '
          f'six-dim matches {len(six)}; slot solutions {[(s["N"], {k: round(v / s["re"], 3) for k, v in s["spin"].items()}) for s in sols]}; '
          f'wrote dag/viewer/orbits.html ({os.path.getsize(out) // 1024} KB)')


SCRIPT = r'''
const stat = (v, l) => `<div class="stat"><b>${v}</b><span>${l}</span></div>`;
const AS = {r: 'radial', th: 'polar', ph: 'azimuthal', perp: 'vertical', Om: 'orbital Ω', al: 'half ω_α', p: 'second plane ω_p', '+': 'ω₊', '-': 'ω₋'};
const asg = a => a.map((k, i) => `${AS[k] || k} on log ${[2, 3, 5][i]}`).join(', ');

// ---- the target ----
(function(){ const t = D.ko.target;
  bars($('c-target'), {h: 220, y: {max: 1, label: 'frequency over the largest'}, aria: 'the target ratios',
    cats: [{label: 'log 2 / log 5', bars: [{v: t[0], text: t[0].toFixed(5)}]}, {label: 'log 3 / log 5', bars: [{v: t[1], text: t[1].toFixed(5)}]}, {label: 'log 5 / log 5', bars: [{v: 1, text: '1'}]}]}); })();

// ---- kerr_orbital_235 ----
(function(){ const k = D.ko;
  $('ko-stats').innerHTML = stat(k.best.d.toFixed(4), `least mismatch on the ladder, at rung D = ${k.best.D} (a = ${k.best.a} M), r = ${k.best.x.toFixed(3)} M`)
    + k.exact.map(e => stat(e.a.toFixed(5) + ' M', `spin of an exact solution (r = ${e.x.toFixed(5)} M); ${e.sub ? 'below' : 'above'} the extremal bound a = M`)).join('')
    + stat(k.controls ? 'pass' : 'fail', 'controls');
  plot($('c-ko-rungs'), {x: {min: 1.8, max: 36, log: true, label: 'rung D (log scale)', ticks: k.rungs.map(r => r[0]), fmt: v => String(+v.toPrecision(3))},
    y: {min: 0, max: 0.42, label: 'least mismatch δ'}, aria: 'mismatch along the ladder',
    series: [{pts: k.rungs.map(r => [r[0], r[1], `rung D = ${+r[0].toPrecision(6)}<br>δ = ${r[1].toFixed(4)} at r = ${r[2].toFixed(3)} M`]), line: true}]});
  const names = [...new Set(k.ladder.map(l => l.a))];
  bars($('c-ko-assign'), {y: {max: 1.4, label: 'least mismatch δ'}, b: 58, aria: 'least mismatch by assignment',
    cats: names.map(n => ({label: n.replace(/=log/g, ' ').replace(/ (theta|phi)/g, '\n$1'), bars: ['prograde', 'retrograde'].map(sg => { const l = k.ladder.find(x => x.a === n && x.s === sg);
      return {v: l.d, color: sg === 'prograde' ? 'var(--accent)' : 'var(--muted)', text: l.d.toFixed(3), tip: `${esc(n)}, ${sg}<br>δ = ${l.d.toFixed(4)} at D = ${l.D}, r = ${l.x.toFixed(3)} M`}; })}))});
})();

// ---- kerr_ecc_111 ----
(function(){ const k = D.ke, keys = Object.keys(k.tilts).filter(t => k.tilts[t].length).sort((a, b) => a - b);
  const col = t => Math.abs(t - 54.7356) < 0.01 ? 'var(--open)' : `hsl(${215 - 150 * t / 85} 62% 52%)`;
  $('ke-stats').innerHTML = stat(k.least.a.toFixed(5) + ' M', `least spin of a natural-order match found (eccentricity ${k.least.e}, tilt ${k.least.tilt}°)`)
    + stat(k.f2, 'matches at any tilt on a hole with a horizon (a ≤ M)') + stat(k.f1, 'at the [111] tilt on a hole with a horizon')
    + stat(k.n111, 'matches at the [111] tilt, any spin, any order') + stat(k.named_solutions, `matches at the ${Object.keys(k.named).length} named spins`) + stat(k.controls ? 'pass' : 'fail', 'controls');
  const all = keys.flatMap(t => k.tilts[t].map(p => p[1])), ymax = Math.min(1.8, Math.max(...all) * 1.02);
  plot($('c-ke-ecc'), {x: {min: 0, max: 1, label: 'eccentricity e'}, y: {min: 0.98, max: ymax, label: 'spin a / M of the match'}, aria: 'needed spin against eccentricity',
    hlines: [{y: 1, label: 'a = M'}],
    series: keys.map(t => ({color: col(+t), r: Math.abs(t - 54.7356) < 0.01 ? 3 : 2.2, pts: k.tilts[t].map(p => [p[0], p[1], `tilt ${(+t).toFixed(2)}°, e = ${p[0]}<br>a = ${p[1].toFixed(5)} M${p[2] < 0 ? '<br>angular momentum negative' : ''}`])}))});
  $('ke-legend').innerHTML = `<span><i style="background:${col(0)}"></i>tilt 0° (equatorial)</span><span><i style="background:${col(45)}"></i>45°</span><span><i style="background:${col(85)}"></i>85°</span><span><i style="background:var(--open)"></i>[111] tilt, 54.74°</span>`;
  plot($('c-ke-tilt'), {x: {min: 0, max: 90, label: 'tilt (degrees)', ticks: [0, 15, 30, 45, 60, 75, 90]}, y: {min: 0.98, max: Math.max(...k.circle.map(c => c[1])) * 1.03, label: 'spin a / M the circle needs'},
    aria: 'needed spin of the circle by tilt', hlines: [{y: 1, label: 'a = M'}],
    series: [{pts: k.circle.filter(c => Math.abs(c[0] - 54.7356) > 0.01).map(c => [c[0], c[1], `tilt ${c[0]}°<br>a = ${c[1].toFixed(5)} M`]), line: true},
      {color: 'var(--open)', r: 4.5, pts: k.circle.filter(c => Math.abs(c[0] - 54.7356) < 0.01).map(c => [c[0], c[1], `[111] tilt, ${c[0]}°<br>a = ${c[1].toFixed(5)} M`])}]});
})();

// ---- mp_orbital_235_v2 ----
(function(){ const k = D.mp, ph = k.posthoc;
  $('mp-stats').innerHTML = stat(k.matches, 'exact matches listed') + stat(k.n_h, 'of them on a hole with a horizon') + stat(k.n_hs, 'of those on a stable orbit')
    + Object.keys(ph).map(d => stat((100 * ph[d].chance_rate_stable_orbits).toFixed(1) + '%', `after the run: random targets as close on a stable orbit, d = ${d}`)).join('') + stat(k.controls ? 'pass' : 'fail', 'controls');
  bars($('c-mp-cell'), {y: {max: 0.3, label: 'least mismatch δ'}, aria: 'least mismatch at the extremal cell by dimension',
    cats: k.cells.map(c => ({label: 'd = ' + c.d, bars: [c.stable ? {v: c.stable.d, text: c.stable.d < 0.01 ? c.stable.d.toFixed(5) : c.stable.d.toFixed(3),
        tip: `d = ${c.d}<br>δ = ${c.stable.d.toFixed(5)} at ${c.stable.rr.toFixed(4)} horizon radii<br>${asg(c.stable.as)}${c.unstable !== null ? '<br>least on an unstable orbit: ' + c.unstable.toFixed(5) : ''}`}
      : {v: null, text: 'none'}]}))});
  plot($('c-mp-near'), {x: {min: 3, max: 25, label: 'spacetime dimension d', ticks: k.cells.map(c => c.d)}, y: {min: 5e-4, max: 0.06, log: true, label: 'a / a_ext − 1 (log scale)', fmt: v => String(v)},
    aria: 'nearest exact match above the extremal cell',
    series: [{pts: k.cells.filter(c => c.near).map(c => [c.d, c.near.q - 1, `d = ${c.d}<br>a = ${c.near.q.toFixed(5)} a_ext${c.near.h ? '' : ' (no horizon)'}<br>${asg(c.near.as)}`]), line: true}]});
  const A = k.six.map(s => s.a), Rr = k.six.map(s => s.r);
  plot($('c-mp-six'), {w: 1100, h: 250, x: {min: Math.floor(Math.min(...A) * 2) / 2, max: Math.ceil(Math.max(...A) * 2) / 2, label: 'spin a'}, y: {min: 0, max: Math.ceil(Math.max(...Rr)), label: 'orbit radius r'},
    aria: 'the six-dimensional exact matches', series: [{r: 5, pts: k.six.map(s => [s.a, s.r, `a = ${s.a.toFixed(4)}, r = ${s.r.toFixed(4)}<br>${asg(s.as)}`])}]});
})();

// ---- slot_rule ----
(function(){ const k = D.sr, cols = ['var(--accent)', 'var(--sealed)', 'var(--equiv)'];
  $('sr-stats').innerHTML = k.sols.map(s => stat((s.rr).toFixed(5) + ' r_e', `N = ${s.N}: radius of the stable orbit, the orbit's plane on log ${s.orbit}, the half on log ${s.half}`)).join('')
    + stat(k.unstable.length, 'other exact solutions, all on unstable orbits') + stat(k.controls ? 'pass' : 'fail', 'controls');
  plot($('c-sr-spin'), {x: {min: 2, max: 8, label: 'prime carried by the plane', ticks: [3, 5, 7]}, y: {min: 0, max: 4, label: 'spin of the plane / r_e'}, aria: 'spin of each prime plane',
    series: k.sols.map((s, i) => ({color: cols[i], line: true, r: 4.5, pts: Object.keys(s.spin).sort((a, b) => a - b).map(p => [+p, s.spin[p] / s.re, `N = ${s.N}, orbit's plane on log ${s.orbit}<br>plane on log ${p}: spin ${s.spin[p].toFixed(6)} = ${(s.spin[p] / s.re).toFixed(3)} r_e${+p === s.orbit ? ' (the orbit\'s plane)' : ''}`])}))});
  $('sr-legend').innerHTML = k.sols.map((s, i) => `<span><i style="background:${cols[i]}"></i>N = ${s.N}, orbit's plane on log ${s.orbit}</span>`).join('');
  bars($('c-sr-null'), {y: {max: 1, label: 'share of random sets that fit'}, aria: 'random sets that fit',
    cats: [['N = 6', k.null6], ['N = 8', k.null8]].map(([l, n]) => ({label: `${l}\n${n.with_a_stable_extremal_solution} of ${n.targets}`, bars: [{v: n.rate, text: (100 * n.rate).toFixed(1) + '%', color: 'var(--muted)',
      tip: `${l}: ${n.with_a_stable_extremal_solution} of ${n.targets} random sets have a stable extremal solution in the same assignment`}]}))});
})();

// ---------- the pictures: the orbit round the hole, the three motions, the slots ----------
const LG = [Math.log(2), Math.log(3), Math.log(5), Math.log(7)];
let CLOCK = 0, RUNNING = false, LASTTS = 0;
const TKEYS = Object.keys(D.ke.tilts).filter(t => D.ke.tilts[t].some(p => p[2] > 0)).sort((a, b) => a - b);
function orbitSel(){ const key = TKEYS[+$('ot').value], sols = D.ke.tilts[key].filter(p => p[2] > 0), es = [...new Set(sols.map(p => p[0]))].sort((a, b) => a - b);
  $('oe').max = es.length - 1; if (+$('oe').value > es.length - 1) $('oe').value = es.length - 1;
  const e = es[Math.min(+$('oe').value, es.length - 1)], s = sols.filter(p => p[0] === e).reduce((a, b) => a[1] < b[1] ? a : b);
  return {tilt: +key, e, a: s[1], rp: s[3], ra: s[4]}; }
function drawOrbit(){
  const o = orbitSel(), W = 520, H = 400, cx = W / 2, cy = H / 2 + 10, az = 0.5, el = 0.42, sc = (W / 2 - 24) / (o.ra * 1.02), tilt = o.tilt * Math.PI / 180, pl = o.rp * (1 + o.e);
  $('otv').textContent = o.tilt.toFixed(2) + '°' + (Math.abs(o.tilt - 54.7356) < 0.01 ? ' (the [111] tilt)' : ''); $('oev').textContent = o.e < 0.001 ? '0 (circle)' : o.e;
  const pr = (x, y, z) => { const X = x * Math.cos(az) - y * Math.sin(az), Y = x * Math.sin(az) + y * Math.cos(az); return [cx + sc * X, cy + sc * Y * Math.sin(el) - sc * z * Math.cos(el), Y]; };
  const pos = t => { const r = pl / (1 + o.e * Math.cos(LG[0] * t)), lat = tilt * Math.sin(LG[1] * t), ph = LG[2] * t; return [r * Math.cos(lat) * Math.cos(ph), r * Math.cos(lat) * Math.sin(ph), r * Math.sin(lat)]; };
  const ring = (r, z, n = 90) => { let d = ''; for (let i = 0; i <= n; i++){ const a = 2 * Math.PI * i / n, q = pr(r * Math.cos(a), r * Math.sin(a), z); d += (i ? 'L' : 'M') + q[0].toFixed(1) + ',' + q[1].toFixed(1); } return d; };
  let s = `<path d="${ring(o.ra, 0)}" fill="none" stroke="var(--grid)"/><path d="${ring(o.rp, 0)}" fill="none" stroke="var(--grid)"/>`;
  if (tilt > 0.01) [1, -1].forEach(g => { s += `<path d="${ring(o.rp * Math.cos(tilt), g * o.rp * Math.sin(tilt))}" fill="none" stroke="var(--accent)" stroke-width="1" stroke-dasharray="4 3" opacity=".7"/>`; });
  const T = 2 * Math.PI * 7 / LG[2], N = 900; let seg = [], prev = null;
  for (let i = 0; i <= N; i++){ const q = pr(...pos(T * i / N)); if (prev){ const near = (q[2] + prev[2]) / 2 > 0; s += `<line x1="${prev[0].toFixed(1)}" y1="${prev[1].toFixed(1)}" x2="${q[0].toFixed(1)}" y2="${q[1].toFixed(1)}" stroke="var(--accent)" stroke-width="${near ? 1.3 : .8}" opacity="${near ? .85 : .3}"/>`; } prev = q; }
  const z0 = pr(0, 0, 0), top = pr(0, 0, Math.max(1.6, o.rp * 0.9));
  s += `<line x1="${z0[0]}" y1="${z0[1]}" x2="${top[0]}" y2="${top[1]}" stroke="var(--muted)" stroke-width="1.2"/><text x="${top[0] + 5}" y="${top[1]}">spin axis</text>`;
  s += o.a > 1 ? `<path d="${ring(1, 0)}" fill="none" stroke="var(--muted)" stroke-dasharray="5 4"/><path d="${ring(o.a, 0)}" fill="none" stroke="var(--open)" stroke-width="2.2"/>`
               : `<circle cx="${z0[0]}" cy="${z0[1]}" r="${sc * (1 + Math.sqrt(1 - o.a * o.a))}" fill="var(--ink)"/>`;
  s += `<circle id="odot" r="5" fill="var(--ink)"/>`;
  $('opic').innerHTML = `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="the orbit round the hole">${s}</svg>`;
  $('ostats').innerHTML = stat(o.a.toFixed(5) + ' M', 'spin this orbit needs') + stat(o.a > 1 ? 'none' : (1 + Math.sqrt(1 - o.a * o.a)).toFixed(3) + ' M', o.a > 1 ? 'horizon: the spin is above M' : 'horizon radius')
    + stat(o.rp.toFixed(3) + ' M', 'pericentre') + stat(o.ra.toFixed(3) + ' M', 'apocentre') + stat(((o.a - 1) * 100).toFixed(2) + '%', 'spin above the limit of a black hole');
  drawOrbit.pos = t => pr(...pos(t)); frame();
}
function dials(){ const names = ['radial: in and out', 'polar: up and down', 'azimuthal: round'], W = 520, H = 190, R = 52; let s = '';
  names.forEach((n, i) => { const cxi = 90 + i * 170, a = LG[i] * CLOCK - Math.PI / 2;
    s += `<circle cx="${cxi}" cy="80" r="${R}" fill="none" stroke="var(--line)"/><line x1="${cxi}" y1="80" x2="${(cxi + R * Math.cos(a)).toFixed(1)}" y2="${(80 + R * Math.sin(a)).toFixed(1)}" stroke="${PCOL[i]}" stroke-width="2.4"/><circle cx="${(cxi + R * Math.cos(a)).toFixed(1)}" cy="${(80 + R * Math.sin(a)).toFixed(1)}" r="4.5" fill="${PCOL[i]}"/>`
      + `<text class="ink" x="${cxi}" y="158" text-anchor="middle">log ${[2, 3, 5][i]} = ${LG[i].toFixed(4)}</text><text x="${cxi}" y="174" text-anchor="middle">${n}</text>`; });
  $('odials').innerHTML = `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="the three phases">${s}</svg>`; }
const PCOL = ['var(--open)', 'var(--sealed)', 'var(--equiv)', 'var(--live)'];
function slots(){ const S = D.sr.sols, W = 1100, H = 250, cw = W / S.length; let s = '';
  S.forEach((sol, j) => { const primes = Object.keys(sol.spin).map(Number).sort((a, b) => a - b), n = primes.length + 1, x0 = j * cw, gap = cw / (n + .4), amax = Math.max(...S.flatMap(q => Object.values(q.spin).map(v => v / q.re)));
    s += `<text class="ink" x="${x0 + cw / 2}" y="18" text-anchor="middle">N = ${sol.N}: ${primes.length} plane${primes.length === 1 ? '' : 's'} and a half; the orbit at ${sol.rr.toFixed(3)} r_e</text>`;
    const hx = x0 + gap * .7, hy = 130, hl = 34, ph = Math.sin(Math.log(sol.half) * CLOCK);      // the half: one direction, no rotation plane
    s += `<line x1="${hx}" y1="${hy - hl}" x2="${hx}" y2="${hy + hl}" stroke="var(--muted)" stroke-width="2"/><circle cx="${hx}" cy="${(hy + hl * ph).toFixed(1)}" r="5" fill="${PCOL[0]}"/><text class="ink" x="${hx}" y="${hy + 62}" text-anchor="middle">log ${sol.half}</text><text x="${hx}" y="${hy + 78}" text-anchor="middle">the half</text>`;
    primes.forEach((p, i) => { const cxp = x0 + gap * (i + 1.75), r = 14 + 40 * (sol.spin[p] / sol.re) / amax, a = Math.log(p) * CLOCK - Math.PI / 2, col = PCOL[[2, 3, 5, 7].indexOf(p)], own = p === sol.orbit;
      s += `<circle cx="${cxp}" cy="${hy}" r="${r.toFixed(1)}" fill="none" stroke="${col}" stroke-width="${own ? 2.6 : 1.3}"${own ? '' : ' stroke-dasharray="5 4"'} data-tip="N = ${sol.N}: the plane on log ${p}${own ? ' (the orbit\'s plane)' : ''}<br>spin ${sol.spin[p].toFixed(6)} = ${(sol.spin[p] / sol.re).toFixed(3)} r_e"/><circle cx="${(cxp + r * Math.cos(a)).toFixed(1)}" cy="${(hy + r * Math.sin(a)).toFixed(1)}" r="5" fill="${col}"/>`
        + `<text class="ink" x="${cxp}" y="${hy + 62}" text-anchor="middle">log ${p}</text><text x="${cxp}" y="${hy + 78}" text-anchor="middle">${own ? 'the orbit\'s plane' : 'plane'}</text>`; }); });
  $('slots').innerHTML = `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="the slots of each solution">${s}</svg>`; }
function frame(){ const d = $('odot'); if (d && drawOrbit.pos){ const q = drawOrbit.pos(CLOCK); d.setAttribute('cx', q[0].toFixed(1)); d.setAttribute('cy', q[1].toFixed(1)); } dials(); slots(); }
function run(ts){ if (!RUNNING) return; if (ts - LASTTS > 33){ CLOCK += 0.045; LASTTS = ts; frame(); } requestAnimationFrame(run); }
$('ot').max = TKEYS.length - 1; $('ot').value = Math.max(0, TKEYS.findIndex(t => Math.abs(t - 54.7356) < 0.01));
(function(){ const es = [...new Set(D.ke.tilts[TKEYS[+$('ot').value]].filter(p => p[2] > 0).map(p => p[0]))].sort((a, b) => a - b);   // start near e = 0.5
  $('oe').max = es.length - 1; $('oe').value = es.reduce((bi, e, i) => Math.abs(e - 0.5) < Math.abs(es[bi] - 0.5) ? i : bi, 0); })();
['ot', 'oe'].forEach(id => $(id).addEventListener('input', drawOrbit));
$('oplay').addEventListener('click', () => { RUNNING = !RUNNING; $('oplay').classList.toggle('on', RUNNING); $('oplay').textContent = RUNNING ? 'Stop' : 'Run the orbit'; if (RUNNING) requestAnimationFrame(run); });
drawOrbit();
'''

if __name__ == '__main__':
    main()
