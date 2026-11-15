#!/usr/bin/env python3
"""scripts/loopsview.py — write dag/viewer/loops.html: the determinant, its loops, and the walk, drawn.

One shape is in the Lean three times: the logarithmic derivative of a determinant is a sum over loops. Per prime of a
Hecke tower (the 2 × 2 Frobenius block, sealed: RH.Thesis.FrobeniusTrace, with the three-term recursion of the walk);
over the primes up to a level of the Weil form (the Grassmann determinant, intake: RH.Sections, GrassmannLoops.lean);
and for any matrix, and a graph with matrices on its links (intake: RH.IharaKM, RH.WalkCounts). The page draws each:
a prime as a point turning on its circle, the level's determinant as the product of the chords from 1, the loop kernel
as the sum over the turns; the walk on the tree and the Frobenius pair on its circle; the fifteen walk counts of level
167 turned into the determinant. Every picture is computed in the browser from the formula of a named Lean statement
(float64): a picture of the definition, not a receipt and not a status. Each statement's status and conclusion are read
from Lean's output (dag/routes.jsonl, dag/intake_graph.jsonl); the list of level 167 is read from the conclusion of
RH.WalkCounts.elem167; the notes shown are intake/raw/plans_2026-11-15/wilson_cycles/NOTES.md, as written.
No library: HTML, CSS and JS inline (scripts/receiptlib.py). Run from the repo root with /usr/bin/python3."""
import html, os, re, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import receiptlib as L  # noqa: E402

NOTES = ('intake', 'raw', 'plans_2026-11-15', 'wilson_cycles', 'NOTES.md')
WHEEL = ['RH.Sections.eulerDet_eq_det', 'RH.Sections.hasMellin_grass_det', 'RH.Sections.trace_primeDiag_pow',
         'RH.Sections.hasSum_pow_mul_cos', 'RH.Sections.Ex_loops', 'RH.Sections.Ex_eq_archKernel_sub_loopKernel',
         'RH.Sections.riemannHypothesis_of_loop_completions']
NEWTON = ['RH.Sections.esym_primeDiag', 'RH.Sections.eulerDet_newton', 'RH.Sections.eulerDet_cycle_expansion',
          'RH.WalkCounts.newton_esym', 'RH.WalkCounts.elemList_getLast', 'RH.WalkCounts.det_eq_of_traces_eq',
          'RH.WalkCounts.elem167', 'RH.WalkCounts.det_of_walkCounts167']
WALK = ['RH.LocalWeil.T_rec_nat', 'RH.Thesis.FrobeniusTrace.T_prime_pow_eq_dickson', 'RH.Thesis.FrobeniusTrace.trace_frobenius_pow',
        'RH.Thesis.FrobeniusTrace.frobTrace_add_two', 'RH.Thesis.FrobeniusTrace.frobSeries_mul_pencil',
        'RH.Thesis.FrobeniusTrace.frobTrace_photon', 'RH.HornWick.Ladder.chebA_closed', 'RH.WalkAngle.tree_on_line']
GRAPH = ['RH.IharaKM.trace_W_pow', 'RH.IharaKM.cycle_expansion', 'RH.IharaKM.extended_ihara']


def main():
    Ld = L.lean()
    get = lambda n: Ld['R'].get(n) or Ld['I'].get(n)
    e167 = get('RH.WalkCounts.elem167')
    elem = [int(x) for x in re.search(r'\[([-\d,\s]+)\]', e167['concl']).group(1).split(',')] if e167 else []
    notes = L.sections(*NOTES)
    keep = ('The join at every level', 'What the thesis and the DAG already had')
    notes_html = ''.join(f'<details class="wr"{" open" if re.sub("<[^>]+>", "", s["h"]).startswith(keep[0]) else ""}><summary>{s["h"]}</summary>{s["html"]}</details>'
                         for s in notes if re.sub('<[^>]+>', '', s['h']).startswith(keep))
    names = WHEEL + NEWTON + WALK + GRAPH
    missing = [n for n in names if get(n) is None]
    body = f'''
<section id="wheel-s">
  <h2>A prime is a loop</h2>
  <p class="lede">The Grassmann determinant over the primes up to a level is det(1 − W) for the diagonal matrix W with one
  entry p<sup>−s</sup> per prime. On the critical line s = ½ + iτ that entry is a point on the circle of radius 1/√p,
  turning at the rate log p as τ grows. The determinant is the product of the chords from 1 to those points. The k-th
  power of the entry is the loop that goes k times round p: length k log p, size p<sup>−k/2</sup>. The trace of W<sup>k</sup>
  adds those loops over the primes, and the level's kernel is the archimedean kernel minus twice their sum.</p>
  {L.lean_card(WHEEL)}
  <div class="controls">
    <div class="ctl"><label for="wx">level x = <b id="wxv"></b> (primes p ≤ x)</label><input id="wx" type="range" min="2" max="60" step="1" value="13"></div>
    <div class="ctl"><label for="wt">height τ = <b id="wtv"></b></label><input id="wt" type="range" min="0" max="40" step="0.01" value="14.13"></div>
    <button class="btn" id="wplay">Turn</button>
  </div>
  <div class="stats" id="wstats"></div>
  <div class="grid2">
    <div class="chart"><h4>The primes on their circles</h4><div class="cap">each prime at p<sup>−½−iτ</sup>; the chord from 1 is its factor 1 − p<sup>−s</sup> of the determinant; the smaller dots are its second, third, … turns (2, 3 and 5 shown)</div><div id="wheel" class="pic"></div></div>
    <div class="chart"><h4>The loop kernel of the level</h4><div class="cap">Σ over primes p ≤ x and turns k of log p · p<sup>−k/2</sup> cos(kτ log p), against τ, with the share of 2, 3 and 5; the line marks the τ of the wheel</div><div id="wkern"></div>
      <div class="legend"><span><i style="background:var(--accent)"></i>all primes ≤ x</span><span><i style="background:var(--open)"></i>p = 2</span><span><i style="background:var(--sealed)"></i>p = 3</span><span><i style="background:var(--equiv)"></i>p = 5</span></div></div>
  </div>
</section>

<section id="newton-s">
  <h2>The loops determine the determinant</h2>
  <p class="lede">Expanded by degree, the determinant is a sum over sets of primes (the Grassmann terms e<sub>k</sub>); expanded
  by length, its logarithmic derivative is the sum of the loops Tr W<sup>k</sup>. Newton's identities turn one list into the
  other, so the traces of the first n powers fix the determinant of an n × n matrix. On the left, both lists for the
  level and height chosen above. On the right, the same recursion run on the fifteen walk counts of the Brandt matrix
  of level 167: it returns the coefficients of the characteristic polynomial, the last one the determinant.</p>
  {L.lean_card(NEWTON)}
  <div class="stats" id="nstats"></div>
  <div class="grid2">
    <div class="chart"><h4>By degree and by length</h4><div class="cap">|e<sub>k</sub>| (sets of k primes) and |Tr W<sup>k</sup>| (loops of k turns) at the level and height of the wheel (log scale)</div><div id="nchart"></div>
      <div class="legend"><span><i style="background:var(--accent)"></i>|Tr W<sup>k</sup>|, the loops</span><span><i style="background:var(--equiv)"></i>|e<sub>k</sub>|, the Grassmann terms</span></div></div>
    <div class="chart"><h4>Level 167: from fifteen walk counts to the determinant</h4><div class="cap">the list in the conclusion of <span class="mono">RH.WalkCounts.elem167</span>: e<sub>0</sub> … e<sub>15</sub>, signed, on a symmetric log scale; the last entry is the determinant</div><div id="n167"></div></div>
  </div>
</section>

<section id="walk-s">
  <h2>The walk and its three-term recursion</h2>
  <p class="lede">Per prime the same shape is sealed, for the 2 × 2 Frobenius block whose det(1 − XF) is the pencil
  1 − T<sub>p</sub>X + pX². Its two eigenvalues are a pair α, ᾱ with αᾱ = p; the trace of F<sup>k</sup> is α<sup>k</sup> + ᾱ<sup>k</sup>
  and obeys the three-term recursion, which is the recursion of a walk without backtracking on the (p + 1)-regular tree:
  from the sphere of radius k + 1 a step lands on the sphere of radius k + 2, or falls back on the sphere of radius k,
  each of whose points is reached p times. On the critical line the pair sits on the circle of radius √p at the angle
  τ log p, the angle of the wheel above. The photon has T<sub>p</sub> = p + 1: its pair is p and 1, off the circle.</p>
  {L.lean_card(WALK)}
  <div class="controls">
    <div class="ctl"><label for="fp">prime p = <b id="fpv"></b></label><input id="fp" type="range" min="0" max="3" step="1" value="0"></div>
    <div class="ctl"><label for="ft">height τ = <b id="ftv"></b> (walk angle θ = τ log p = <b id="fthv"></b>)</label><input id="ft" type="range" min="0" max="20" step="0.01" value="2.2"></div>
    <div class="ctl"><label for="fk">sphere of radius k = <b id="fkv"></b></label><input id="fk" type="range" min="0" max="5" step="1" value="2"></div>
    <button class="btn" id="fphoton">Photon</button>
  </div>
  <div class="stats" id="fstats"></div>
  <div class="grid2">
    <div class="chart"><h4>The (p + 1)-regular tree</h4><div class="cap">the classical picture of the recursion (not itself a Lean statement): the sphere of radius k round a point, and the p + 1 steps from one of its points: p outward, one back</div><div id="tree" class="pic"></div></div>
    <div class="chart"><h4>The Frobenius pair and the trace of its powers</h4><div class="cap">left: α<sup>k</sup>/p<sup>k/2</sup> for k = 0 … 12 on the unit circle; right: Tr F<sup>k</sup>/p<sup>k/2</sup> by the recursion (dots) and as 2 cos kθ (line)</div><div id="frob" class="pic"></div><div id="ftrace"></div></div>
  </div>
</section>

<section id="graph-s">
  <h2>One shape, three times</h2>
  <p class="lede">The third place is a graph with matrices on its links: the trace of a power of the edge matrix is the sum
  of the Wilson loops over the closed reduced paths of that length. Below, the notes of that folder, as written,
  including which of the three are derived from one another in Lean and which are not.</p>
  {L.lean_card(GRAPH)}
  <div class="written"><h4>intake/raw/plans_2026-11-15/wilson_cycles/NOTES.md, as written</h4>{notes_html}</div>
</section>
'''
    footer = ('Generated by <span class="mono">scripts/loopsview.py</span>. Statuses and conclusions: <span class="mono">dag/routes.jsonl</span> and '
              '<span class="mono">dag/intake_graph.jsonl</span>. The level-167 list: the conclusion of <span class="mono">RH.WalkCounts.elem167</span>. '
              'The wheel, the kernel, the two lists, the tree and the Frobenius pair are computed in this browser (float64) from the formulas of the '
              'statements named: pictures of the definitions, not receipts and not statuses. The tree is the classical picture of the recursion.')
    out = L.P('dag', 'viewer', 'loops.html')
    with open(out, 'w', encoding='utf-8') as f:
        f.write(L.page('loops.html', 'Loops: the determinant, its traces, the walk',
                       [('wheel-s', 'A prime is a loop'), ('newton-s', 'Loops and determinant'), ('walk-s', 'The walk'), ('graph-s', 'Three times')],
                       body, footer, {'elem167': elem}, SCRIPT))
    print(f'loopsview: {len(names) - len(missing)} named statements found, missing: {missing or "none"}; level-167 list of {len(elem)} entries, last {elem[-1] if elem else None}; '
          f'{len(notes)} sections in the notes; wrote dag/viewer/loops.html ({os.path.getsize(out) // 1024} KB)')


SCRIPT = r'''
const stat = (v, l) => `<div class="stat"><b>${v}</b><span>${l}</span></div>`;
const PR = (n => { const s = []; for (let i = 2; i <= n; i++) if (s.every(p => i % p)) s.push(i); return s; })(60);
const still = matchMedia('(prefers-reduced-motion: reduce)').matches;
const cmul = (a, b) => [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]], cabs = a => Math.hypot(a[0], a[1]);
const PC = ['var(--open)', 'var(--sealed)', 'var(--equiv)'];
const zp = (p, tau) => { const r = 1 / Math.sqrt(p), th = tau * Math.log(p); return [r * Math.cos(th), -r * Math.sin(th)]; };
// log p · Σ_{k ≥ 1} p^(−k/2) cos(kτ log p) = log p · (r cos θ − r²)/(1 − 2r cos θ + r²)   (hasSum_pow_mul_cos)
const loopOf = (p, tau) => { const r = 1 / Math.sqrt(p), c = Math.cos(tau * Math.log(p)); return Math.log(p) * (r * c - r * r) / (1 - 2 * r * c + r * r); };

// ---------- the wheel ----------
function wheel(){
  const x = +$('wx').value, tau = +$('wt').value, P = PR.filter(p => p <= x), S = 460, c = S / 2, R = 205;
  $('wxv').textContent = x; $('wtv').textContent = tau.toFixed(2);
  let s = `<circle cx="${c}" cy="${c}" r="${R}" fill="none" stroke="var(--line)"/><line x1="${c - R - 8}" y1="${c}" x2="${c + R + 8}" y2="${c}" stroke="var(--grid)"/><line x1="${c}" y1="${c - R - 8}" x2="${c}" y2="${c + R + 8}" stroke="var(--grid)"/>`;
  let det = [1, 0], kern = 0;
  P.forEach((p, i) => { const z = zp(p, tau), col = i < 3 ? PC[i] : 'var(--accent)', X = c + R * z[0], Y = c - R * z[1], f = [1 - z[0], -z[1]];
    det = cmul(det, f); kern += loopOf(p, tau);
    s += `<circle cx="${c}" cy="${c}" r="${(R / Math.sqrt(p)).toFixed(1)}" fill="none" stroke="var(--grid)" stroke-width="${i < 3 ? 1.2 : .7}"/>`;
    s += `<line x1="${c + R}" y1="${c}" x2="${X.toFixed(1)}" y2="${Y.toFixed(1)}" stroke="${col}" stroke-width="${i < 3 ? 1.4 : .6}" opacity="${i < 3 ? .8 : .35}"/>`;
    if (i < 3){ let w = z; for (let k = 2; k <= 6; k++){ w = cmul(w, z); s += `<circle cx="${(c + R * w[0]).toFixed(1)}" cy="${(c - R * w[1]).toFixed(1)}" r="${Math.max(1.4, 3.4 - .4 * k)}" fill="${col}" opacity=".55" data-tip="p = ${p}, ${k} turns<br>length ${k} log ${p} = ${(k * Math.log(p)).toFixed(3)}<br>size ${p}<sup>−${k}/2</sup> = ${cabs(w).toFixed(4)}"/>`; } }
    s += `<circle cx="${X.toFixed(1)}" cy="${Y.toFixed(1)}" r="${i < 3 ? 5 : 3.2}" fill="${col}" data-tip="p = ${p}<br>p<sup>−s</sup> at radius 1/√${p} = ${(1 / Math.sqrt(p)).toFixed(4)}, angle −τ log ${p}<br>chord |1 − p<sup>−s</sup>| = ${cabs(f).toFixed(4)}<br>its loops add ${loopOf(p, tau).toFixed(4)} to the kernel"/>`;
    if (i < 3) s += `<text class="ink" x="${(X + 8).toFixed(1)}" y="${(Y - 7).toFixed(1)}">${p}</text>`; });
  s += `<circle cx="${c + R}" cy="${c}" r="4" fill="var(--ink)"/><text class="ink" x="${c + R + 7}" y="${c + 16}">1</text><text x="${c + 6}" y="${c - R - 10}">unit circle</text>`;
  $('wheel').innerHTML = `<svg viewBox="0 0 ${S} ${S}" role="img" aria-label="the primes on their circles">${s}</svg>`;
  $('wstats').innerHTML = stat(P.length, 'primes up to the level') + stat(cabs(det).toFixed(4), '|det(1 − W)|, the product of the chords')
    + stat((Math.atan2(det[1], det[0]) / Math.PI).toFixed(4) + ' π', 'its argument') + stat(kern.toFixed(4), 'loop kernel at this τ') + stat((-2 * kern).toFixed(4), 'what the loops take from the archimedean kernel');
  const N = 500, T = 40, tot = [], per = [[], [], []]; let lo = 0, hi = 0;
  for (let j = 0; j <= N; j++){ const t = T * j / N; let v = 0; P.forEach((p, i) => { const l = loopOf(p, t); v += l; if (i < 3) per[i].push([t, l]); }); tot.push([t, v]); lo = Math.min(lo, v); hi = Math.max(hi, v); }
  plot($('wkern'), {h: 340, x: {min: 0, max: T, label: 'τ'}, y: {min: Math.floor(lo), max: Math.ceil(hi), label: 'loop kernel'}, aria: 'the loop kernel against tau', hlines: [{y: 0, label: '', color: 'var(--muted)'}],
    series: per.map((q, i) => ({color: PC[i], line: true, r: 0, pts: q})).concat([{color: 'var(--accent)', line: true, r: 0, pts: tot}, {color: 'var(--ink)', line: true, r: 0, dash: true, pts: [[tau, Math.floor(lo)], [tau, Math.ceil(hi)]]}])});
  newton(P, tau);
}
// ---------- Newton: the Grassmann terms and the loops ----------
function newton(P, tau){
  const Z = P.map(p => zp(p, tau)), n = Z.length, K = Math.min(n, 12);
  let c = [[1, 0]];                                     // coefficients of ∏ (1 − z X)
  Z.forEach(z => { const d = c.map(v => v.slice()); d.push([0, 0]); c.forEach((v, i) => { const m = cmul(v, z); d[i + 1][0] -= m[0]; d[i + 1][1] -= m[1]; }); c = d; });
  const e = c.map((v, k) => (k % 2 ? [-v[0], -v[1]] : v)), tr = [];
  for (let k = 1; k <= K; k++){ let s = [0, 0]; Z.forEach(z => { let w = [1, 0]; for (let i = 0; i < k; i++) w = cmul(w, z); s[0] += w[0]; s[1] += w[1]; }); tr.push(s); }
  let res = 0;                                          // (k + 1) e_{k+1} = Σ_{i ≤ k} (−1)^i e_{k−i} Tr W^{i+1}
  for (let k = 0; k < K; k++){ let s = [0, 0]; for (let i = 0; i <= k; i++){ const m = cmul(e[k - i], tr[i]); s[0] += (i % 2 ? -1 : 1) * m[0]; s[1] += (i % 2 ? -1 : 1) * m[1]; } res = Math.max(res, Math.hypot((k + 1) * e[k + 1][0] - s[0], (k + 1) * e[k + 1][1] - s[1])); }
  const E = D.elem167;
  $('nstats').innerHTML = stat(n, 'size of W (one entry per prime)') + stat(res.toExponential(1), `largest residual of Newton's identities, k ≤ ${K} (float64)`) + stat(E.length - 1, 'walk counts of level 167 used') + stat(E[E.length - 1], 'the determinant they give');
  const a = tr.map((v, i) => [i + 1, cabs(v)]).filter(p => p[1] > 0), b = e.slice(1, K + 1).map((v, i) => [i + 1, cabs(v)]).filter(p => p[1] > 0), all = a.concat(b).map(p => p[1]);
  const lo = Math.floor(Math.log10(Math.min(...all))), hi = Math.ceil(Math.log10(Math.max(...all)) + 1e-9);
  plot($('nchart'), {x: {min: 0.5, max: K + 0.5, label: 'k', ticks: a.map(p => p[0])}, y: {min: Math.pow(10, lo), max: Math.pow(10, Math.max(hi, lo + 1)), log: true, label: 'modulus (log scale)', fmt: v => '1e' + Math.round(Math.log10(v))}, aria: 'loops and Grassmann terms',
    series: [{color: 'var(--equiv)', line: true, r: 3, pts: b.map(p => [p[0], p[1], `e<sub>${p[0]}</sub>: sets of ${p[0]} primes<br>|e| = ${p[1].toExponential(3)}`])}, {color: 'var(--accent)', line: true, r: 3, pts: a.map(p => [p[0], p[1], `Tr W<sup>${p[0]}</sup>: loops of ${p[0]} turns<br>|Tr| = ${p[1].toExponential(3)}`])}]});
}
(function(){ const E = D.elem167; if (!E.length) return; const sl = v => Math.sign(v) * Math.log10(1 + Math.abs(v)), m = Math.ceil(Math.max(...E.map(v => Math.abs(sl(v)))));
  plot($('n167'), {x: {min: -0.7, max: E.length - 0.3, label: 'k', ticks: E.map((_, i) => i).filter(i => i % 3 === 0)}, y: {min: -m, max: m, label: 'e_k (symmetric log scale)', ticks: [-3, -2, -1, 0, 1, 2, 3].filter(t => Math.abs(t) <= m), fmt: v => v === 0 ? '0' : (v < 0 ? '−' : '') + '1e' + Math.abs(v)}, aria: 'the level-167 list',
    hlines: [{y: 0, label: '', color: 'var(--muted)'}], ranges: [{w: 9, pts: E.map((v, i) => [i, 0, sl(v), `e<sub>${i}</sub> = ${v}`])}],
    series: [{color: 'var(--open)', r: 5, pts: [[E.length - 1, sl(E[E.length - 1]), `e<sub>${E.length - 1}</sub> = ${E[E.length - 1]}: the determinant`]]}]}); })();

// ---------- the walk ----------
let PHOTON = false;
function walk(){
  const p = [2, 3, 5, 7][+$('fp').value], tau = +$('ft').value, th = tau * Math.log(p), k = +$('fk').value, sq = Math.sqrt(p);
  $('fpv').textContent = p; $('ftv').textContent = tau.toFixed(2); $('fthv').textContent = (th / Math.PI).toFixed(3) + ' π'; $('fkv').textContent = k;
  const Tp = PHOTON ? p + 1 : 2 * sq * Math.cos(th);
  // the tree, to the depth that stays legible
  const depth = p === 2 ? 5 : p === 3 ? 4 : 3, S = 460, c = S / 2, dr = (S / 2 - 18) / depth, pts = [[{a: 0, w: 2 * Math.PI, par: -1}]];
  for (let d = 1; d <= depth; d++){ const row = []; pts[d - 1].forEach((v, i) => { const kids = d === 1 ? p + 1 : p; for (let j = 0; j < kids; j++){ const w = v.w / kids; row.push({a: v.a - v.w / 2 + w * (j + .5), w, par: i}); } }); pts.push(row); }
  const xy = (d, v) => [c + d * dr * Math.cos(v.a), c + d * dr * Math.sin(v.a)];
  let s = ''; for (let d = 1; d <= depth; d++) s += `<circle cx="${c}" cy="${c}" r="${d * dr}" fill="none" stroke="${d === k ? 'var(--accent)' : 'var(--grid)'}" stroke-width="${d === k ? 1.6 : .8}"/>`;
  for (let d = 1; d <= depth; d++) pts[d].forEach(v => { const a = xy(d, v), b = xy(d - 1, pts[d - 1][v.par]); s += `<line x1="${a[0].toFixed(1)}" y1="${a[1].toFixed(1)}" x2="${b[0].toFixed(1)}" y2="${b[1].toFixed(1)}" stroke="var(--line)" stroke-width=".8"/>`; });
  const kk = Math.min(k, depth - 1);                     // the steps from one point of the sphere of radius kk
  if (kk >= 1){ const v = pts[kk][0], a = xy(kk, v), b = xy(kk - 1, pts[kk - 1][v.par]);
    s += `<line x1="${a[0]}" y1="${a[1]}" x2="${b[0]}" y2="${b[1]}" stroke="var(--open)" stroke-width="2.4"/>`;
    pts[kk + 1].forEach((u, i) => { if (u.par === 0){ const q = xy(kk + 1, u); s += `<line x1="${a[0]}" y1="${a[1]}" x2="${q[0]}" y2="${q[1]}" stroke="var(--sealed)" stroke-width="2.4"/>`; } }); }
  for (let d = 0; d <= depth; d++) pts[d].forEach(v => { const a = xy(d, v); s += `<circle cx="${a[0].toFixed(1)}" cy="${a[1].toFixed(1)}" r="${d === k ? 3.4 : d === 0 ? 4 : 1.9}" fill="${d === k ? 'var(--accent)' : d === 0 ? 'var(--ink)' : 'var(--muted)'}"/>`; });
  $('tree').innerHTML = `<svg viewBox="0 0 ${S} ${S}" role="img" aria-label="the regular tree">${s}</svg>`;
  // the pair on its circle, and the trace by the recursion
  const K = 12, t = [2, Tp]; for (let i = 2; i <= K; i++) t.push(Tp * t[i - 1] - p * t[i - 2]);
  const F = 220, fc = F / 2, FR = 86; let f = `<circle cx="${fc}" cy="${fc}" r="${FR}" fill="none" stroke="var(--line)"/><line x1="${fc - FR - 8}" y1="${fc}" x2="${fc + FR + 8}" y2="${fc}" stroke="var(--grid)"/>`;
  if (!PHOTON) for (let i = K; i >= 0; i--){ const X = fc + FR * Math.cos(i * th), Y = fc - FR * Math.sin(i * th);
    f += `<line x1="${fc}" y1="${fc}" x2="${X.toFixed(1)}" y2="${Y.toFixed(1)}" stroke="var(--accent)" stroke-width="${i === 1 ? 1.6 : .5}" opacity="${i === 1 ? 1 : .4}"/><circle cx="${X.toFixed(1)}" cy="${Y.toFixed(1)}" r="${i <= 1 ? 4.5 : 2.6}" fill="${i === 1 ? 'var(--accent)' : 'var(--muted)'}" data-tip="α<sup>${i}</sup>/p<sup>${i}/2</sup> at angle ${i}θ"/>${i === 1 ? `<circle cx="${X.toFixed(1)}" cy="${(2 * fc - Y).toFixed(1)}" r="4.5" fill="none" stroke="var(--accent)" stroke-width="1.5"/>` : ''}`; }
  else { const U = FR / sq;                                // the photon's pair p and 1: at √p and 1/√p in these units, off the circle
    f = `<circle cx="${fc}" cy="${fc}" r="${U}" fill="none" stroke="var(--line)"/><line x1="${fc - FR - 8}" y1="${fc}" x2="${fc + FR + 8}" y2="${fc}" stroke="var(--grid)"/>`
      + `<circle cx="${fc + FR}" cy="${fc}" r="5" fill="var(--live)"/><circle cx="${fc + U / sq}" cy="${fc}" r="5" fill="var(--live)"/><text x="${fc + U / sq - 6}" y="${fc - 10}" class="ink">1</text><text x="${fc + FR - 4}" y="${fc - 10}" class="ink">p</text>`; }
  f += `<text x="${fc - FR}" y="${F - 4}">radius √p, shown as 1</text>`;
  $('frob').innerHTML = `<svg viewBox="-10 0 ${F + 80} ${F}" style="max-width:320px;margin:0 auto" role="img" aria-label="the Frobenius pair">${f}</svg>`;
  const rec = t.map((v, i) => [i, v / Math.pow(sq, i)]), ym = PHOTON ? Math.ceil(Math.max(...rec.map(r => r[1]))) : 2.2, line = [];
  for (let j = 0; j <= 240; j++){ const u = K * j / 240; line.push([u, PHOTON ? Math.pow(sq, u) + Math.pow(sq, -u) : 2 * Math.cos(u * th)]); }
  plot($('ftrace'), {h: 230, x: {min: -0.4, max: K + 0.4, label: 'k', ticks: rec.map(r => r[0])}, y: {min: PHOTON ? 0 : -2.2, max: ym, label: 'Tr Fᵏ / p^(k/2)'}, aria: 'the trace of the powers',
    series: [{color: 'var(--muted)', line: true, r: 0, pts: line}, {color: PHOTON ? 'var(--live)' : 'var(--accent)', r: 3.6, pts: rec.map(r => [r[0], r[1], `k = ${r[0]}<br>Tr F<sup>k</sup> = ${t[r[0]].toPrecision(8)} by the recursion<br>${PHOTON ? '1 + p<sup>k</sup> = ' + (1 + Math.pow(p, r[0])) : '2 p<sup>k/2</sup> cos kθ = ' + (2 * Math.pow(sq, r[0]) * Math.cos(r[0] * th)).toPrecision(8)}`])}]});
  const sph = k === 0 ? 1 : (p + 1) * Math.pow(p, k - 1); let sig = 0; for (let i = 0; i <= k; i++) sig += Math.pow(p, i);
  $('fstats').innerHTML = stat(PHOTON ? p + 1 : Tp.toFixed(4), PHOTON ? 'T_p on the photon: p + 1' : 'T_p = 2√p cos θ on the line') + stat(sph, `points on the sphere of radius ${k}`)
    + stat(sig, `1 + p + … + p<sup>${k}</sup>: T(p<sup>${k}</sup>) on the photon`) + stat(Math.max(...t.map((v, i) => Math.abs(v - (PHOTON ? 1 + Math.pow(p, i) : 2 * Math.pow(sq, i) * Math.cos(i * th))) / Math.pow(sq, i))).toExponential(1), 'recursion against the closed form, largest difference (float64)');
}
['wx', 'wt'].forEach(id => $(id).addEventListener('input', wheel)); ['fp', 'ft', 'fk'].forEach(id => $(id).addEventListener('input', walk));
$('fphoton').addEventListener('click', () => { PHOTON = !PHOTON; $('fphoton').classList.toggle('on', PHOTON); walk(); });
let RUN = false, last = 0;
function tick(ts){ if (!RUN) return; if (ts - last > 40){ last = ts; let v = +$('wt').value + 0.02; if (v > 40) v = 0; $('wt').value = v; wheel(); } requestAnimationFrame(tick); }
$('wplay').addEventListener('click', () => { RUN = !RUN; $('wplay').classList.toggle('on', RUN); $('wplay').textContent = RUN ? 'Stop' : 'Turn'; if (RUN) requestAnimationFrame(tick); });
wheel(); walk();
'''

if __name__ == '__main__':
    main()
