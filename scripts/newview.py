#!/usr/bin/env python3
"""scripts/newview.py — write dag/viewer/new.html: the Lean of 2026-11-20 and 11-21, read off Lean's own output.

Tom 2026-11-21: "all the new work can we go throught the viewer and upadet the notebook and vissulizations please", "I want
to make sure that its aligned with the lean every graph which we know to be true".

Every row, count, edge and badge on the page is read from dag/intake_graph.jsonl (written by scripts/intake_graph.py from the
compiled intake modules: each theorem's hypotheses, conclusion, dependencies and axiom line as Lean prints them) and
dag/routes.jsonl (the sealed statements). The modules are those whose source lies in intake/raw/plans_2026-11-20/ or
plans_2026-11-21/. A theorem is counted as proved when its axiom line has no sorryAx. The scope badge (every level / finite)
is scripts/viewer.py's scope_of, a reading of the statement's text. Nothing on the page is a number from a computation;
files that are not on the intake map (they need build paths scripts/intake_graph.py does not supply) are listed by name
with their own recorded axiom lines. The first section draws the cusp forms of the 58 certified levels and the zeros of zeta
on the torus of Satake angles at 2 and 3 and in the cube of the angles at 2, 3, 5, from
intake/raw/plans_2026-11-21/exponent_torus/scratch/torus_data.json (Sage's Brandt matrices, checked at 2 against the Lean
certificates; PARI's zeros), computed in the browser: pictures of the definitions. No library: HTML, CSS and JS inline (scripts/receiptlib.py). Run from the repo root
with /usr/bin/python3."""
import html, json, os, re, sys
from collections import Counter, defaultdict

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import receiptlib as L  # noqa: E402
from viewer import scope_of  # noqa: E402

DATES = ('plans_2026-11-20', 'plans_2026-11-21')
TORUS = ('intake', 'raw', 'plans_2026-11-21', 'exponent_torus', 'scratch', 'torus_data.json')
LADDER_NAMES = ['RH.ChessboardRungs.pairLadder_of_onRung', 'RH.ChessboardRungs.onRung_zero_iff', 'RH.ChessboardRungs.onRung_double',
                'RH.ChessboardRungs.rungs', 'RH.ChessboardRungs.pairLadder_eq_two_iff']
IWASAWA = ('intake', 'raw', 'plans_2026-11-21', 'iwasawa_node')
TOWER_NAMES = ['RH.TowerDoors.familyPencil_nonneg', 'RH.TowerDoors.riemannHypothesis_of_tower',
               'RH.TowerDoors.tower_input_iff_rh', 'RH.TowerDoors.IcosianIwasawa.totalMass_eq',
               'RH.TowerDoors.riemannHypothesis_of_icosian_tower']
GEO_NAMES = ['RH.PrimeDimensions.log_primes_independent', 'RH.PrimeDimensions.line_never_closes', 'RH.KerrModeMap.hecke_eq_cos', 'RH.ExponentLadder.pw_double_norm', 'RH.ExponentDeficit.deficit_eq',
             'RH.HconvCore.hconv_iff_coin_pays']

# the statements shown in full, by what they are about; each is looked up in Lean's output (a missing one is said so)
GROUPS = [
    ('exp', 'The exponent form', 'An eigenvalue of T_p is a + b with ab = p; the rung x carries aˣ + bˣ, and the ladder doubles by t ↦ t² − 2.',
     ['RH.ExponentLadder.pw_double_norm', 'RH.ExponentLadder.hk_sub_pw_three', 'RH.ExponentLadder.point_counts_167',
      'RH.ExponentDeficit.deficit_eq', 'RH.ExponentDeficit.sum_deficit_eq_points', 'RH.ExponentDeficit.deficitTrace_eq_points',
      'RH.ExponentDeficit.deficit_167', 'RH.ExponentLevels.pointsF2_eq', 'RH.ExponentLevels.pointsF4_eq']),
    ('closed', 'The closed polynomial', 'The diagonal of the modular polynomial at each rung, and its supersingular roots as the coins of the level.',
     ['RH.ClosedPolynomial.phi2_diag', 'RH.ClosedPolynomial.phi4_diag', 'RH.ClosedPolynomial.phi4_of_phi2',
      'RH.ClosedPolynomial.hasse_1728', 'RH.ClosedPolynomial.hasse_8000', 'RH.ClosedPolynomial.ssRootsTwo_eq_coins',
      'RH.ClosedPolynomial.traceSqZ_ssCount', 'RH.ClosedPolynomial.trace_eq_ssRoots_167', 'RH.ClosedPolynomial.traceEight_167']),
    ('pencil', 'The levels\' pencils', 'The cusp trace of the pencil 8 − T₂² at each prime level as a count of coins, and its sum over the levels.',
     ['RH.LevelJoin.HeckeTwo.pencilTrace_167', 'RH.LevelPencil.pencilRHSZ_nonneg', 'RH.LevelPencil.levelSum_pencil_gz',
      'RH.LevelPencil.gz_le_of_pencils', 'RH.LevelJoin.HeckeTwo.Gz_eq_levels', 'RH.LevelJoin.HeckeTwo.riemannHypothesis_of_levelRiesz']),
    ('hconv', 'The convergence the deficit doors ask for', 'What hconv is, where it holds, and which maps cannot supply it.',
     ['RH.HconvCore.hconv_iff_ramanujanAt', 'RH.HconvCore.hconv_iff_rh', 'RH.HconvCore.hconv_iff_coin_pays',
      'RH.HconvCore.hconv_two_of_lt_five', 'RH.HconvCore.pointValue_not_hconv', 'RH.HconvCore.intertwining_hconv_rh',
      'RH.LatchClose.FirstRung.zetaDeficit_two_ge', 'RH.LatchClose.FirstRung.ramanujanAt_two_of_lt_five']),
    ('hodge', 'The kernel of ξ removed', 'The Weil form as the pole-free form with the kernel of ξ taken out, and its two open inputs.',
     ['RH.HodgeKernel.H0_kernel_self', 'RH.HodgeKernel.weilForm_eq_H0', 'RH.HodgeKernel.hodgeIndex_iff_stability',
      'RH.HodgeKernel.riemannHypothesis_of_hodgeIndex', 'RH.HodgeKernel.riemannHypothesis_of_relPositive',
      'RH.HodgeKernel.gram_mulVec_eq_poleVec_iff']),
    ('rungs', 'Rungs, chessboard, heat', 'The chessboard estimate and the rung doubling on our objects, and what thermal positivity does not give.',
     ['RH.ChessboardRungs.chessboard', 'RH.ChessboardRungs.onRung_iterate', 'RH.ThermalChessboard.thermal_not_reflectionPositive',
      'RH.ThermalChessboard.riemannHypothesis_of_rungs', 'RH.ThermalChessboard.weilForm_double']),
]

# files of these dates that are not on the intake map, with the output file that records their axiom lines
OFF_MAP = [('intake/raw/plans_2026-11-21/closed_polynomial/ExponentEveryLevel.lean', 'intake/raw/plans_2026-11-21/closed_polynomial/ExponentEveryLevel.out'),
           ('intake/raw/plans_2026-11-20/level_join/FamilyJoin.lean', 'intake/raw/plans_2026-11-20/level_join/FamilyJoin.out'),
           ('intake/raw/plans_2026-11-20/alpo_skeleton/Skeleton.lean', None), ('intake/raw/plans_2026-11-20/alpo_skeleton/Core.lean', None),
           ('intake/raw/plans_2026-11-20/alpo_formalism/ChebyshevAverage.lean', None), ('intake/raw/plans_2026-11-20/alpo_formalism/FamilyW3.lean', None)]


GEO_SCRIPT = r'''
const T = D.T, PI = Math.PI;
let SEL = [0, 1, 2], LG = SEL.map(i => Math.log(T.primes[i]));
const PN = k => T.primes[SEL[k]];
const fold = a => Math.acos(Math.max(-1, Math.min(1, Math.cos(a))));
const QS = T.levels.map(l => l.q), QMIN = Math.min(...QS), QMAX = Math.max(...QS);
const hue = q => 215 - 190 * (Math.log(q) - Math.log(QMIN)) / (Math.log(QMAX) - Math.log(QMIN));
const ST = {x: 1, lev: 'all', zeros: true, H: 60, rot: {tor: [0.7, 0.55], cell: [0.75, 0.45]}};
const ZS = () => T.zeros.filter(z => z <= ST.H), ZC = () => cssv('--equiv');
const cssv = n => getComputedStyle(document.documentElement).getPropertyValue(n).trim();
function forms(){ const out = []; for (const l of T.levels) if (ST.lev === 'all' || +ST.lev === l.q) for (const f of l.forms){ const th = SEL.map(i => f[i]); if (th.some(v => v === null)) continue; out.push({q: l.q, th}); } return out; }
function canvas(id, ratio){ const cv = $(id), W = Math.max(260, cv.parentElement.clientWidth - 28), H = Math.round(W * ratio), dpr = devicePixelRatio || 1;
  cv.width = W * dpr; cv.height = H * dpr; cv.style.width = W + 'px'; cv.style.height = H + 'px'; const g = cv.getContext('2d'); g.setTransform(dpr, 0, 0, dpr, 0, 0); return [g, W, H]; }
function dot(g, x, y, r, col){ g.fillStyle = col; g.beginPath(); g.arc(x, y, r, 0, 2 * PI); g.fill(); }
// the flat cell [0, pi]^2 of the angles at 2 and 3
function drawSquare(){ const [g, W, H] = canvas('sq', 1), m = 46, S = Math.min(W, H) - 2 * m, X = a => m + S * a / PI, Y = b => m + S - S * b / PI;
  g.clearRect(0, 0, W, H); g.strokeStyle = cssv('--line'); g.lineWidth = 1; g.strokeRect(m, m, S, S);
  g.fillStyle = cssv('--muted'); g.font = '12px system-ui'; g.textAlign = 'center';
  [[0, '0'], [PI / 2, 'π/2'], [PI, 'π']].forEach(([v, t]) => { g.fillText(t, X(v), m + S + 16); g.textAlign = 'right'; g.fillText(t, m - 6, Y(v) + 4); g.textAlign = 'center';
    g.strokeStyle = cssv('--grid'); g.beginPath(); g.moveTo(X(v), m); g.lineTo(X(v), m + S); g.moveTo(m, Y(v)); g.lineTo(m + S, Y(v)); g.stroke(); });
  g.fillText(`θ at ${PN(0)}`, m + S / 2, m + S + 30); g.save(); g.translate(10, m + S / 2); g.rotate(-PI / 2); g.fillText(`θ at ${PN(1)}`, 0, 0); g.restore();
  const F = forms();
  for (const f of F) dot(g, X(fold(ST.x * f.th[0])), Y(fold(ST.x * f.th[1])), 2.4, `hsla(${hue(f.q)},70%,48%,0.75)`);
  if (ST.zeros){ const Tm = ST.H * ST.x, zc = ZC(); g.strokeStyle = zc; g.globalAlpha = 0.45; g.lineWidth = 1; g.beginPath();
    for (let t = 0, k = 0; t <= Tm; t += 0.005, k++){ const px = X(fold(t * LG[0])), py = Y(fold(t * LG[1])); k ? g.lineTo(px, py) : g.moveTo(px, py); } g.stroke(); g.globalAlpha = 1;
    for (const z of ZS()){ dot(g, X(fold(ST.x * z * LG[0])), Y(fold(ST.x * z * LG[1])), 4, cssv('--panel')); dot(g, X(fold(ST.x * z * LG[0])), Y(fold(ST.x * z * LG[1])), 3, zc); } }
  $('sq-stats').textContent = `primes ${PN(0)}, ${PN(1)} (cell: ${PN(0)}, ${PN(1)}, ${PN(2)}); ${F.length} cusp forms${ST.lev === 'all' ? ' of the 58 certified levels' : ' of level ' + ST.lev}` + (ST.zeros ? `; ${ZS().length} zeros of ζ with 0 < γ ≤ ${ST.H}, on the line drawn up to height ${ST.H * ST.x}` : '') + `; rung x = ${ST.x}`; }
// 3D: orthographic view, rotation by dragging
function proj(p, rot){ const [a, b] = rot, ca = Math.cos(a), sa = Math.sin(a), cb = Math.cos(b), sb = Math.sin(b);
  const x1 = ca * p[0] - sa * p[1], y1 = sa * p[0] + ca * p[1]; return [x1, cb * p[2] - sb * y1, sb * p[2] + cb * y1]; }
function drag(id, key, redraw){ const cv = $(id); let last = null;
  cv.addEventListener('pointerdown', e => { last = [e.clientX, e.clientY]; cv.setPointerCapture(e.pointerId); });
  cv.addEventListener('pointermove', e => { if (!last) return; ST.rot[key][0] += (e.clientX - last[0]) * 0.01; ST.rot[key][1] += (e.clientY - last[1]) * 0.01; last = [e.clientX, e.clientY]; redraw(); });
  cv.addEventListener('pointerup', () => { last = null; }); }
// the torus: the full angle at 2 around, the full angle at 3 through; a form is the four points (±θ2, ±θ3)
function drawTorus(){ const [g, W, H] = canvas('tor', 0.78), R = 1, r = 0.45, sc = Math.min(W, H) * 0.32, cx = W / 2, cy = H / 2, rot = ST.rot.tor;
  const P = (u, v) => proj([(R + r * Math.cos(v)) * Math.cos(u), (R + r * Math.cos(v)) * Math.sin(u), r * Math.sin(v)], rot);
  g.clearRect(0, 0, W, H); g.strokeStyle = cssv('--grid'); g.lineWidth = 1;
  for (let i = 0; i < 24; i++){ g.beginPath(); for (let j = 0; j <= 48; j++){ const q = P(2 * PI * i / 24, 2 * PI * j / 48); j ? g.lineTo(cx + sc * q[0], cy - sc * q[1]) : g.moveTo(cx + sc * q[0], cy - sc * q[1]); } g.stroke(); }
  for (let j = 0; j < 12; j++){ g.beginPath(); for (let i = 0; i <= 96; i++){ const q = P(2 * PI * i / 96, 2 * PI * j / 12); i ? g.lineTo(cx + sc * q[0], cy - sc * q[1]) : g.moveTo(cx + sc * q[0], cy - sc * q[1]); } g.stroke(); }
  const pts = [];
  for (const f of forms()) for (const s2 of [1, -1]) for (const s3 of [1, -1]) pts.push([P(s2 * ST.x * f.th[0], s3 * ST.x * f.th[1]), `hsla(${hue(f.q)},70%,48%,`, 2.2]);
  if (ST.zeros){ const Tm = ST.H * ST.x, zc = ZC(); g.strokeStyle = zc; g.globalAlpha = 0.4; g.beginPath();
    for (let t = -Tm, k = 0; t <= Tm; t += 0.01, k++){ const q = P(t * LG[0], t * LG[1]); k ? g.lineTo(cx + sc * q[0], cy - sc * q[1]) : g.moveTo(cx + sc * q[0], cy - sc * q[1]); } g.stroke(); g.globalAlpha = 1;
    for (const z of ZS()) for (const s of [1, -1]) pts.push([P(s * ST.x * z * LG[0], s * ST.x * z * LG[1]), zc, 3.4]); }
  pts.sort((a, b) => a[0][2] - b[0][2]);
  for (const [q, c, rr] of pts){ const al = 0.35 + 0.6 * (q[2] + 1.5) / 3; dot(g, cx + sc * q[0], cy - sc * q[1], rr, c.endsWith(',') ? c + al.toFixed(2) + ')' : c); } }
// the cell [0, pi]^3 of the angles at 2, 3, 5
function drawCell(){ const [g, W, H] = canvas('cell', 0.78), sc = Math.min(W, H) * 0.52, cx = W / 2, cy = H / 2, rot = ST.rot.cell;
  const P = c => proj([c[0] / PI - 0.5, c[1] / PI - 0.5, c[2] / PI - 0.5], rot), sx = q => cx + sc * q[0], sy = q => cy - sc * q[1];
  g.clearRect(0, 0, W, H); g.strokeStyle = cssv('--muted'); g.lineWidth = 1;
  const V = [0, 1].flatMap(a => [0, 1].flatMap(b => [0, 1].map(c => [a * PI, b * PI, c * PI])));
  for (let i = 0; i < 8; i++) for (let j = i + 1; j < 8; j++){ const d = V[i].filter((v, k) => v !== V[j][k]).length; if (d !== 1) continue;
    const a = P(V[i]), b = P(V[j]); g.beginPath(); g.moveTo(sx(a), sy(a)); g.lineTo(sx(b), sy(b)); g.stroke(); }
  g.fillStyle = cssv('--ink'); g.font = '12px system-ui';
  [[[PI * 1.08, 0, 0], `θ at ${PN(0)}`], [[0, PI * 1.08, 0], `θ at ${PN(1)}`], [[0, 0, PI * 1.08], `θ at ${PN(2)}`]].forEach(([c, t]) => { const q = P(c); g.fillText(t, sx(q) - 14, sy(q)); });
  const pts = [];
  for (const f of forms()) pts.push([P([fold(ST.x * f.th[0]), fold(ST.x * f.th[1]), fold(ST.x * f.th[2])]), `hsla(${hue(f.q)},70%,48%,`, 2.3]);
  if (ST.zeros){ const Tm = ST.H * ST.x, zc = ZC(); g.strokeStyle = zc; g.globalAlpha = 0.4; g.beginPath();
    for (let t = 0, k = 0; t <= Tm; t += 0.005, k++){ const q = P([fold(t * LG[0]), fold(t * LG[1]), fold(t * LG[2])]); k ? g.lineTo(sx(q), sy(q)) : g.moveTo(sx(q), sy(q)); } g.stroke(); g.globalAlpha = 1;
    for (const z of ZS()) pts.push([P([fold(ST.x * z * LG[0]), fold(ST.x * z * LG[1]), fold(ST.x * z * LG[2])]), zc, 3.4]); }
  pts.sort((a, b) => a[0][2] - b[0][2]);
  for (const [q, c, rr] of pts){ const al = 0.35 + 0.6 * (q[2] + 0.9) / 1.8; dot(g, sx(q), sy(q), rr, c.endsWith(',') ? c + al.toFixed(2) + ')' : c); } }
// the φ ladder: a pair with ratio x^(2β−1) = φ^(2m) is on rung m at the scale x (RH.ChessboardRungs.OnRung); x → x² doubles m
const PHI = (1 + Math.sqrt(5)) / 2, LPHI = Math.log(PHI);
const LD = {beta: 0.75, x0: 20, J: 4};
function mOf(beta, x){ return (2 * beta - 1) * Math.log(x) / (2 * LPHI); }
function drawLadder(){ const [g, W, H] = canvas('lad', 0.62), m = {l: 52, r: 16, t: 14, b: 40}, J = LD.J;
  const rows = [['photon (β = 1)', 1, cssv('--open')], [`a pair at β = ${LD.beta.toFixed(2)}`, LD.beta, cssv('--equiv')]];
  const top = Math.max(1, ...rows.map(r => mOf(r[1], LD.x0) * 2 ** J)) * 1.08;
  const X = j => m.l + (W - m.l - m.r) * j / J, Y = v => H - m.b - (H - m.t - m.b) * v / top;
  g.clearRect(0, 0, W, H); g.strokeStyle = cssv('--line'); g.strokeRect(m.l, m.t, W - m.l - m.r, H - m.t - m.b);
  g.fillStyle = cssv('--muted'); g.font = '12px system-ui'; g.textAlign = 'center';
  for (let j = 0; j <= J; j++){ g.fillText(j ? `x^${2 ** j}` : 'x', X(j), H - m.b + 16); }
  g.fillText(`the scale, from x = ${LD.x0} (each step squares it)`, (m.l + W - m.r) / 2, H - 6);
  g.textAlign = 'right'; for (let k = 0; k <= 4; k++){ const v = top * k / 4; g.fillText(v.toFixed(v < 10 ? 1 : 0), m.l - 6, Y(v) + 4);
    g.strokeStyle = cssv('--grid'); g.beginPath(); g.moveTo(m.l, Y(v)); g.lineTo(W - m.r, Y(v)); g.stroke(); }
  g.save(); g.translate(14, (m.t + H - m.b) / 2); g.rotate(-Math.PI / 2); g.textAlign = 'center'; g.fillText('φ-exponent m', 0, 0); g.restore();
  g.strokeStyle = cssv('--sealed'); g.lineWidth = 3; g.beginPath(); g.moveTo(X(0), Y(0)); g.lineTo(X(J), Y(0)); g.stroke();
  g.fillStyle = cssv('--sealed'); g.textAlign = 'left'; g.fillText('m = 0: every zero on the line, every cusp form of every level', X(0) + 6, Y(0) - 7);
  for (const [lab, beta, col] of rows){ g.strokeStyle = col; g.fillStyle = col; g.lineWidth = 2; g.beginPath();
    for (let j = 0; j <= J; j++){ const v = mOf(beta, LD.x0) * 2 ** j; j ? g.lineTo(X(j), Y(v)) : g.moveTo(X(j), Y(v)); } g.stroke();
    for (let j = 0; j <= J; j++){ const v = mOf(beta, LD.x0) * 2 ** j; dot(g, X(j), Y(v), 3.5, col); if (j === J) g.fillText(`${lab}: m = ${v.toFixed(2)}`, X(j) - 200, Y(v) - 8); } }
  $('lad-stats').textContent = `at x = ${LD.x0}: photon m = ${mOf(1, LD.x0).toFixed(4)} (x = φ^(2m)), the pair at β = ${LD.beta.toFixed(2)} m = ${mOf(LD.beta, LD.x0).toFixed(4)}; each squaring of the scale doubles m`; }
function drawAll(){ drawSquare(); drawTorus(); drawCell(); drawLadder(); }
{ $('lbeta').addEventListener('input', e => { LD.beta = +e.target.value; $('lbeta-v').textContent = LD.beta.toFixed(2); drawLadder(); });
  $('lx0').addEventListener('input', e => { LD.x0 = +e.target.value; $('lx0-v').textContent = LD.x0; drawLadder(); });
  $('lrung3').addEventListener('click', () => { const b = 0.5 + 3 * LPHI / Math.log(LD.x0); if (b <= 1){ LD.beta = b; $('lbeta').value = b; $('lbeta-v').textContent = b.toFixed(3); drawLadder(); } }); }
{ const sel = $('glev'); T.levels.forEach(l => { const o = document.createElement('option'); o.value = l.q; o.textContent = `level ${l.q} (${l.forms.length} forms)`; sel.appendChild(o); });
  sel.addEventListener('change', () => { ST.lev = sel.value; drawAll(); });
  $('grung').addEventListener('input', e => { ST.x = +e.target.value; $('grung-v').textContent = ST.x; drawAll(); });
  $('gH').addEventListener('input', e => { ST.H = +e.target.value; $('gH-v').textContent = ST.H; drawAll(); });
  $('gzeros').addEventListener('click', e => { ST.zeros = !ST.zeros; e.target.classList.toggle('on', ST.zeros); drawAll(); });
  for (let k = 0; k < 3; k++){ const sp = $('gp' + k); T.primes.forEach((p, i) => { const o = document.createElement('option'); o.value = i; o.textContent = p; if (i === SEL[k]) o.selected = true; sp.appendChild(o); });
    sp.addEventListener('change', () => { const v = +sp.value; if (SEL.some((x, j) => j !== k && x === v)){ sp.value = SEL[k]; return; } SEL[k] = v; LG = SEL.map(i => Math.log(T.primes[i])); drawAll(); }); }
  drag('tor', 'tor', drawTorus); drag('cell', 'cell', drawCell); addEventListener('resize', drawAll); drawAll(); }
'''


def esc(s):
    return html.escape(str(s))


def collect():
    rows = []
    with open(L.P('dag', 'intake_graph.jsonl'), encoding='utf-8') as f:
        for line in f:
            if line.strip():
                r = json.loads(line)
                if any(f'/{d}/' in r['source'] for d in DATES):
                    rows.append(r)
    return rows


def module_table(rows):
    by = defaultdict(list)
    for r in rows:
        by[(r['source'].split('/')[2], r['source'].split('/')[3], r['module'])].append(r)
    mods = []
    for (date, folder, mod), rs in sorted(by.items()):
        sc = Counter(scope_of(r['name'], r['hyps'], r['concl']) for r in rs)
        mods.append(dict(date=date[6:], folder=folder, mod=mod, n=len(rs), sorry=sum('sorryAx' in r['axioms'] for r in rs),
                         doors=sum(bool(r['door']) for r in rs), equiv=sum(bool(r['equiv']) for r in rs),
                         every=sc['every level'], finite=sc['finite'], src=rs[0]['source'],
                         sealed_deps=len({d for r in rs for d in r['deps']}),
                         sorry_names=[r['name'] for r in rs if 'sorryAx' in r['axioms']]))
    return mods, by


def bars_svg(mods):
    W, rowh, left = 760, 22, 170
    mx = max(m['n'] for m in mods)
    sx = lambda v: (W - left - 60) * (v ** 0.5) / (mx ** 0.5)
    H = rowh * len(mods) + 26
    s = [f'<svg viewBox="0 0 {W} {H}" role="img" aria-label="theorems per module">']
    for i, m in enumerate(mods):
        y = 18 + i * rowh
        other = m['n'] - m['every'] - m['finite']
        x = left
        s.append(f'<text x="{left - 8}" y="{y + 11}" text-anchor="end" font-size="12" fill="var(--ink)">{esc(m["mod"])}</text>')
        for v, col, lab in ((m['every'], 'var(--sealed)', 'every level'), (m['finite'], 'var(--live)', 'finite'), (other, 'var(--muted)', 'neither')):
            w = sx(m['every'] + m['finite'] + other) * v / m['n'] if m['n'] else 0
            if w > 0:
                s.append(f'<rect x="{x:.1f}" y="{y}" width="{w:.1f}" height="14" rx="2" fill="{col}" opacity="0.85"><title>{esc(m["mod"])}: {v} {lab}</title></rect>')
                x += w
        tag = f' · {m["sorry"]} sorryAx' if m['sorry'] else ''
        s.append(f'<text x="{x + 6:.1f}" y="{y + 11}" font-size="11.5" fill="var(--muted)">{m["n"]}{tag}</text>')
    s.append('</svg>')
    return ''.join(s)


def graph_svg(mods, by):
    """modules as nodes, an edge A → B when a theorem of A uses a theorem of B (intake_deps), layered by depth"""
    name_mod = {r['name']: k[2] for k, rs in by.items() for r in rs}
    edges = set()
    for k, rs in by.items():
        for r in rs:
            for d in r['intake_deps']:
                if d in name_mod and name_mod[d] != k[2]:
                    edges.add((k[2], name_mod[d]))
    names = [m['mod'] for m in mods]
    depth = {}

    def dep(n, seen=()):
        if n in depth:
            return depth[n]
        ch = [b for a, b in edges if a == n and b not in seen]
        depth[n] = 0 if not ch else 1 + max(dep(b, seen + (n,)) for b in ch)
        return depth[n]
    for n in names:
        dep(n)
    layers = defaultdict(list)
    for n in names:
        layers[depth[n]].append(n)
    W, bw, bh, gx, gy = 900, 150, 26, 18, 56
    per = (W + gx) // (bw + gx)
    rows_of = []   # deepest layer on top; a layer wider than the page wraps onto further rows
    for d in sorted(layers, reverse=True):
        ns = sorted(layers[d])
        rows_of += [ns[i:i + per] for i in range(0, len(ns), per)]
    H = len(rows_of) * gy + 10
    xy = {}
    for k, ns in enumerate(rows_of):
        tot = len(ns) * bw + (len(ns) - 1) * gx
        x0 = max(6, (W - tot) / 2)
        for i, n in enumerate(ns):
            xy[n] = (x0 + i * (bw + gx), 10 + k * gy)
    s = [f'<svg viewBox="0 0 {W} {H}" role="img" aria-label="module dependencies">',
         '<defs><marker id="ah" viewBox="0 0 8 8" refX="7" refY="4" markerWidth="7" markerHeight="7" orient="auto">'
         '<path d="M0,0 L8,4 L0,8 z" fill="var(--muted)"/></marker></defs>']
    for a, b in sorted(edges):
        (x1, y1), (x2, y2) = xy[a], xy[b]
        down = y2 > y1
        s.append(f'<line x1="{x1 + bw / 2:.1f}" y1="{y1 + (bh if down else 0):.1f}" x2="{x2 + bw / 2:.1f}" y2="{y2 + (0 if down else bh):.1f}" stroke="var(--muted)" '
                 f'stroke-width="1.1" opacity="0.7" marker-end="url(#ah)"><title>{esc(a)} uses {esc(b)}</title></line>')
    mm = {m['mod']: m for m in mods}
    for n, (x, y) in xy.items():
        m = mm[n]
        col = 'var(--open)' if m['sorry'] else 'var(--sealed)'
        s.append(f'<g><rect x="{x:.1f}" y="{y:.1f}" width="{bw}" height="{bh}" rx="6" fill="var(--panel)" stroke="{col}" stroke-width="1.6"/>'
                 f'<text x="{x + bw / 2:.1f}" y="{y + 17:.1f}" text-anchor="middle" font-size="12" fill="var(--ink)">{esc(n)}</text>'
                 f'<title>{esc(n)}: {m["n"]} theorems, {m["sorry"]} on sorryAx, {m["doors"]} doors, {m["sealed_deps"]} sealed statements used</title></g>')
    s.append('</svg>')
    return ''.join(s), len(edges)


def off_map():
    out = []
    for src, o in OFF_MAP:
        if not os.path.exists(L.P(src)):
            continue
        line = f'<li><span class="mono">{esc(src)}</span>'
        if o and os.path.exists(L.P(o)):
            ax = [l.strip() for l in open(L.P(o), encoding='utf-8') if 'depends on axioms' in l]
            nsorry = sum('sorryAx' in a for a in ax)
            line += f': {len(ax)} axiom lines in <span class="mono">{esc(os.path.basename(o))}</span>, {nsorry} with sorryAx'
        else:
            line += ': no recorded output file read here'
        out.append(line + '</li>')
    return '<ul class="note">' + ''.join(out) + '</ul>'


def main():
    rows = collect()
    mods, by = module_table(rows)
    tot = len(rows)
    proved = sum('sorryAx' not in r['axioms'] for r in rows)
    doors = [r['name'] for r in rows if r['door'] or r['equiv']]
    ev = sum(m['every'] for m in mods)
    fi = sum(m['finite'] for m in mods)
    gsvg, ne = graph_svg(mods, by)
    trs = ''.join(
        f'<tr><td>{esc(m["date"])}</td><td class="mono">{esc(m["folder"])}</td><td class="mono">{esc(m["mod"])}</td><td>{m["n"]}</td>'
        f'<td>{m["n"] - m["sorry"]}</td><td>{m["sorry"] or ""}</td><td>{m["doors"] or ""}</td><td>{m["every"] or ""}</td><td>{m["finite"] or ""}</td>'
        f'<td>{m["sealed_deps"]}</td></tr>' for m in mods)
    sorry_list = ''.join(f'<li>{L.stmt(n)}</li>' for m in mods for n in m['sorry_names'])
    groups = ''.join(
        f'<section id="{gid}"><h2>{esc(title)}</h2><p class="lede">{esc(lede)}</p>{L.lean_card(names)}</section>'
        for gid, title, lede, names in GROUPS)
    T = json.load(open(L.P(*TORUS), encoding='utf-8'))
    iw_out = L.P(*IWASAWA, 'IwasawaNode.out')
    iw_lines = [l.strip() for l in open(iw_out, encoding='utf-8') if 'depends on axioms' in l] if os.path.exists(iw_out) else []
    iw_desc = {'windowBound_of_iwasawa': 'the count with UnitLink and HostSupply gives the bound on windows',
               'everyCharacter_of_iwasawa': 'and so the GRH root\'s statement, through the proved windowed Landau step',
               'riemannHypothesis_of_iwasawa': 'and RH', 'vWinIcosian_of_vWin': 'the count over all pages gives the count over the icosian pages',
               'iwasawaCount_zero': 'with the lengths abstract, the count holds for zero lengths: the split has content only for the true lengths',
               'VVle.mono': 'the length bound is monotone'}
    iw_rows = ''.join(f'<li><span class="mono">{esc(m.group(1))}</span> {esc(m.group(2))}: {esc(iw_desc.get(m.group(1).split("IwasawaNode.")[-1], ""))}</li>'
                      for m in (re.match(r"'([^']+)' depends on axioms: (.*)", l) for l in iw_lines) if m)
    iwasawa_html = (f'<div class="card"><h4>In Lean (axiom lines from <span class="mono">IwasawaNode.out</span>; the file is not on the intake map)</h4>'
                    f'<ul class="note">{iw_rows}</ul><p class="note">Open, as its NOTES say: the lengths themselves (the Tate–Shafarevich groups of '
                    f'Tate twists over the pages, not in Mathlib; an input here), <span class="mono">UnitLink</span> (the count to the per-unit '
                    f'inequality; of N4\'s strength for any other input) and <span class="mono">HostSupply</span>. Not done: an Iwasawa growth law '
                    f'(μ, λ, ν along the pages) as a statement, and the tower doors rewritten on the icosian levels 𝔭ⁿ.</p></div>')
    chk = T['checks']
    geo = f'''
<section id="geo">
  <h2>On the torus and in the Kerr cell</h2>
  <p class="lede">An eigenvalue of a Hecke operator T<sub>ℓ</sub> on a cusp form is 2√ℓ·cos θ<sub>ℓ</sub>, the identity
  ℓ<sup>ρ</sup> + ℓ<sup>1−ρ</sup> = 2√ℓ·cos(ω(ρ) log ℓ) with ω(ρ) = −i(ρ − ½), so 2√ℓ·cos(γ log ℓ) for ρ = ½ + iγ, is
  <span class="mono">RH.KerrModeMap.hecke_eq_cos</span>, and in
  exponents the rung x of either is 2ℓ<sup>x/2</sup>·cos(xθ): a rung multiplies the angle. So every cusp form of a level is a
  point of a torus of angles, one angle per prime, and every zero ½ + iγ of ζ is the point (γ log 2, γ log 3, …): all of ζ's
  zeros lie on one straight line through the origin, of slope log 3 / log 2 on the torus of 2 and 3. A rung x sends a form's
  angles θ to xθ, and moves ζ's points along that same line, to height xγ.</p>
  <div class="controls">
    <div class="ctl"><label>rung x = <b id="grung-v">1</b></label><input id="grung" type="range" min="1" max="8" step="1" value="1"></div>
    <div class="ctl" style="flex:0 0 auto;min-width:0"><label for="glev">levels</label><select id="glev" class="btn"><option value="all">all 58 certified levels</option></select></div>
    <div class="ctl"><label>ζ's zeros up to height <b id="gH-v">60</b></label><input id="gH" type="range" min="15" max="300" step="5" value="60"></div>
    <button class="btn on" id="gzeros">ζ's zeros</button>
    <div class="ctl" style="flex:0 0 auto;min-width:0"><label>the primes (one dimension each)</label><span><select id="gp0" class="btn"></select>
      <select id="gp1" class="btn"></select> <select id="gp2" class="btn"></select></span></div>
  </div>
  <p class="note">More primes, more dimensions: the angles at 2, 3, 5, 7, 11, 13 are computed for every form; the torus uses the first two
    primes chosen, the cell all three. The directions are independent: Σ c<sub>p</sub> log p = 0 with integers forces every c<sub>p</sub> = 0
    (<span class="mono">RH.PrimeDimensions.log_primes_independent</span>), so each prime adds a dimension, and ζ's line t ↦ (t log p)<sub>p</sub>
    returns to the origin of no torus of two primes (<span class="mono">line_never_closes</span>).</p>
  <div class="grid2">
    <div class="chart"><h4>The cell of the angles at two primes (2 and 3 at first)</h4><div class="cap">each dot a cusp form (colour: its level, blue 11 to
      orange 293); purple: ζ's zeros at (γ log 2, γ log 3) on their line, each angle folded into [0, π] (θ and −θ give one eigenvalue), so ζ's line
      becomes a billiard path</div><canvas id="sq"></canvas><p class="note" id="sq-stats"></p></div>
    <div class="chart"><h4>The torus of the angles at two primes (drag to turn)</h4><div class="cap">the full angle at 2 around, at 3
      through; a form is the four points (±θ₂, ±θ₃), a zero the two points ±(γ log 2, γ log 3); ζ's line winds round the torus without
      closing, since log 3 / log 2 is irrational</div><canvas id="tor"></canvas></div>
  </div>
  <div class="grid2">
    <div class="chart"><h4>The cell of three primes; at 2, 3, 5 the Kerr cell (drag to turn)</h4><div class="cap">the cube [0, π]³ of the angles
      at the three primes of the Kerr page's cell {{2, 3, 5}}; the same forms and the same zeros, ζ's line folded into the cube</div>
      <canvas id="cell"></canvas></div>
    <div class="chart"><h4>What is checked, and what is drawn</h4>
      <ul class="note">
        <li>The angles at 2 are those of the Lean certificates <span class="mono">c11 … c293</span>: Sage's B(2) has the same
          spectrum at all {chk['levels']} levels (largest difference {chk['max |spectrum(Sage B2) - spectrum(Lean certificate)|']:.1e}).</li>
        <li>The angles at 3 and 5 are computed (Sage's Brandt matrices, diagonalised with B(2); residual
          {chk['max |B_l v - lambda v| after joint diagonalisation']:.1e}); they are not in Lean, nor are those at 7, 11, 13 (omitted at the level equal to the prime). Every one is real: the largest
          |λ<sub>ℓ</sub>|/2√ℓ over the {chk['forms']} forms is {chk['max over forms of |lambda_l| / 2 sqrt l']:.4f}, as FLT's
          bound at every level (<span class="mono">RH.FLTRamanujan.Levels.ramanujan_every_level</span>) says.</li>
        <li>Spot checks against the elliptic curves of those conductors: level 11 gives (a₂, a₃, a₅) = (−2, −1, 1), level 37 gives
          (−2, −3, −2) and (0, 1, 0).</li>
        <li>ζ's zeros: PARI's <span class="mono">lfunzeros</span>, {chk['zeros up to 300']} zeros with 0 &lt; γ ≤ 300. They are
          found on the critical line, so this draws the line; it does not test it.</li>
        <li>A zero off the line, ½ + δ + iγ with δ ≠ 0, has the complex angle (γ − iδ) log ℓ: it is not a point of the torus or
          the cell. The forms of every level are points of the cell at every rung: <span class="mono">rung_every_level</span>, on
          <span class="mono">ramanujan_every_level</span>, given the twenty FLT statements it takes as hypotheses (axiom lines in
          <span class="mono">ExponentEveryLevel.out</span>; not on the intake map).</li>
      </ul></div>
  </div>
  {L.lean_card(GEO_NAMES)}
</section>
<section id="phi">
  <h2>The φ exponents</h2>
  <p class="lede">The same objects with the golden ratio as the base. A pair whose ratio is x<sup>2β−1</sup> at the scale x is on rung
  m when x<sup>2β−1</sup> = φ<sup>2m</sup> (<span class="mono">RH.ChessboardRungs.OnRung</span>); its ladder value is φ<sup>2m</sup> +
  φ<sup>−2m</sup>, and squaring the scale doubles the rung (<span class="mono">onRung_double</span>: the record's rungs 3, 6, 12, 24, 48,
  <span class="mono">rungs</span>). Rung 0 is the critical line: for x &gt; 1 a pair is on rung 0 exactly when β = ½
  (<span class="mono">onRung_zero_iff</span>), and its ladder value is then 2, its least (<span class="mono">pairLadder_eq_two_iff</span>).
  Every zero of ζ on the line, and every cusp form of every level (its Satake pair has ratio of modulus 1, by FLT's bound at every level, given its twenty statements),
  sits on rung 0 at every scale; the photon (β = 1) sits on rung log x / (2 log φ) and climbs; a zero off the line would climb with it.
  φ is the fundamental unit of ℤ[φ], the ring of the icosians' field ℚ(√5).</p>
  <div class="controls">
    <div class="ctl"><label>a pair at β = <b id="lbeta-v">0.75</b></label><input id="lbeta" type="range" min="0.5" max="1" step="0.005" value="0.75"></div>
    <div class="ctl"><label>starting scale x = <b id="lx0-v">20</b></label><input id="lx0" type="range" min="2" max="200" step="1" value="20"></div>
    <button class="btn" id="lrung3">start the pair on rung 3</button>
  </div>
  <div class="chart"><h4>The φ ladder: rung against scale</h4><div class="cap">m = (2β − 1) log x / (2 log φ); green, rung 0;
    orange, the photon; purple, a pair off the line at the β of the slider; each step to the right squares the scale and doubles m</div>
    <canvas id="lad"></canvas><p class="note" id="lad-stats"></p></div>
  {L.lean_card(LADDER_NAMES)}
</section>
<section id="iwasawa">
  <h2>From finite towers to the Iwasawa tower</h2>
  <p class="lede">The 58 certified levels above are a finite tower: each prime level is a new spectrum, positive by FLT's bound, and
  the record's tower doors need the levels' forms to tend to ζ's, which they do not (they tend to Serre's average law; the
  <span class="mono">born_exact</span> negatives, and §4.1 of <span class="mono">paper/path_2026-11-21.md</span>). An Iwasawa tower is one
  structure, governed at every page by finitely many invariants. The record's Iwasawa node (another session, 21 November,
  <span class="mono">intake/raw/plans_2026-11-21/iwasawa_node/</span>) states the outside tree's count over the pages of the 2-power
  cyclotomic tower, with the pages through the icosian field (√5 in the page, the golden level) beside it.</p>
  {iwasawa_html}
  <p class="lede">The tower doors rewritten on such towers (<span class="mono">intake/raw/plans_2026-11-21/tower_doors/</span>): what a door
  uses of a level is a half-step family at one prime with the bound of Ramanujan, so it runs on any tower of them, the icosian levels
  𝔭ⁿ⁺¹ over ℤ[φ] included (their bound of Ramanujan, Blasius's for Hilbert modular forms over ℚ(√5), is an input). The pages' mass
  grows as N𝔭ⁿ, proved from the degeneracy maps. The door's input is still a convergence to ζ's deficit, as strong as RH and no
  stronger (<span class="mono">tower_input_iff_rh</span>): a different tower changes which pages carry the limit, not what the limit must be.</p>
  {L.lean_card(TOWER_NAMES)}
</section>'''
    body = geo + f'''
<section id="landed">
  <h2>What is in Lean</h2>
  <p class="lede">The intake modules of 20 and 21 November that compile on the intake map, read off Lean: each theorem's
  axiom line as Lean prints it, its dependencies, and whether Lean marks it a door or an equivalence with RH.</p>
  <div class="stats">
    <div class="stat"><b>{len(mods)}</b><span>modules</span></div>
    <div class="stat"><b>{tot}</b><span>theorems</span></div>
    <div class="stat"><b>{proved}</b><span>with no sorryAx</span></div>
    <div class="stat"><b>{tot - proved}</b><span>on sorryAx</span></div>
    <div class="stat"><b>{len(doors)}</b><span>doors or equivalences</span></div>
    <div class="stat"><b>{ev}</b><span>every level</span></div>
    <div class="stat"><b>{fi}</b><span>finite</span></div>
  </div>
  <div class="grid2">
    <div class="chart"><h4>Theorems per module</h4><div class="cap">bar length ∝ √(number of theorems); green every level, amber
      finite (a certificate or a level number in the name), grey neither; the count, and how many rest on sorryAx</div>{bars_svg(mods)}
      <div class="legend"><span>■ <b style="color:var(--sealed)">every level</b></span><span>■ <b style="color:var(--live)">finite</b></span><span>■ neither</span></div></div>
    <div class="chart"><h4>Which module uses which</h4><div class="cap">an arrow A → B when a theorem of A uses a theorem of B
      ({ne} arrows); green frame: no theorem on sorryAx, orange: some</div>{gsvg}</div>
  </div>
  <div class="tbl"><table><thead><tr><th>date</th><th>folder</th><th>module</th><th>theorems</th><th>no sorryAx</th><th>sorryAx</th>
    <th>doors</th><th>every level</th><th>finite</th><th>sealed statements used</th></tr></thead><tbody>{trs}</tbody></table></div>
  <p class="note">On sorryAx (the open nodes these modules name):</p><ul class="note">{sorry_list}</ul>
  <p class="note">Files of these dates not on the intake map (they need build paths the map's script does not supply):</p>{off_map()}
</section>
<section id="doors-s">
  <h2>Doors and equivalences</h2>
  <p class="lede">Every theorem of these modules that Lean marks as a door to RH or an equivalence with it, with its hypotheses
  and conclusion as Lean prints them.</p>
  {L.lean_card(doors)}
</section>
{groups}
'''
    footer = ('Generated by <span class="mono">scripts/newview.py</span>. Every row, count, arrow and badge: <span class="mono">dag/intake_graph.jsonl</span> '
              '(Lean\'s output for the compiled intake modules) and <span class="mono">dag/routes.jsonl</span>; the scope badge is a reading of the '
              'statement\'s text (<span class="mono">scripts/viewer.py</span>, <span class="mono">scope_of</span>). The torus and the cell: the angles from '
              '<span class="mono">intake/raw/plans_2026-11-21/exponent_torus/scratch/torus_data.json</span> (Sage and PARI, checked against the Lean '
              'certificates at 2), drawn in this browser; pictures of the definitions, not statuses. No other number on this page comes from a computation.')
    short = {'phi': 'φ exponents', 'iwasawa': 'Iwasawa', 'exp': 'Exponents', 'closed': 'Closed polynomial', 'pencil': 'Pencils', 'hconv': 'hconv', 'hodge': 'Kernel of ξ', 'rungs': 'Rungs'}
    anchors = [('geo', 'Torus and cell'), ('phi', 'φ exponents'), ('iwasawa', 'Iwasawa'), ('landed', 'In Lean'), ('doors-s', 'Doors')] + [(g[0], short[g[0]]) for g in GROUPS]
    out = L.P('dag', 'viewer', 'new.html')
    with open(out, 'w', encoding='utf-8') as f:
        f.write(L.page('new.html', 'New in Lean: 20 and 21 November', anchors, body, footer, {'T': T}, GEO_SCRIPT))
    missing = [n for _g, _t, _l, ns in GROUPS for n in ns if n not in L.lean()['R'] and n not in L.lean()['I']]
    print(f'newview: {len(mods)} modules, {tot} theorems ({proved} with no sorryAx), {len(doors)} doors or equivalences, '
          f'{ev} every level, {fi} finite, {ne} module arrows; named statements missing: {missing or "none"}; '
          f'wrote dag/viewer/new.html ({os.path.getsize(out) // 1024} KB)')


if __name__ == '__main__':
    main()
