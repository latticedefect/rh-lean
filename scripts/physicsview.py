#!/usr/bin/env python3
"""scripts/physicsview.py — write dag/viewer/physics.html, the physics of the approach: a prime's Kerr hole with its ergosurfaces,
temperature, photon and a matter frequency; the band between the real angles and the touch, crossed by the critical strip; the
horizon-window temperature at the prime 2; the ladder of rungs; and the bundle RH.PhysicsOfRH.SolvedPhysics. The Lean statements
quoted are in intake/raw/plans_2026-11-22/hecke_touch/ (RH.HeckeTouch, RH.ErgoBand, RH.ErgoTemp, RH.RungsTouch) and
plans_2026-11-22/physics_of_rh/ (RH.PhysicsOfRH), all on standard axioms; paper/physics_2026-11-22.md writes them up. The matter
frequencies shown are those of the curve 11a, counted in the browser. No library. Run from the repo root with /usr/bin/python3."""
import os
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PAGES_NAV = ('<a href="math.html">RH as mathematics</a><a href="routes.html">Routes</a><a href="zeros.html">Zeros</a>'
             '<a href="cusp.html">Photon and cusp</a><a href="holes.html">Holes</a><a href="brandt.html">Brandt joins</a>'
             '<a href="geometry.html">Geometry</a><a href="kerr.html">Kerr</a><a href="flow.html">Flow</a>'
             '<a href="new.html">New in Lean</a><a href="results.html">New results</a><a href="loops.html">Loops</a>'
             '<a href="orbits.html">Orbits</a><a href="step.html">Step</a><a href="levels.html">Levels</a>'
             '<a href="unfold.html">Unfold</a><a href="tower.html">Tower</a><a href="codes.html">Codes</a><a href="index.html#/live">Statement graph →</a>')

HTML = r"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>The physics</title>
__CSS__
</head>
<body>
<header>
  <h1>The physics</h1>
  <nav class="sec"><a href="#hole">A prime's hole</a><a href="#band">The band</a><a href="#temp">Temperature at 2</a><a href="#ladder">The rungs</a><a href="#solved">Solved</a></nav>
  <details><summary>Pages ▾</summary><nav>__NAV__</nav></details>
</header>
<main>
<section><div class="card">
  <p style="margin-top:0">The physical picture behind the approach, as Lean has checked it. Each prime <i>p</i> is a Kerr hole with mass
  <span class="mono">M = (p+1)/4</span>, spin <span class="mono">a = √p/2</span> and horizons <span class="mono">r₊ = p/2</span>,
  <span class="mono">r₋ = ½</span>. Its two ergosurfaces <span class="mono">M ± √(M² − a² cos²θ)</span> meet at the imaginary angle
  <span class="mono">touch = ½ log p</span>, half the prime's quantum <span class="mono">log p</span>. Matter (the cusp forms) lives
  at real angles inside the ergoregion. The photon (the Eisenstein value <span class="mono">p + 1</span>) lives where the
  ergosurfaces close. For light moving on the lattice, see <a href="tower.html">the tower</a>.</p>
  <label>Prime <input id="prime" type="number" min="2" max="200000" value="3" style="width:110px;font:14px var(--mono)"></label>
  <button id="prevp">◀ previous prime</button><button id="nextp">next prime ▶</button> <span class="muted" id="primeinfo"></span>
</div></section>

<section id="hole"><h2>A prime's Kerr hole</h2>
<div class="row">
  <div class="card grow"><canvas id="holecv" style="width:100%;display:block"></canvas>
    <div class="legend"><span><i class="sw" style="background:#444"></i>horizons r₊, r₋</span>
    <span><i class="sw" style="background:var(--band)"></i>the ergoregion (between r₊ and the outer ergosurface)</span>
    <span><i class="sw" style="background:var(--matter)"></i>matter: 11a's frequency at its angle θ</span>
    <span><i class="sw" style="background:var(--photon)"></i>r = M, where the ergosurfaces close at the photon</span></div></div>
  <div class="card grow"><div class="kv" id="holekv"></div>
    <p class="note">At a Hecke value <span class="mono">λ = 2√p cos θ</span> the ergosurface has
    <span class="mono">M² − a² cos²θ = ((p+1)² − λ²)/16</span>. It lies outside the horizon exactly when
    <span class="mono">λ² ≤ 4p</span>, the Ramanujan bound (RH.ErgoTemp.ergo_outside_iff_ramanujan). At the photon
    <span class="mono">λ = p + 1</span> the two ergosurfaces close (ergo_photon). The hole's surface gravity is
    <span class="mono">κ₊ = tanh(touch)/p</span>, its Hawking temperature <span class="mono">κ₊/2π</span> (surface_gravity_prime).</p></div>
</div></section>

<section id="band"><h2>The band: the critical strip at this prime</h2>
<div class="card">
  <canvas id="bandcv" style="width:100%;display:block"></canvas>
  <label>Re s = σ <input id="sigma" type="range" min="0" max="1" step="0.005" value="0.75" style="width:60%;vertical-align:middle"></label>
  <span class="mono" id="sigmaout"></span>
  <p class="note">The point <span class="mono">s = σ</span> has Hecke pair <span class="mono">p^σ + p^{1−σ} = 2√p cosh((σ − ½) log p)</span>.
  At <span class="mono">σ = ½</span> it sits on the Ramanujan edge, the real angles. The open strip <span class="mono">0 &lt; σ &lt; 1</span>
  is exactly the band strictly inside the touch (RH.ErgoBand.strip_iff_inside_touch). The pole <span class="mono">σ = 1</span> is at the
  photon (pole_at_touch). Matter never enters the band (tower_ergoregion_empty). RH puts every zero of ζ at σ = ½.</p>
</div></section>

<section id="temp"><h2>The temperature window at the prime 2</h2>
<div class="card">
  <canvas id="tempcv" style="width:100%;display:block"></canvas>
  <label>rung D <input id="rung" type="range" min="1" max="6" step="0.01" value="3" style="width:60%;vertical-align:middle"></label>
  <span class="mono" id="rungout"></span>
  <p class="note">The record's horizon-window temperature <span class="mono">rungTemp D = 2^{D/4} + 2^{1−D/4}</span> is the Hecke value at 2
  of <span class="mono">Re s = D/4</span> (RH.ErgoTemp.rungTemp_eq). Its window <span class="mono">2√2 &lt; rungTemp &lt; 3</span> holds
  exactly for <span class="mono">D ≠ 2</span>, <span class="mono">D &lt; 4</span> (rungTemp_in_window_iff). That is the band at q = 2, crossed as
  the rung goes from 2 to 4.</p>
</div></section>

<section id="ladder"><h2>The ladder of rungs</h2>
<div class="card"><table id="ladder"></table>
<p class="note">Rung D's Eisenstein photon sits D/2 − 1 touches out, which is its horizon gap r₊ − r₋ (RH.RungsTouch.photon_touches_eq_gap).
At D = 2 the horizons meet and the touch is 0 (touch_two): the extremal, cold hole (surface_gravity_extremal). Which rungs carry cusp
frequencies is classical.</p></div>
</section>

<section id="solved"><h2>Solved: the physics is RH</h2>
<div class="card">
  <p style="margin-top:0"><b>RH.PhysicsOfRH.SolvedPhysics</b> bundles the physics of the approach that is equivalent to RH. Lean proves
  <span class="mono">SolvedPhysics ↔ RiemannHypothesis</span> (solvedPhysics_iff_rh, standard axioms).</p>
  <table id="solvedtab"></table>
  <p class="note">Where RH stands. Mathlib's RiemannHypothesis is reported proved by Levent Alpöge's Lean archive (reports of 2026-11-21 in
  the record). 17,293 of its modules are built here, and their door to our roots compiles: solvedPhysics_of_vWin_hyps derives the bundle from
  the archive's two inputs VWin and HypsAlt, whose remaining modules are not built here. Our own roots are not closed in our build. Full
  write-up: paper/physics_2026-11-22.md.</p>
</div></section>
</main>
<script>
const css = n => getComputedStyle(document.documentElement).getPropertyValue(n).trim();
let p = 3;
const isPrime = n => { if (n < 2 || n % 1) return false; for (let d = 2; d * d <= n; d++) if (n % d === 0) return false; return true; };
const mulmod = (a, b, m) => Number((BigInt(a) * BigInt(b)) % BigInt(m));
function powmod(b, e, m) { let r = 1; b %= m; while (e > 0) { if (e & 1) r = mulmod(r, b, m); b = mulmod(b, b, m); e = Math.floor(e / 2); } return r; }
const cache = {};
// 11a: y^2 + y = x^3 - x^2 - 10x - 20; for odd p, a_p = -sum_x (4 f(x) + 1 | p); a_2 = -2
function a11(p) { if (p in cache) return cache[p]; if (p === 2) return -2; let s = 0;
  for (let x = 0; x < p; x++) { const f = ((mulmod(mulmod(x, x, p), x, p) - mulmod(x, x, p) - 10 * x - 20) % p + p) % p, v = (4 * f + 1) % p;
    if (v) s += powmod(v, (p - 1) / 2, p) === 1 ? 1 : -1; }
  return cache[p] = -s; }
function canvas(id, frac) { const cv = document.getElementById(id), w = cv.clientWidth, h = Math.round(w * frac), d = window.devicePixelRatio || 1;
  cv.width = Math.round(w * d); cv.height = Math.round(h * d); cv.style.height = h + 'px'; const c = cv.getContext('2d'); c.setTransform(d, 0, 0, d, 0, 0); return [c, w, h]; }
function drawHole() {
  const [c, W, H] = canvas('holecv', 0.85), M = (p + 1) / 4, a = Math.sqrt(p) / 2, rp = p / 2, rm = 0.5, cx = W / 2, cy = H / 2;
  const S = (Math.min(W, H) / 2 - 16) / (2 * M), lam = a11(p), th = Math.acos(Math.max(-1, Math.min(1, lam / (2 * Math.sqrt(p)))));
  c.clearRect(0, 0, W, H);
  const rE = (t, sgn) => M + sgn * Math.sqrt(Math.max(0, M * M - a * a * Math.cos(t) ** 2));
  const path = (sgn) => { c.beginPath(); for (let k = 0; k <= 360; k++) { const t = k * Math.PI / 180, r = rE(t, sgn) * S; const x = cx + r * Math.sin(t), y = cy - r * Math.cos(t); k ? c.lineTo(x, y) : c.moveTo(x, y); } c.closePath(); };
  path(1); c.fillStyle = css('--band'); c.fill(); c.strokeStyle = css('--hi'); c.lineWidth = 1.5; c.stroke();
  c.beginPath(); c.arc(cx, cy, rp * S, 0, 7); c.fillStyle = css('--panel'); c.fill(); c.strokeStyle = '#444'; c.lineWidth = 2; c.stroke();
  path(-1); c.strokeStyle = css('--hi'); c.setLineDash([3, 3]); c.lineWidth = 1; c.stroke(); c.setLineDash([]);
  c.beginPath(); c.arc(cx, cy, Math.max(1.5, rm * S), 0, 7); c.strokeStyle = '#444'; c.lineWidth = 1.5; c.stroke();
  c.beginPath(); c.arc(cx, cy, M * S, 0, 7); c.strokeStyle = css('--photon'); c.setLineDash([6, 4]); c.lineWidth = 1.5; c.stroke(); c.setLineDash([]);
  c.strokeStyle = css('--muted'); c.beginPath(); c.moveTo(cx, cy - 2 * M * S); c.lineTo(cx, cy + 2 * M * S); c.stroke();
  c.fillStyle = css('--muted'); c.font = '11px sans-serif'; c.fillText('spin axis', cx + 4, 14);
  if (p !== 11) { const r = rE(th, 1) * S; [[1, 1], [-1, 1]].forEach(([sx]) => { c.beginPath(); c.arc(cx + sx * r * Math.sin(th), cy - r * Math.cos(th), 6, 0, 7); c.fillStyle = css('--matter'); c.fill(); }); }
  const kp = (p - 1) / (p * (p + 1)), tau = Math.log(p) / 2;
  document.getElementById('holekv').innerHTML =
    '<b>M, a</b><span class="mono">' + M.toFixed(3) + ', ' + a.toFixed(3) + '</span><b>r₊, r₋</b><span class="mono">' + rp + ', 0.5</span>' +
    '<b>touch = ½ log p</b><span class="mono">' + tau.toFixed(4) + '</span>' +
    '<b>κ₊ = tanh(touch)/p</b><span class="mono">' + kp.toFixed(5) + ' = ' + (Math.tanh(tau) / p).toFixed(5) + '</span>' +
    '<b>Hawking T = κ₊/2π</b><span class="mono">' + (kp / (2 * Math.PI)).toExponential(3) + '</span>' +
    '<b>photon p + 1</b><span class="mono">' + (p + 1) + ' = 2√p cosh(touch) = ' + (2 * Math.sqrt(p) * Math.cosh(tau)).toFixed(4) + '</span>' +
    '<b>11a: a_p</b><span class="mono">' + lam + ', angle θ = ' + (th * 180 / Math.PI).toFixed(1) + '°, |a_p| ≤ 2√p = ' + (2 * Math.sqrt(p)).toFixed(3) + '</span>' +
    '<b>ergosurface at θ</b><span class="mono">M² − a²cos²θ = ' + (((p + 1) ** 2 - lam * lam) / 16).toFixed(3) + ' ≥ M² − a² = ' + (((p - 1) ** 2) / 16).toFixed(3) + '</span>';
  document.getElementById('primeinfo').textContent = p === 11 ? '(11 is the level of 11a: no matter frequency drawn there)' : '';
}
function drawBand() {
  const [c, W, H] = canvas('bandcv', 0.22), s = +document.getElementById('sigma').value, R = 2 * Math.sqrt(p), P = p + 1;
  const X = v => 20 + (W - 40) * (v + P * 1.08) / (2 * P * 1.08), y = H / 2;
  c.clearRect(0, 0, W, H);
  c.fillStyle = css('--band'); c.fillRect(X(R), y - 14, X(P) - X(R), 28); c.fillRect(X(-P), y - 14, X(-R) - X(-P), 28);
  c.fillStyle = css('--matter'); c.globalAlpha = 0.3; c.fillRect(X(-R), y - 6, X(R) - X(-R), 12); c.globalAlpha = 1;
  c.fillStyle = css('--photon'); c.beginPath(); c.arc(X(P), y, 7, 0, 7); c.fill();
  if (p !== 11) { c.fillStyle = css('--matter'); c.beginPath(); c.arc(X(a11(p)), y, 6, 0, 7); c.fill(); }
  const v = Math.pow(p, s) + Math.pow(p, 1 - s);
  c.strokeStyle = css('--ink'); c.lineWidth = 2; c.beginPath(); c.moveTo(X(v), y - 20); c.lineTo(X(v), y + 20); c.stroke();
  c.fillStyle = css('--muted'); c.font = '11px sans-serif'; c.textAlign = 'center';
  [[-R, '−2√p'], [R, '2√p'], [P, 'p+1']].forEach(([x, t]) => c.fillText(t, X(x), H - 4)); c.fillText('matter (real angles)', X(0), y - 18);
  const where = Math.abs(s - 0.5) < 1e-9 ? 'on the real angles: the critical line' : (s <= 0 || s >= 1) ? 'at the touch: the photon (the pole at σ = 1)' : 'inside the band: the ergoregion';
  document.getElementById('sigmaout').textContent = 'σ = ' + s.toFixed(3) + ': p^σ + p^(1−σ) = ' + v.toFixed(3) + ', ' + where;
}
function drawTemp() {
  const [c, W, H] = canvas('tempcv', 0.2), D = +document.getElementById('rung').value, T = Math.pow(2, D / 4) + Math.pow(2, 1 - D / 4);
  const lo = 2.6, hi = 3.6, X = v => 20 + (W - 40) * (v - lo) / (hi - lo), y = H / 2;
  c.clearRect(0, 0, W, H); c.fillStyle = css('--band'); c.fillRect(X(2 * Math.SQRT2), y - 14, X(3) - X(2 * Math.SQRT2), 28);
  c.fillStyle = css('--matter'); c.beginPath(); c.arc(X(2 * Math.SQRT2), y, 5, 0, 7); c.fill();
  c.fillStyle = css('--photon'); c.beginPath(); c.arc(X(3), y, 6, 0, 7); c.fill();
  c.strokeStyle = css('--ink'); c.lineWidth = 2; c.beginPath(); c.moveTo(X(Math.min(hi, T)), y - 20); c.lineTo(X(Math.min(hi, T)), y + 20); c.stroke();
  c.fillStyle = css('--muted'); c.font = '11px sans-serif'; c.textAlign = 'center'; c.fillText('2√2: the edge at 2', X(2 * Math.SQRT2), H - 4); c.fillText('3: the photon at 2', X(3), H - 4);
  const inw = T > 2 * Math.SQRT2 + 1e-12 && T < 3 - 1e-12;
  document.getElementById('rungout').textContent = 'D = ' + D.toFixed(2) + ': rungTemp = ' + T.toFixed(4) + (inw ? ' (in the window: the band)' : ' (outside the window)');
}
function tables() {
  const L = [['rung D', 'lattice', 'weight D/2', 'touches out D/2 − 1', 'cusp part']].concat([[2, 'ℤ²', 1, 0, 'none (extremal: touch 0)'], [4, 'ℤ⁴, D₄', 2, 1, 'none at their level'], [8, 'E₈', 4, 3, 'none'], [16, 'E₈², D₁₆⁺', 8, 7, 'none'], [24, 'Leech', 12, 11, 'Δ'], [32, 'rank 32', 16, 15, 'Δ E₄']]);
  document.getElementById('ladder').innerHTML = L.map((r, i) => '<tr>' + r.map(x => i ? '<td>' + x + '</td>' : '<th>' + x + '</th>').join('') + '</tr>').join('');
  const S = [['field of SolvedPhysics', 'physical statement'], ['kerr', 'the whole Kerr picture: every zero\'s horizons coincide, its Hecke pairs lie within the Ramanujan circle at every prime, it pays its heat by its turn, the zeros sit in the gap between the slits, the rungs are confined (Hawking–Page), the window rungs are definite, the resonances sit at ¼'], ['touch_step', 'positivity carries across the ergospheres\' touch at every rung'], ['stretch', 'the residual at every touch ratio is nonnegative']];
  document.getElementById('solvedtab').innerHTML = S.map((r, i) => '<tr>' + r.map(x => i ? '<td style="text-align:left">' + x + '</td>' : '<th style="text-align:left">' + x + '</th>').join('') + '</tr>').join('');
}
const inp = document.getElementById('prime');
function setPrime(n) { n = Math.max(2, Math.min(200000, Math.round(n))); while (!isPrime(n) && n < 200000) n++; p = n; inp.value = n; drawHole(); drawBand(); }
inp.addEventListener('change', () => setPrime(+inp.value));
document.getElementById('nextp').onclick = () => { let n = p + 1; while (!isPrime(n)) n++; setPrime(n); };
document.getElementById('prevp').onclick = () => { let n = p - 1; while (n > 2 && !isPrime(n)) n--; setPrime(n); };
document.getElementById('sigma').addEventListener('input', drawBand); document.getElementById('rung').addEventListener('input', drawTemp);
window.addEventListener('resize', () => { drawHole(); drawBand(); drawTemp(); });
drawHole(); drawBand(); drawTemp(); tables();
</script>
</body>
</html>
"""


def main():
    css = open(os.path.join(ROOT, 'scripts', 'towerview.py')).read()
    css = css[css.index('<style>'):css.index('</style>') + len('</style>')]
    out = os.path.join(ROOT, 'dag', 'viewer', 'physics.html')
    open(out, 'w').write(HTML.replace('__CSS__', css).replace('__NAV__', PAGES_NAV))
    print(f"wrote dag/viewer/physics.html ({os.path.getsize(out) // 1024} KB)")


if __name__ == '__main__':
    main()
