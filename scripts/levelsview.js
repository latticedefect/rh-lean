// scripts/levelsview.js — the script of dag/viewer/levels.html (inlined by scripts/levelsview.py; D is the page's data blob).
// Everything drawn here is computed in the browser from a definition: pictures, not receipts and not statuses.
const cssv = v => getComputedStyle(document.documentElement).getPropertyValue(v).trim() || '#888';
const PHI = (1 + Math.sqrt(5)) / 2;
let DV = 2, PLAY = 0, SWAP = 0;

// ---------------------------------------------------------------- the slider
const sl = $('dsl');
function nearestStop(d){ let b = D.stops[0]; D.stops.forEach(s => { if (Math.abs(s[1] - d) < Math.abs(b[1] - d)) b = s; }); return b; }
$('stops').innerHTML = D.stops.map((s, i) => `<button type="button" data-i="${i}">${esc(s[0])}</button>`).join('');
$('stops').querySelectorAll('button').forEach(b => b.addEventListener('click', () => { stopPlay(); setD(D.stops[+b.dataset.i][1]); }));
sl.addEventListener('input', () => { stopPlay(); setD(+sl.value); });
function setD(d){ DV = Math.max(2, Math.min(36, d)); sl.value = DV; schedule(); }
let pending = false;
function schedule(){ if (pending) return; pending = true; requestAnimationFrame(() => { pending = false; renderAll(); }); }
function stopPlay(){ if (PLAY){ cancelAnimationFrame(PLAY); PLAY = 0; $('play').textContent = 'Play 2 → 36'; } }
$('play').addEventListener('click', () => { if (PLAY){ stopPlay(); return; } $('play').textContent = 'Stop'; const t0 = performance.now(), d0 = DV >= 35.9 ? 2 : DV;
  const step = now => { const u = Math.min(1, (now - t0) / (26000 * (36 - d0) / 34)); DV = d0 + (36 - d0) * (0.5 - 0.5 * Math.cos(Math.PI * u)); sl.value = DV; renderAll(true);
    if (u < 1) PLAY = requestAnimationFrame(step); else stopPlay(); }; PLAY = requestAnimationFrame(step); });

function dLabel(d){ const s = nearestStop(d); return Math.abs(s[1] - d) < 0.006 ? s[0] : d.toFixed(2); }
function renderNow(){
  const k = DV / 2, x = DV - 1, M = DV / 4, a = Math.sqrt(DV - 1) / 2, y = Math.log(DV - 1) / 2;
  $('dval').textContent = 'D = ' + dLabel(DV);
  const st = nearestStop(DV);
  $('stops').querySelectorAll('button').forEach((b, i) => b.classList.toggle('on', D.stops[i] === st && Math.abs(st[1] - DV) < 0.006));
  $('now').innerHTML = `weight <b>k = ${fmt(k, 4)}</b> · window level <b>x = D − 1 = ${fmt(x, 4)}</b> · photon pair at p = 2: <b>2^(±${fmt((DV - 2) / 4, 3)})</b>, ratio φ^(2m) with φ-exponent <b>m = ${fmt((DV - 2) * Math.log(2) / (4 * Math.log((1 + Math.sqrt(5)) / 2)), 4)}</b>
    · Kerr a/M = <b>${fmt(a / M, 4)}</b>, touch at imaginary angle <b>y = ½ log(D − 1) = ${fmt(y, 4)}</b> · centre line <b>Re s = D/4 = ${fmt(DV / 4, 4)}</b>`;
}

// ---------------------------------------------------------------- the level table
const LEVELS = [
  {D: 2, lat: 'Z² (D₂ = Construction A of [2,1,2])', code: 'RM(1,1) = F₂²', th: 'θ² ↔ 4 ζ(s) L(s, χ₄); r₂(n) = 4 Σ χ₄(d)', form: 'weight 1: no cusp form; pairs (1, χ₄(p)) on the circle', hodge: 'the copies merge (copies_merge_at_two)'},
  {D: 2 * Math.SQRT2, lat: 'Z^(2√2): θ^D with D not an integer', code: '—', th: 'no Euler product', form: '—', hodge: '—'},
  {D: 3, lat: 'Z³: shell 1 the octahedron, shell 2 the cuboctahedron = D₃ minimal vectors', code: '—', th: 'Epstein ζ of Z³, no Euler product', form: 'weight 3/2', hodge: 'the jitterbug’s two ends'},
  {D: 4, lat: 'Z⁴, D₄ (Construction A of [4,3,2])', code: 'RM(1,2) = [4,3,2]', th: '8 (1 − 4^(1−s)) ζ(s) ζ(s − 1); Jacobi', form: 'weight 2: elliptic curves (11.a, 37.a, 389.a, …)', hodge: 'Hodge index on E × E ⇔ |a_p| ≤ 2√p'},
  {D: 5, lat: 'Z⁵', code: '—', th: 'no Euler product', form: 'weight 5/2', hodge: '—'},
  {D: 6, lat: 'Z⁶, E₆ in its own dimension', code: '—', th: 'no Euler product for Z⁶ as a whole', form: 'weight 3', hodge: '—'},
  {D: 8, lat: 'E₈ from either sheet; the icosian ring', code: 'Hamming = ext QR mod 7 = RM(1,3), [8,4,4]', th: 'θ_E8 = E₄ = 1 + 240 Σ σ₃(n) qⁿ', form: 'weight 4: no cusp form', hodge: 'U ⊕ E₈(−1): signature (1, 9); both sheets E₈'},
  {D: 12, lat: 'Z¹², D₁₂', code: '—', th: '—', form: 'weight 6: no cusp form', hodge: '—'},
  {D: 16, lat: 'E₈ ⊕ E₈ and D₁₆⁺ (sheet A); odd lattice (sheet B)', code: 'e8 ⊕ e8 and d16⁺, [16,8,4], one weight enumerator', th: 'θ = E₈ = E₄² for both lattices', form: 'weight 8: no cusp form', hodge: 'the odd sheet is odd'},
  {D: 24, lat: 'Niemeier A₁²⁴ (sheet A) ↔ Leech (sheet B)', code: 'Golay = ext QR mod 23 = [I | J − A_ico], [24,12,8]', th: 'θ_Leech = E₁₂ − (65520/691) Δ', form: 'weight 12: Δ, τ(n)', hodge: 'the sheet swap: 48 roots ↔ none; the lock (4 | k)'},
  {D: 32, lat: 'even unimodular, 64 roots (sheet A); odd lattice (sheet B)', code: 'ext QR mod 31 and RM(2,5), [32,16,8]', th: 'E₁₆ + c·ΔE₄', form: 'weight 16: ΔE₄ (1.16.a.a)', hodge: 'the odd sheet is odd; the lock (4 | k)'},
  {D: 36, lat: 'no even unimodular lattice (36 ≢ 0 mod 8)', code: '—', th: 'E₁₈ + c·ΔE₆', form: 'weight 18: ΔE₆ (1.18.a.a), root number −1', hodge: 'sign −1: L(f, 9) = 0'},
];
$('lvtab').innerHTML = '<thead><tr><th>D</th><th>k = D/2</th><th>lattice</th><th>code</th><th>theta and L-function</th><th>forms at weight k</th><th>Hodge / swap</th><th>Kerr y = ½ log(D − 1)</th></tr></thead><tbody>' +
  LEVELS.map((r, i) => `<tr data-i="${i}"><td class="n">${dLabel(r.D)}</td><td class="n">${fmt(r.D / 2, 4)}</td><td>${esc(r.lat)}</td><td>${esc(r.code)}</td><td>${esc(r.th)}</td><td>${esc(r.form)}</td><td>${esc(r.hodge)}</td><td class="n">${(Math.log(r.D - 1) / 2).toFixed(4)}</td></tr>`).join('') + '</tbody>';
function renderTable(){ let bi = 0; LEVELS.forEach((r, i) => { if (Math.abs(r.D - DV) < Math.abs(LEVELS[bi].D - DV)) bi = i; });
  $('lvtab').querySelectorAll('tbody tr').forEach((tr, i) => tr.classList.toggle('cur', i === bi)); }

// ---------------------------------------------------------------- the proof: λ(n)
function renderProof(){
  const W = D.widen, x = DV - 1, nn = W.reduce((b, r) => Math.abs(r.n - x) < Math.abs(b.n - x) ? r : b, W[0]);
  plot($('c-lam'), {w: 560, h: 300, x: {min: 2, max: 40, label: 'window level n'}, y: {min: 1e-90, max: 1, log: true, label: 'λ(n)'},
    series: [{pts: W.map(r => [r.n, r.lam, `n = ${r.n}: λ = ${r.lam.toExponential(3)}, negative directions = ${r.nneg}`]), line: true, color: 'var(--accent)'}], aria: 'lambda of n'});
  const svg = $('c-lam').querySelector('svg');
  if (svg && x >= 2 && x <= 40){ const X = 58 + (x - 2) / 38 * (560 - 58 - 16); svg.insertAdjacentHTML('beforeend', `<line x1="${X}" x2="${X}" y1="14" y2="258" stroke="var(--live)" stroke-dasharray="5 4" stroke-width="1.5"/><text x="${X + 4}" y="26" class="hl-t" fill="var(--live)">x = ${fmt(x, 3)}</text>`);
    if (D.sealedTop){ const S = 58 + (Math.min(D.sealedTop, 40) - 2) / 38 * (560 - 58 - 16); svg.insertAdjacentHTML('afterbegin', `<rect x="58" y="14" width="${Math.max(0, S - 58)}" height="244" fill="var(--sealed-bg)" opacity=".8"/>`); } }
  const sealed = D.sealedTop && x <= D.sealedTop, inStep = x >= 3;
  $('proof-stats').innerHTML = [[fmt(x, 4), 'the window level x = D − 1'], [sealed ? 'sealed' : inStep ? 'open' : 'between', sealed ? 'photon-free positivity at this level is a sealed statement' : inStep ? 'this level is covered only by the open widen_core_ge_three (n ≥ 3)' : 'above the sealed range, below the step’s n ≥ 3'],
    [nn.lam.toExponential(2), `λ at the nearest measured level n = ${nn.n}`], [String(nn.nneg), 'negative directions of the full form there (the photon)']]
    .map(([b, s]) => `<div class="stat"><b class="${b === 'open' ? 'warn' : b === 'sealed' ? 'okc' : ''}">${esc(b)}</b><span>${esc(s)}</span></div>`).join('');
}

// ---------------------------------------------------------------- Λ_D by Gauss–Legendre on [1, 96]
function glNodes(n){ const x = [], w = []; for (let i = 1; i <= n; i++){ let z = Math.cos(Math.PI * (i - 0.25) / (n + 0.5)), dp = 1;
  for (let it = 0; it < 100; it++){ let p0 = 1, p1 = z; for (let k = 2; k <= n; k++){ const p2 = ((2 * k - 1) * z * p1 - (k - 1) * p0) / k; p0 = p1; p1 = p2; }
    dp = n * (z * p1 - p0) / (z * z - 1); const dz = p1 / dp; z -= dz; if (Math.abs(dz) < 1e-15) break; } x.push(z); w.push(2 / ((1 - z * z) * dp * dp)); } return [x, w]; }
const PANELS = [[1, 1.5], [1.5, 2], [2, 3], [3, 4], [4, 6], [6, 8], [8, 12], [12, 16], [16, 24], [24, 32], [32, 48], [48, 64], [64, 96]];
const NL = [], NWT = [], NT = [];
{ const [gx, gw] = glNodes(36); PANELS.forEach(([a, b]) => gx.forEach((z, i) => { const v = (b - a) / 2 * z + (a + b) / 2; let s = 0;
  for (let n = 1; n < 12; n++){ const e = Math.exp(-Math.PI * n * n * v); s += e; if (e < 1e-300) break; } NL.push(Math.log(v)); NWT.push((b - a) / 2 * gw[i]); NT.push(Math.log1p(2 * s)); })); }
const NN = NL.length;
function gOf(Dd){ const g = new Float64Array(NN); for (let i = 0; i < NN; i++) g[i] = NWT[i] * Math.expm1(Dd * NT[i]); return g; }
function lineF(Dd, g, t){ let acc = 0; const a = Dd / 4 - 1; for (let i = 0; i < NN; i++) acc += g[i] * Math.exp(a * NL[i]) * Math.cos(t * NL[i]); return 2 * acc - (Dd / 2) / ((Dd / 4) ** 2 + t * t); }
function lineZeros(Dd, T, dt){ const g = gOf(Dd), z = []; let tp = 0.02, fp = lineF(Dd, g, tp);
  for (let t = tp + dt; t <= T; t += dt){ const f = lineF(Dd, g, t); if (f === 0 || (f > 0) !== (fp > 0)){ let a = t - dt, b = t, fa = fp; for (let k = 0; k < 50; k++){ const m = (a + b) / 2, fm = lineF(Dd, g, m); if ((fm > 0) === (fa > 0)){ a = m; fa = fm; } else b = m; } z.push((a + b) / 2); } fp = f; } return z; }

// the centre-line map over (D, t): computed once
const TMAX = 16, LX = 340, LY = 320;
let LMAP = null;
function computeLineMap(){
  const C = new Float64Array(LY * NN), ts = []; for (let r = 0; r < LY; r++){ const t = 0.02 + r * (TMAX - 0.02) / (LY - 1); ts.push(t); for (let i = 0; i < NN; i++) C[r * NN + i] = Math.cos(t * NL[i]); }
  const cols = [];
  for (let c = 0; c < LX; c++){ const Dd = 2 + c * 34 / (LX - 1), g = gOf(Dd), a = Dd / 4 - 1, E = new Float64Array(NN); for (let i = 0; i < NN; i++) E[i] = g[i] * Math.exp(a * NL[i]);
    const F = new Float64Array(LY); for (let r = 0; r < LY; r++){ let s = 0; const o = r * NN; for (let i = 0; i < NN; i++) s += E[i] * C[o + i]; F[r] = 2 * s - (Dd / 2) / ((Dd / 4) ** 2 + ts[r] * ts[r]); }
    const z = []; for (let r = 1; r < LY; r++) if ((F[r] > 0) !== (F[r - 1] > 0)){ const u = F[r - 1] / (F[r - 1] - F[r]); z.push(ts[r - 1] + u * (ts[r] - ts[r - 1])); }
    cols.push({D: Dd, F, z}); }
  // where a pair joins or leaves the line: the count changes between neighbouring columns, not at the top edge
  const ev = [];
  for (let c = 1; c < LX; c++){ const A = cols[c - 1].z, B = cols[c].z; if (A.length === B.length) continue;
    const more = A.length > B.length ? A : B, less = A.length > B.length ? B : A, t = lostT(more, less);
    if (t > TMAX - 0.6) continue;   // a zero crossing the top edge t = 16 of the window
    ev.push({D: (cols[c - 1].D + cols[c].D) / 2, t, kind: t < 0.6 ? (more === A ? 'axis' : 'fromaxis') : more === A ? 'leave' : 'join'}); }
  // the sign picture, once, as an image (one pixel per (D, t) cell)
  const off = document.createElement('canvas'); off.width = LX; off.height = LY; const og = off.getContext('2d'), im = og.createImageData(LX, LY);
  const hex = h => { const c = h.replace('#', ''); const f = c.length === 3 ? c.split('').map(x => x + x).join('') : c; return [0, 2, 4].map(i => parseInt(f.slice(i, i + 2), 16) || 200); };
  const P1 = hex(cssv('--door-bg')), P2 = hex(cssv('--open-bg'));
  cols.forEach((c, ci) => { for (let r = 0; r < LY; r++){ const q = ((LY - 1 - r) * LX + ci) * 4, col = c.F[r] > 0 ? P1 : P2; im.data[q] = col[0]; im.data[q + 1] = col[1]; im.data[q + 2] = col[2]; im.data[q + 3] = 255; } });
  og.putImageData(im, 0, 0);
  LMAP = {cols, ts, ev, img: off};
}
function lostT(more, less){ // the height of the zeros that the smaller list lacks
  const used = new Array(more.length).fill(false); less.forEach(t => { let bi = -1, bd = 1e9; more.forEach((u, i) => { if (!used[i] && Math.abs(u - t) < bd){ bd = Math.abs(u - t); bi = i; } }); if (bi >= 0) used[bi] = true; });
  const rest = more.filter((u, i) => !used[i]); return rest.length ? rest.reduce((a, b) => a + b, 0) / rest.length : 0; }

function setupCanvas(cv, w, h){ const dpr = Math.min(2, window.devicePixelRatio || 1); cv.width = Math.round(w * dpr); cv.height = Math.round(h * dpr); const g = cv.getContext('2d'); g.setTransform(dpr, 0, 0, dpr, 0, 0); return g; }
function renderLine(){
  const cv = $('c-line'), Wd = 560, Hd = 360, m = {l: 44, r: 10, t: 10, b: 34}, g = setupCanvas(cv, Wd, Hd);
  const X = d => m.l + (d - 2) / 34 * (Wd - m.l - m.r), Y = t => Hd - m.b - t / TMAX * (Hd - m.t - m.b);
  g.fillStyle = cssv('--panel'); g.fillRect(0, 0, Wd, Hd);
  if (!LMAP){ g.fillStyle = cssv('--muted'); g.font = '13px sans-serif'; g.fillText('computing Λ_D on the centre line for 340 values of D…', m.l + 10, Hd / 2); return; }
  g.imageSmoothingEnabled = false; g.drawImage(LMAP.img, m.l, m.t, Wd - m.l - m.r, Hd - m.t - m.b);
  g.fillStyle = cssv('--ink'); LMAP.cols.forEach(c => c.z.forEach(t => g.fillRect(X(c.D) - 0.8, Y(t) - 0.8, 1.8, 1.8)));
  g.strokeStyle = cssv('--line'); g.lineWidth = 1; g.strokeRect(m.l, m.t, Wd - m.l - m.r, Hd - m.t - m.b);
  g.fillStyle = cssv('--muted'); g.font = '11px sans-serif'; g.textAlign = 'center';
  D.stops.forEach(s => { if (['2', '4', '8', '12', '16', '24', '32', '36'].includes(s[0])) g.fillText(s[0], X(s[1]), Hd - m.b + 13); g.fillRect(X(s[1]) - 0.5, Hd - m.b, 1, 4); });
  g.fillText('D', (m.l + Wd - m.r) / 2, Hd - 6); g.textAlign = 'right'; [0, 4, 8, 12, 16].forEach(t => g.fillText(String(t), m.l - 6, Y(t) + 4));
  g.save(); g.translate(12, (m.t + Hd - m.b) / 2); g.rotate(-Math.PI / 2); g.textAlign = 'center'; g.fillText('t on Re s = D/4', 0, 0); g.restore();
  g.fillStyle = cssv('--open'); LMAP.ev.forEach(e => { g.beginPath(); g.arc(X(e.D), Y(e.t), 4, 0, 2 * Math.PI); g.fill(); });
  g.strokeStyle = cssv('--live'); g.setLineDash([5, 4]); g.lineWidth = 1.5; g.beginPath(); g.moveTo(X(DV), m.t); g.lineTo(X(DV), Hd - m.b); g.stroke(); g.setLineDash([]);
  const here = LMAP.cols[Math.round((DV - 2) / 34 * (LX - 1))];
  $('cap-line').innerHTML = `blue: Λ_D(D/4 + it) &gt; 0, orange: &lt; 0; ${here.z.length} zeros with t ≤ 16 at D = ${dLabel(DV)}${here.z.length ? ': ' + here.z.map(t => t.toFixed(3)).join(', ') : ''}`;
  const word = {leave: 'a pair leaves the line', join: 'a pair joins the line', axis: 'a zero reaches t = 0 and leaves along the real axis', fromaxis: 'a zero comes in from the real axis'};
  const evs = LMAP.ev.map(e => `D ≈ ${e.D.toFixed(2)} (t ≈ ${e.t.toFixed(2)}: ${word[e.kind]})`);
  $('zero-note').innerHTML = `Computed on this page: the zeros on the centre line move continuously with D. The count changes only where two of them meet: on the line, where they leave it as a mirror pair s, D/2 − s̄ (or come back), or at t = 0, where a zero and its conjugate meet and go onto the real axis. Those places: ${evs.length ? evs.join('; ') : 'none in the window'} (orange dots; zeros crossing the top edge t = 16 are not counted; the map is sampled every ΔD = 0.1, so a pair that leaves and returns within one step is not seen). After a zero reaches t = 0, Λ_D has real zeros in the strip, placed symmetrically about the centre, and they move out towards the edges s = 0 and D/2. Real zeros inside the strip, computed: ${[10, 16, 24].map(d => `D = ${d}: ${realZeros(d).map(s => s.toFixed(2)).join(' and ') || 'none'}`).join('; ')}. ` + D2CHECK;
}
let D2CHECK = '';
function lamReal(Dd, g, s){ let re = 0; for (let i = 0; i < NN; i++) re += g[i] * (Math.exp((s - 1) * NL[i]) + Math.exp((Dd / 2 - s - 1) * NL[i])); return re - 1 / s - 1 / (Dd / 2 - s); }
function realZeros(Dd){ const g = gOf(Dd), z = [], h = Dd / 2; let s = 0.005, p = lamReal(Dd, g, s);
  for (s = 0.015; s < h - 0.004; s += 0.01){ const f = lamReal(Dd, g, s); if ((f > 0) !== (p > 0)){ let a = s - 0.01, b = s, fa = p; for (let k = 0; k < 40; k++){ const m = (a + b) / 2, fm = lamReal(Dd, g, m); if ((fm > 0) === (fa > 0)){ a = m; fa = fm; } else b = m; } z.push((a + b) / 2); } p = f; } return z; }
function d2check(){ const z = lineZeros(2, 15, 0.05), ref = D.chi4.filter(t => t < 15).concat(D.zeta.filter(t => t < 15)).sort((a, b) => a - b);
  D2CHECK = `Check at D = 2 against LMFDB (zeros of L(s, χ₄) and ζ with t &lt; 15): computed ${z.map(t => t.toFixed(4)).join(', ')}; LMFDB ${ref.map(t => t.toFixed(4)).join(', ')}.`; }

// the strip at the current D, domain coloured
const SX = 170, SY = 220;
let SC = null;
function stripTrig(){ if (SC) return; const C = new Float64Array(SY * NN), S = new Float64Array(SY * NN), ts = [];
  for (let r = 0; r < SY; r++){ const t = 0.03 + r * (TMAX - 0.03) / (SY - 1); ts.push(t); for (let i = 0; i < NN; i++){ C[r * NN + i] = Math.cos(t * NL[i]); S[r * NN + i] = Math.sin(t * NL[i]); } } SC = {C, S, ts}; }
function hsl2rgb(h, s, l){ const a = s * Math.min(l, 1 - l), f = n => { const k = (n + h * 12) % 12; return l - a * Math.max(-1, Math.min(k - 3, 9 - k, 1)); }; return [f(0) * 255, f(8) * 255, f(4) * 255]; }
function renderStrip(fast){
  stripTrig();
  const cv = $('c-strip'), Wd = 560, Hd = 360, m = {l: 44, r: 10, t: 10, b: 34}, g = setupCanvas(cv, Wd, Hd);
  const s0 = -1, s1 = DV / 2 + 1, X = s => m.l + (s - s0) / (s1 - s0) * (Wd - m.l - m.r), Y = t => Hd - m.b - t / TMAX * (Hd - m.t - m.b);
  const nx = fast ? 70 : SX, ny = fast ? 90 : SY, step = fast ? Math.round(SY / ny) : 1, G = gOf(DV);
  const img = g.createImageData(nx, Math.ceil(SY / step)), E1 = new Float64Array(NN), E2 = new Float64Array(NN);
  for (let c = 0; c < nx; c++){ const sr = s0 + (c + 0.5) / nx * (s1 - s0); for (let i = 0; i < NN; i++){ E1[i] = G[i] * Math.exp((sr - 1) * NL[i]); E2[i] = G[i] * Math.exp((DV / 2 - sr - 1) * NL[i]); }
    for (let rr = 0, row = 0; rr < SY; rr += step, row++){ const o = rr * NN, si = SC.ts[rr]; let re = 0, im = 0;
      for (let i = 0; i < NN; i++){ re += (E1[i] + E2[i]) * SC.C[o + i]; im += (E1[i] - E2[i]) * SC.S[o + i]; }
      const d1 = sr * sr + si * si; re -= sr / d1; im += si / d1; const ur = DV / 2 - sr, d2 = ur * ur + si * si; re -= ur / d2; im -= si / d2;
      const ph = (Math.atan2(im, re) / (2 * Math.PI) + 1) % 1, mag = Math.log2(Math.hypot(re, im) + 1e-300), l = 0.42 + 0.16 * (mag - Math.floor(mag));
      const [R, Gc, B] = hsl2rgb(ph, 0.75, l), p = ((Math.ceil(SY / step) - 1 - row) * nx + c) * 4; img.data[p] = R; img.data[p + 1] = Gc; img.data[p + 2] = B; img.data[p + 3] = 255; } }
  const off = document.createElement('canvas'); off.width = nx; off.height = Math.ceil(SY / step); off.getContext('2d').putImageData(img, 0, 0);
  g.fillStyle = cssv('--panel'); g.fillRect(0, 0, Wd, Hd); g.imageSmoothingEnabled = true;
  const u = SWAP; // the swap: the picture turned over about the centre line, s ↦ D/2 − s
  g.save(); const cx = X(DV / 4); g.translate(cx, 0); g.scale(1 - 2 * u, 1); g.translate(-cx, 0); g.drawImage(off, m.l, m.t, Wd - m.l - m.r, Hd - m.t - m.b); g.restore();
  const line = (s, col, dash) => { g.strokeStyle = col; g.setLineDash(dash || []); g.lineWidth = 1.4; g.beginPath(); g.moveTo(X(s), m.t); g.lineTo(X(s), Hd - m.b); g.stroke(); g.setLineDash([]); };
  line(DV / 4, cssv('--ink')); line(0.5, cssv('--accent'), [5, 4]); line(DV / 2 - 0.5, cssv('--accent'), [5, 4]); line(0, cssv('--muted'), [2, 3]); line(DV / 2, cssv('--muted'), [2, 3]);
  // ζ's zeros are zeros of Λ_D on the copy lines only where Λ_D factors through ζ: D = 4 (8(1 − 4^(1−s)) ζ(s) ζ(s − 1)), D = 8
  // (16(1 − 2^(1−s) + 2^(4−2s)) ζ(s) ζ(s − 3)) and, on Re s = ½, D = 2 (4 ζ(s) L(s, χ₄)); elsewhere the rings are dashed: positions only
  const onZ = [2, 4, 8].some(d => Math.abs(DV - d) < 0.03);
  const ring = (s, t, col) => { g.strokeStyle = col; g.lineWidth = 2; g.setLineDash(onZ ? [] : [3, 3]); g.globalAlpha = onZ ? 1 : 0.6; g.beginPath(); g.arc(X(s), Y(t), 6, 0, 2 * Math.PI); g.stroke(); g.setLineDash([]); g.globalAlpha = 1; };
  D.zeta.filter(t => t < TMAX).forEach(t => { const a = 0.5 + u * (DV / 2 - 1), b = DV / 2 - 0.5 - u * (DV / 2 - 1); ring(a, t, cssv('--accent')); ring(b, t, cssv('--accent')); });
  if (Math.abs(DV - 2) < 0.03) D.chi4.filter(t => t < TMAX).forEach(t => ring(0.5, t, cssv('--live')));
  g.strokeStyle = cssv('--line'); g.strokeRect(m.l, m.t, Wd - m.l - m.r, Hd - m.t - m.b);
  g.fillStyle = cssv('--muted'); g.font = '11px sans-serif'; g.textAlign = 'center';
  ticks(s0, s1, 6).forEach(s => g.fillText(String(s), X(s), Hd - m.b + 13)); g.fillText('Re s  (Lean’s w = 2s)', (m.l + Wd - m.r) / 2, Hd - 6);
  g.textAlign = 'right'; [0, 4, 8, 12, 16].forEach(t => g.fillText(String(t), m.l - 6, Y(t) + 4));
  $('cap-strip').innerHTML = `D = ${dLabel(DV)}: strip 0 ≤ Re s ≤ D/2 = ${fmt(DV / 2, 4)} (dotted), centre ${fmt(DV / 4, 4)}, copy lines ½ and ${fmt(DV / 2 - 0.5, 4)}${Math.abs(DV - 2) < 0.03 ? '; at D = 2 the copy lines and the centre are one line, and L(s, χ₄)’s zeros are ringed' : ''}${Math.abs(DV - 4) < 0.03 ? '; Λ₄ = 8(1 − 4^(1−s)) ζ(s) ζ(s − 1) up to its Γ-factor: ζ’s zeros are zeros on both copy lines, and the zeros on the centre line are those of 1 − 4^(1−s), at 1 + 2πik/log 4' : Math.abs(DV - 8) < 0.03 ? '; Λ₈ = 16(1 − 2^(1−s) + 2^(4−2s)) ζ(s) ζ(s − 3) up to its Γ-factor: ζ’s zeros are zeros on both copy lines, and the zeros on the centre line are those of the factor at 2' : Math.abs(DV - 2) < 0.03 ? '' : '; at this D, Λ_D does not factor through ζ, and ζ’s zeros are not in general its zeros (at D = 36, |Λ_D| ≈ 6·10⁴ at the first one): the dashed rings only mark where they would be copied'}${fast ? ' (coarse while playing)' : `; real zeros in the strip: ${realZeros(DV).map(s => s.toFixed(3)).join(', ') || 'none'}`}`;
}
$('swapb').addEventListener('click', () => { const t0 = performance.now(), from = SWAP, to = SWAP > 0.5 ? 0 : 1;
  const st = now => { const u = Math.min(1, (now - t0) / 1400); SWAP = from + (to - from) * (0.5 - 0.5 * Math.cos(Math.PI * u)); renderStrip(true); if (u < 1) requestAnimationFrame(st); else { SWAP = to; renderStrip(false); } }; requestAnimationFrame(st); });

// ---------------------------------------------------------------- Satake pairs
const SP = [2, 3, 5, 7, 11, 13];
let HCUR = '11.a';
function cuspAt(d){ // the cusp form shown at this D, if D is at one of its weights
  if (Math.abs(d - 4) < 0.12){ const c = D.curves[HCUR]; return {k: 2, name: `elliptic curve ${HCUR} (${c.label})`, ap: c.ap, root: c.root, ord: c.rank}; }
  for (const k of [12, 16, 18, 20, 22]) if (Math.abs(d - 2 * k) < 0.12){ const f = D.forms[k]; return {k, name: f.label + (k === 12 ? ' = Δ' : k === 16 ? ' = ΔE₄' : k === 18 ? ' = ΔE₆' : ''), ap: f.ap, root: f.root, ord: f.ord}; }
  return null; }
function renderSat(){
  const cv = $('c-sat'), Wd = 520, Hd = 420, g = setupCanvas(cv, Wd, Hd), cx = Wd / 2, cy = Hd / 2, R = 120;
  g.fillStyle = cssv('--panel'); g.fillRect(0, 0, Wd, Hd);
  g.strokeStyle = cssv('--line'); g.lineWidth = 1; g.beginPath(); g.moveTo(20, cy); g.lineTo(Wd - 20, cy); g.moveTo(cx, 20); g.lineTo(cx, Hd - 20); g.stroke();
  g.strokeStyle = cssv('--ink'); g.lineWidth = 1.6; g.beginPath(); g.arc(cx, cy, R, 0, 2 * Math.PI); g.stroke();
  const disp = rho => rho >= 1 ? R * (1 + 0.16 * Math.log(rho)) : R / (1 + 0.16 * Math.log(1 / rho));
  const e = (DV - 2) / 4;
  g.font = '11px sans-serif'; g.textAlign = 'center';
  SP.forEach((p, j) => { const rho = Math.pow(p, e), r1 = Math.min(disp(rho), Wd / 2 - 18), r2 = disp(1 / rho);
    g.fillStyle = cssv('--open'); [r1, r2].forEach((r, q) => { g.beginPath(); g.arc(cx + r, cy, 4.2, 0, 2 * Math.PI); g.fill(); });
    g.fillStyle = cssv('--muted'); g.fillText(String(p), cx + r1, cy - 8 - 11 * (j % 3)); });
  if (Math.abs(DV - 2) < 0.12) SP.forEach(p => { if (p === 2) return; const chi = p % 4 === 1 ? 1 : -1; g.fillStyle = cssv('--accent'); [[1, 0], [chi, 0]].forEach(([x]) => { g.beginPath(); g.arc(cx + R * x, cy, 3.4, 0, 2 * Math.PI); g.fill(); }); });
  const cf = cuspAt(DV); let rows = '';
  if (cf){ SP.forEach(p => { const a = cf.ap[p]; if (a === undefined) return; const c = a / (2 * Math.pow(p, (cf.k - 1) / 2)), th = Math.acos(Math.max(-1, Math.min(1, c)));
      g.fillStyle = cssv('--accent'); [th, -th].forEach(t => { g.beginPath(); g.arc(cx + R * Math.cos(t), cy - R * Math.sin(t), 4, 0, 2 * Math.PI); g.fill(); });
      g.fillStyle = cssv('--muted'); g.fillText(String(p), cx + (R + 14) * Math.cos(th), cy - (R + 14) * Math.sin(th) + 4);
      rows += `<tr><td class="n">${p}</td><td class="n">${a}</td><td class="n">${c.toFixed(4)}</td><td class="n">${(th * 180 / Math.PI).toFixed(2)}°</td></tr>`; }); }
  $('cap-sat').innerHTML = `D = ${dLabel(DV)}, k = ${fmt(DV / 2, 4)}: the photon pair is p^(±${fmt(e, 3)})${Math.abs(DV - 2) < 0.12 ? ': on the circle. At D = 2 the theta function’s pairs are (1, χ₄(p))' : ', off the circle'}.${cf ? ' Shown: ' + esc(cf.name) + '.' : ' No cusp form at this weight on the slider (level 1 forms at k = 12, 16, 18, …; curves at k = 2).'}`;
  const sgn = cf ? (cf.k % 4 === 0 ? '+1' : cf.k % 2 === 0 ? '−1' : '') : '';
  $('sat-facts').innerHTML = cf ? `<div class="kv"><span>form</span><b>${esc(cf.name)}</b><span>weight k</span><b>${cf.k}</b>
      <span>sign of the functional equation</span><b>${cf.k === 2 ? (cf.root === -1 ? '−1' : '+1') + ' (LMFDB)' : 'i^k = ' + sgn}</b><span>order of vanishing at the centre (LMFDB)</span><b>${cf.ord}</b>
      <span>4 | k (LeechLock’s lock)</span><b>${cf.k % 4 === 0 ? 'yes' : 'no'}</b></div>
      <div class="tbl"><table class="lv"><thead><tr><th>p</th><th>a_p (computed, = LMFDB)</th><th>cos θ_p</th><th>θ_p</th></tr></thead><tbody>${rows}</tbody></table></div>
      <p class="note">|cos θ_p| ≤ 1 at every p shown: the pair is on the circle. The photon’s pair is never on it for D &gt; 2.</p>`
    : `<p class="note">Move to D = 4 (curves), 24, 32 or 36 to see a cusp form’s pairs. The photon pair moves with D everywhere: at p = 2 its radius is 2^(${fmt(e, 3)}) = ${fmt(Math.pow(2, e), 4)}.</p>`;
}

// ---------------------------------------------------------------- RH for curves as a Hodge index
const hcur = $('hcur'); hcur.innerHTML = Object.keys(D.curves).map(k => `<option value="${k}">${k} (${D.curves[k].label}${D.curves[k].cm ? ', CM' : ''}, rank ${D.curves[k].rank})</option>`).join('');
hcur.addEventListener('change', () => { HCUR = hcur.value; renderHodge(); renderSat(); });
$('hp').addEventListener('input', renderHodge);
function jacobi(A){ const n = A.length, a = A.map(r => r.slice()); for (let sweep = 0; sweep < 100; sweep++){ let off = 0; for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) off += a[i][j] * a[i][j]; if (off < 1e-22) break;
  for (let p = 0; p < n; p++) for (let q = p + 1; q < n; q++){ if (Math.abs(a[p][q]) < 1e-300) continue; const th = (a[q][q] - a[p][p]) / (2 * a[p][q]), t = Math.sign(th || 1) / (Math.abs(th) + Math.sqrt(th * th + 1)), c = 1 / Math.sqrt(t * t + 1), s = t * c;
    for (let k = 0; k < n; k++){ const akp = a[k][p], akq = a[k][q]; a[k][p] = c * akp - s * akq; a[k][q] = s * akp + c * akq; } for (let k = 0; k < n; k++){ const apk = a[p][k], aqk = a[q][k]; a[p][k] = c * apk - s * aqk; a[q][k] = s * apk + c * aqk; } } }
  return a.map((r, i) => r[i]).sort((x, y) => y - x); }
function renderHodge(){
  const c = D.curves[HCUR], ps = Object.keys(c.ap).map(Number).sort((a, b) => a - b), hp = $('hp'); hp.max = ps.length - 1; const p = ps[Math.min(+hp.value, ps.length - 1)], a = c.ap[p], N = p + 1 - a;
  $('hpv').textContent = `${p} (a_p = ${a}, #E(F_p) = ${N})`;
  const G = [[0, 1, 1, p], [1, 0, 1, 1], [1, 1, 0, N], [p, 1, N, 0]], nm = ['F₁', 'F₂', 'Δ', 'Γ'];
  $('h-gram').innerHTML = `<table class="mat"><tr><td></td>${nm.map(x => `<td>${x}</td>`).join('')}</tr>${G.map((r, i) => `<tr><td>${nm[i]}</td>${r.map(v => `<td>${v}</td>`).join('')}</tr>`).join('')}</table>
    <div class="kv" style="margin-top:8px"><span>photon-free block</span><b>[[−2, ${-a}], [${-a}, ${-2 * p}]]</b><span>its determinant 4p − a_p²</span><b class="${4 * p - a * a > 0 ? 'okc' : 'warn'}">${4 * p - a * a}</b></div>`;
  const ev = jacobi(G); $('h-eig').innerHTML = `eigenvalues ${ev.map(v => v.toFixed(3)).join(', ')}: ${ev.filter(v => v > 1e-9).length} positive, ${ev.filter(v => v < -1e-9).length} negative. Signature (1, 3): one photon.`;
  plot($('c-hasse'), {w: 380, h: 260, x: {min: 0, max: 200, label: 'p'}, y: {min: -1.1, max: 1.1, label: 'a_p / 2√p'}, hlines: [{y: 1, label: '+1', color: 'var(--open)'}, {y: -1, label: '−1', color: 'var(--open)'}],
    series: [{pts: ps.map(q => [q, c.ap[q] / (2 * Math.sqrt(q)), `p = ${q}: a_p = ${c.ap[q]}`]), color: 'var(--accent)', r: 2.6}, {pts: [[p, a / (2 * Math.sqrt(p))]], color: 'var(--live)', r: 5}]});
  // Klein and Bolza: Lean's counts beside a count made here
  const klein = q => { const F = (x, y, z) => ((x * x % q * x % q * y + y * y % q * y % q * z + z * z % q * z % q * x) % q); let n = 0; for (let x = 0; x < q; x++) for (let y = 0; y < q; y++) if (F(1, x, y) === 0) n++; for (let z = 0; z < q; z++) if (F(0, 1, z) === 0) n++; if (F(0, 0, 1) === 0) n++; return n; };
  const bolza = q => { let n = 1; for (let x = 0; x < q; x++){ const r = ((((x * x % q) * (x * x % q)) % q * x - x) % q + q) % q; for (let y = 0; y < q; y++) if (y * y % q === r) n++; } return n; };
  const row = (nm, g, L, f) => Object.entries(L).map(([q, v]) => { q = +q; const here = f(q), mg = 2 * g * Math.sqrt(q) - Math.abs(here - q - 1); return `<tr><td>${nm}</td><td class="n">${q}</td><td class="n">${v}</td><td class="n">${here}${here === v ? '' : ' ≠'}</td><td class="n ${mg >= 0 ? 'okc' : 'warn'}">${mg.toFixed(2)}</td></tr>`; }).join('');
  $('h-kb').innerHTML = `<div class="tbl" style="margin:0;max-height:300px;overflow:auto"><table class="lv"><thead><tr><th>curve</th><th>p</th><th>Lean N_p</th><th>counted here</th><th>margin</th></tr></thead><tbody>${row('Klein, g = 3', 3, D.klein, klein)}${row('Bolza, g = 2', 2, D.bolza, bolza)}</tbody></table></div>`;
}

// ---------------------------------------------------------------- codes
function pc(x){ x = x - ((x >>> 1) & 0x55555555); x = (x & 0x33333333) + ((x >>> 2) & 0x33333333); return (((x + (x >>> 4)) & 0x0F0F0F0F) * 0x01010101) >>> 24; }
function rm1(m){ const n = 1 << m, rows = []; let one = 0; for (let u = 0; u < n; u++) one |= (1 << u); rows.push(one >>> 0); for (let j = 0; j < m; j++){ let r = 0; for (let u = 0; u < n; u++) if ((u >> j) & 1) r |= (1 << u); rows.push(r >>> 0); } return {n, rows}; }
function icoPoints(x, y){ const P = []; [[1, 1], [1, -1], [-1, 1], [-1, -1]].forEach(([s1, s2]) => { P.push([0, s1 * x, s2 * y], [s2 * y, 0, s1 * x], [s1 * x, s2 * y, 0]); }); return P; }
function adjOf(P, thr2){ const n = P.length, A = Array.from({length: n}, () => new Array(n).fill(0)); for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++){ const d = P[i].reduce((s, v, k) => s + (v - P[j][k]) ** 2, 0); if (d <= thr2 * (1 + 1e-9)) A[i][j] = A[j][i] = 1; } return A; }
function genIB(A){ const rows = []; for (let i = 0; i < 12; i++){ let r = 1 << i; for (let j = 0; j < 12; j++) if (i === j || !A[i][j]) r |= (1 << (12 + j)); rows.push(r >>> 0); } return {n: 24, rows}; }
function enumerate(code){ const k = code.rows.length, we = new Array(code.n + 1).fill(0); let w = 0; we[0]++;
  for (let i = 1; i < (1 << k); i++){ const b = 31 - Math.clz32(i & -i); w = (w ^ code.rows[b]) >>> 0; we[pc(w)]++; } return we; }
function weStr(we){ return we.map((c, i) => c ? (i === 0 ? '1' : `${c}y^${i}`) : null).filter(Boolean).join(' + '); }
const ICO = icoPoints(1 / Math.SQRT2, PHI / Math.SQRT2), ICOA = adjOf(ICO, 2), GOLAY = genIB(ICOA);
const CODES = [1, 2, 3, 4, 5].map(m => ({D: 1 << m, name: `RM(1,${m})`, c: rm1(m)}));
CODES.forEach(x => { x.we = enumerate(x.c); x.d = x.we.findIndex((v, i) => i > 0 && v > 0); x.k = x.c.rows.length; x.ones = x.we[x.c.n] === 1; });
$('codetab').innerHTML = '<thead><tr><th>D = 2^m</th><th>code</th><th>[n, k, d]</th><th>weight enumerator</th></tr></thead><tbody>' +
  CODES.map((x, i) => `<tr data-i="${i}"><td class="n">${x.D}</td><td>${esc(x.name)}</td><td class="n">[${x.c.n}, ${x.k}, ${x.d}]</td><td class="mono" style="font-size:11.5px">${esc(weStr(x.we))}</td></tr>`).join('') + '</tbody>';

// the record's self-dual codes at D = 8, 16, 24, 32 and their two sheets (a port of hamming_hodge/scratch/two_sheets.py)
function rankF2(rows){ const B = []; rows.forEach(r0 => { let r = r0 >>> 0; B.forEach(b => { const x = (r ^ b) >>> 0; if (x < r) r = x; }); if (r) B.push(r); }); return B; }
function spanF2(B){ let W = [0]; B.forEach(b => { W = W.concat(W.map(w => (w ^ b) >>> 0)); }); return W; }
function enumW(W, n){ const A = new Array(n + 1).fill(0); W.forEach(w => A[pc(w)]++); return A; }
function vecB(bits){ let v = 0; bits.forEach((b, i) => { if (b) v = (v | (1 << i)) >>> 0; }); return v >>> 0; }
function qrExt(p){ const Q = new Set(); for (let x = 1; x < p; x++) Q.add(x * x % p); const N = new Set(); for (let x = 1; x < p; x++) if (!Q.has(x)) N.add(x); let best = null;
  [Q, N].forEach(S => [false, true].forEach(w0 => { const gen = Array.from({length: p}, (_, i) => (S.has(i) || (w0 && i === 0)) ? 1 : 0);
    const rows = Array.from({length: p}, (_, s) => vecB(gen.slice(p - s).concat(gen.slice(0, p - s)))); const B = rankF2(rows); if (B.length !== (p + 1) / 2) return;
    const ext = B.map(b => (b | ((pc(b) & 1) << p)) >>> 0), W = spanF2(rankF2(ext)), d = Math.min(...W.filter(w => w).map(pc)); if (!best || d > best.d) best = {d, W}; })); return best.W; }
function frickeOk(W, p){ const img = x => x === p ? 0 : x === 0 ? p : ((p - modInv(x, p)) % p); const S = new Set(W);
  return W.every(w => { let v = 0; for (let x = 0; x <= p; x++) if ((w >>> x) & 1) v = (v | (1 << img(x))) >>> 0; return S.has(v >>> 0); }); }
function modInv(a, p){ for (let b = 1; b < p; b++) if (a * b % p === 1) return b; return 0; }
function rmW(r, m){ const pts = []; for (let i = 0; i < (1 << m); i++){ const pt = []; for (let j = m - 1; j >= 0; j--) pt.push((i >> j) & 1); pts.push(pt); }
  const rows = [], comb = (k, start, S) => { if (S.length === k){ rows.push(vecB(pts.map(pt => S.every(i => pt[i]) ? 1 : 0))); return; } for (let i = start; i < m; i++) comb(k, i + 1, S.concat([i])); };
  for (let k = 0; k <= r; k++) comb(k, 0, []); return spanF2(rankF2(rows)); }
function d16p(){ const rows = []; for (let i = 0; i < 7; i++) rows.push(vecB(Array.from({length: 16}, (_, j) => [2 * i, 2 * i + 1, 2 * i + 2, 2 * i + 3].includes(j) ? 1 : 0))); rows.push(vecB(Array.from({length: 16}, (_, j) => j % 2))); return spanF2(rankF2(rows)); }
function pmul(P, R, NM, M){ const o = Array.from({length: NM + 1}, () => new Array(M).fill(0)); for (let a = 0; a <= NM; a++) for (let s = 0; s < M; s++) if (P[a][s]) for (let b = 0; b <= NM - a; b++) for (let t = 0; t < M; t++) if (R[b][t]) o[a + b][(s + t) % M] += P[a][s] * R[b][t]; return o; }
function ppow(P, k, NM, M){ let o = Array.from({length: NM + 1}, () => new Array(M).fill(0)); o[0][0] = 1; for (let i = 0; i < k; i++) o = pmul(o, P, NM, M); return o; }
function cpoly(vals, NM, M){ const P = Array.from({length: NM + 1}, () => new Array(M).fill(0)); vals.forEach(v => { if (v * v <= NM) P[v * v][((v % M) + M) % M] += 1; }); return P; }
function thetaS(A, n, sheet){ let NM, M, sc, on, off, tg; const rng = (a, b) => Array.from({length: b - a + 1}, (_, i) => a + i);
  if (sheet !== 'B'){ NM = 10; M = 4; sc = 2; on = cpoly(rng(-3, 3).filter(v => v % 2), NM, M); off = cpoly(rng(-3, 3).filter(v => v % 2 === 0), NM, M); tg = sheet === '0' ? 0 : 2; }
  else { NM = 40; M = 8; sc = 8; on = cpoly(rng(-7, 7).filter(v => ((v % 4) + 4) % 4 === 3), NM, M); off = cpoly(rng(-7, 7).filter(v => ((v % 4) + 4) % 4 === 1), NM, M); tg = 4; }
  const tot = new Array(NM + 1).fill(0); A.forEach((cnt, w) => { if (!cnt) return; const P = pmul(ppow(on, w, NM, M), ppow(off, n - w, NM, M), NM, M); for (let a = 0; a <= NM; a++) tot[a] += cnt * P[a][tg]; });
  const out = {}; for (let a = 1; a <= NM; a++) if (tot[a]) out[String(a / sc)] = tot[a]; return out; }
function addT(x, y){ const o = Object.assign({}, x); Object.entries(y).forEach(([k, v]) => { o[k] = (o[k] || 0) + v; }); return o; }
function tStr(t){ return Object.keys(t).sort((a, b) => +a - +b).map(k => `${k}: ${t[k]}`).join(', ') || 'none'; }
const SHEETS = [];
setTimeout(() => {
  const h = rmW(1, 3), e8e8 = []; h.forEach(a => h.forEach(b => e8e8.push((a | (b << 8)) >>> 0)));
  [['QR(7) ext', 8, 8, qrExt(7), 7, 'Hamming = RM(1,3)'], ['e8+e8', 16, 16, e8e8, 0, 'e8 ⊕ e8'], ['d16+', 16, 16, d16p(), 0, 'd16⁺'], ['QR(23) ext', 24, 24, qrExt(23), 23, 'Golay'], ['QR(31) ext', 32, 32, qrExt(31), 31, '= RM(2,5) in weights'], ['RM(2,5)', 32, 32, rmW(2, 5), 0, 'RM(2,5)']]
    .forEach(([name, Dd, n, W, p, alias]) => { const A = enumW(W, n), t0 = thetaS(A, n, '0'), uA = addT(t0, thetaS(A, n, 'A')), uB = addT(t0, thetaS(A, n, 'B'));
      const rec = D.twoSheets.sheets[name], recW = D.twoSheets.codes[name];
      const same = (x, y) => y && Object.keys(y).length === Object.keys(x).length && Object.entries(y).every(([k, v]) => x[String(+k)] === v);
      const wobj = {}; A.forEach((c, i) => { if (c) wobj[i] = c; });
      SHEETS.push({name, D: Dd, n, k: Math.log2(W.length), d: A.findIndex((v, i) => i > 0 && v > 0), A, alias, fr: p ? frickeOk(W, p) : null, t0, uA, uB,
        ok: rec && same(t0, rec['0']) && same(uA, rec.A) && same(uB, rec.B) && same(wobj, recW), odd: Object.keys(uB).some(k => +k % 2 === 1 || +k % 1 !== 0), roots: [uA['2'] || 0, uB['2'] || 0]}); });
  $('sheettab').innerHTML = '<thead><tr><th>D</th><th>code</th><th>[n, k, d]</th><th>weight enumerator</th><th>x ↦ −1/x keeps it</th><th>L₀ ∪ A (Construction A): theta by norm</th><th>L₀ ∪ B (odd sheet): theta by norm</th><th>= two_sheets.out</th></tr></thead><tbody>' +
    SHEETS.map(s => `<tr data-d="${s.D}"><td class="n">${s.D}</td><td>${esc(s.name)} <span style="color:var(--muted)">${esc(s.alias)}</span></td><td class="n">[${s.n}, ${s.k}, ${s.d}]</td><td class="mono" style="font-size:11px">${esc(weStr(s.A))}</td><td>${s.fr === null ? '—' : s.fr ? 'yes' : 'no'}</td>
      <td class="mono" style="font-size:11px">${esc(tStr(s.uA))}<br><span style="color:var(--muted)">${s.roots[0]} roots</span></td><td class="mono" style="font-size:11px">${esc(tStr(s.uB))}<br><span style="color:var(--muted)">${s.odd ? 'odd lattice' : s.roots[1] + ' roots'}</span></td><td class="${s.ok ? 'okc' : 'warn'}">${s.ok ? 'yes' : 'no'}</td></tr>`).join('') + '</tbody>';
  const G = SHEETS.find(s => s.name === 'QR(23) ext'), jw = enumerate(GOLAY);
  $('sheet-note').innerHTML = `Computed on this page and compared with the record's <span class="mono">${esc(D.twoSheets.path)}</span>: ${SHEETS.every(s => s.ok) ? 'every code and every sheet agrees' : 'a row differs (marked)'}. At D = 24: Construction A has ${G.roots[0]} roots (the Niemeier lattice A₁²⁴), the odd sheet has ${G.roots[1]} roots and ${G.uB['4']} vectors of norm 4 (Leech). The icosahedron’s [I | J − A] below has the weight enumerator ${jw.join() === G.A.join() ? 'of this Golay code' : 'of a different code'}. The record's Lean for Golay → Leech is thesis intake (<span class="mono">intake/raw/thesis_rh/lean_rh_final/ClassicalRH/Confluence/GolayLeechChain.lean</span>), not on the statement map.`;
  renderCodes();
}, 60);
function renderCodes(){ let bi = 0; CODES.forEach((x, i) => { if (Math.abs(x.D - DV) < Math.abs(CODES[bi].D - DV)) bi = i; });
  $('codetab').querySelectorAll('tbody tr').forEach((tr, i) => tr.classList.toggle('cur', i === bi));
  let sd = 0; [8, 16, 24, 32].forEach(d => { if (Math.abs(d - DV) < Math.abs(sd - DV)) sd = d; }); $('sheettab').querySelectorAll('tbody tr').forEach(tr => tr.classList.toggle('cur', +tr.dataset.d === sd));
  const x = CODES[bi], n = x.c.n; $('bits').style.gridTemplateColumns = `repeat(${n}, 1fr)`; $('bits').style.maxWidth = `${n * 15}px`;
  $('bits').innerHTML = x.c.rows.map(r => Array.from({length: n}, (_, j) => `<i class="${(r >>> j) & 1 ? 'b1' : ''}"></i>`).join('')).join('');
  $('bits-cap').textContent = `the generator matrix of ${x.name} (${x.k} × ${n}), nearest to D = ${dLabel(DV)}`; }

// ---------------------------------------------------------------- the jitterbug
let JU = 0, JROT = 0.6, JRUN = 0, JTILT = 0.45, JDRAG = null;
const jx = $('jx'); jx.addEventListener('input', () => { JU = +jx.value; renderJit(); });
$('jico').addEventListener('click', () => { JU = 1 - 1 / Math.SQRT2; jx.value = JU; renderJit(); });
$('jplay').addEventListener('click', () => { if (JRUN){ cancelAnimationFrame(JRUN); JRUN = 0; $('jplay').textContent = 'Jitter'; return; } $('jplay').textContent = 'Stop'; const t0 = performance.now();
  const st = now => { const g = ((now - t0) / 4000) % 10; JU = playU(g < 5 ? g : 10 - g); jx.value = JU; JROT += 0.004; renderJit(); JRUN = requestAnimationFrame(st); }; JRUN = requestAnimationFrame(st); });
// Play: each stage (cuboctahedron, octahedron, tetrahedron, stack, line, dot) gets 4 s; inside a stage the 12 corners travel
// equal distances in equal eased steps, and the motion comes to rest at each named shape, so the speed never jumps. The slider keeps its
// own twist parameter.
function playCurve(){ const T = traceData(); if (T.A) return T; const A = [0];
  for (let i = 1; i < T.us.length; i++){ let d = 0; for (let k = 0; k < 12; k++) d += Math.hypot(...T.P[k][i].map((v, j) => v - T.P[k][i - 1][j])); A.push(A[i - 1] + d); }
  T.A = A; T.bound = [0, 1, 2, 3, 4, 5].map(s => T.us.findIndex(u => u >= s - 1e-9)); return T; }
function playU(gs){ const T = playCurve(), k = Math.min(4, Math.floor(gs)), w = gs - k, e = w * w * (3 - 2 * w), i0 = T.bound[k], i1 = T.bound[k + 1], a = T.A[i0] + e * (T.A[i1] - T.A[i0]);
  let lo = i0, hi = i1; while (hi - lo > 1){ const m = (lo + hi) >> 1; if (T.A[m] <= a) lo = m; else hi = m; }
  const da = T.A[hi] - T.A[lo]; return T.us[lo] + (da > 1e-15 ? (a - T.A[lo]) / da : 0) * (T.us[hi] - T.us[lo]); }

// past the octahedron (twist 1 to 3): a path found numerically by intake/raw/plans_2026-11-18/d_motion/scratch/jitterbug_fold.py on
// the configurations where the 8 triangles stay rigid and all 12 joints stay shut. Triangle e has corners on the z-, x-, y-axis at the
// octahedron; its corner c is jointed to corner c of e with coordinate c flipped. Keyframes give each triangle a turn q about the
// centre e/3 of its octahedron face and a new centre. Between keyframes q is slerped and the centre moved straight, then Newton steps
// (smallest change in the 48 coordinates) put the 36 joint coordinates back to zero. Stage 1 (twist 1 to 2) keeps the three half-turns
// diag(1,−1,−1), diag(−1,1,−1), diag(−1,−1,1) and ends on the tetrahedron ½(±1, ±1, ±1) with every face two deep; stage 2 (2 to 3)
// ends with the 8 triangles on one, eight deep.
const FOLD = D.fold, SIGNS = FOLD.signs;
const v3 = {sub: (a, b) => a.map((v, i) => v - b[i]), add: (a, b) => a.map((v, i) => v + b[i]), mul: (a, s) => a.map(v => v * s),
  cross: (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]};
function octaCorners(e){ return [[0, 0, e[2]], [e[0], 0, 0], [0, e[1], 0]]; }
function qmulJ(p, q){ const [a, b, c, d] = p, [e, f, g, h] = q; return [a * e - b * f - c * g - d * h, a * f + b * e + c * h - d * g, a * g - b * h + c * e + d * f, a * h + b * g - c * f + d * e]; }
function qrotJ(q, v){ const u = [q[1], q[2], q[3]], t = v3.mul(v3.cross(u, v), 2); return v3.add(v3.add(v, v3.mul(t, q[0])), v3.cross(u, t)); }
function qnormJ(q){ const l = Math.hypot(...q); return q.map(v => v / l); }
function qexpJ(w){ const a = Math.hypot(...w); if (a < 1e-15) return [1, w[0] / 2, w[1] / 2, w[2] / 2]; const k = Math.sin(a / 2) / a; return [Math.cos(a / 2), w[0] * k, w[1] * k, w[2] * k]; }
function slerpJ(a, b, t){ let d = a[0] * b[0] + a[1] * b[1] + a[2] * b[2] + a[3] * b[3]; if (d < 0){ b = b.map(v => -v); d = -d; }
  if (d > 0.9995) return qnormJ(a.map((v, i) => v + t * (b[i] - v))); const th = Math.acos(d), s = Math.sin(th);
  return a.map((v, i) => (Math.sin((1 - t) * th) * v + Math.sin(t * th) * b[i]) / s); }
function triCorners(e, P){ const c0 = e.map(v => v / 3); return octaCorners(e).map(p => v3.add(P.c, qrotJ(P.q, v3.sub(p, c0)))); }
const HALF = {'1,1,1': [1, 0, 0, 0], '1,-1,-1': [0, 1, 0, 0], '-1,1,-1': [0, 0, 1, 0], '-1,-1,1': [0, 0, 0, 1]};
function stage1Poses(fr){ // the two free triangles o, E and their images under the half-turns g = e·o or e·E
  const [o, E] = FOLD.s1.free; return SIGNS.map(e => { const odd = e[0] * e[1] * e[2] < 0, f = odd ? fr[0] : fr[1], g = e.map((v, i) => v * (odd ? o : E)[i]), h = HALF[g.join()];
    const q = qnormJ(qmulJ(qmulJ(h, f.slice(0, 4)), [h[0], -h[1], -h[2], -h[3]])); return {q, c: g.map((v, i) => v * f[4 + i])}; }); }
function stage2Poses(fr){ return fr.map(f => ({q: qnormJ(f.slice(0, 4)), c: f.slice(4)})); }
const JOINTS = []; SIGNS.forEach((e, i) => { if (e[0] * e[1] * e[2] < 0) [0, 1, 2].forEach(c => { const f = e.slice(); f[c] = -f[c]; JOINTS.push([i, SIGNS.findIndex(s => s.join() === f.join()), c]); }); });
function jointGap(P){ const C = SIGNS.map((e, i) => triCorners(e, P[i])); return Math.max(...JOINTS.map(([i, j, c]) => Math.hypot(...v3.sub(C[i][c], C[j][c])))); }
function shutJoints(P, iters){ // damped Gauss-Newton x = −Jᵀ(JJᵀ + λ)⁻¹r in the 48 coordinates (turn vector and shift of each triangle);
  // a step is kept only if it lowers the largest joint gap (the stack at the end of stage 2 is a singular configuration)
  let gap = jointGap(P);
  for (let it = 0; it < iters && gap > 1e-13; it++){
    const C = SIGNS.map((e, i) => triCorners(e, P[i])), r = [], J = [];
    JOINTS.forEach(([i, j, c]) => { const d = v3.sub(C[i][c], C[j][c]); for (let a = 0; a < 3; a++){ r.push(d[a]); const row = new Float64Array(48);
      [[i, 1], [j, -1]].forEach(([t, sg]) => { const rr = v3.sub(C[t][c], P[t].c); for (let k = 0; k < 3; k++){ const ek = [0, 0, 0]; ek[k] = 1; row[6 * t + k] += sg * v3.cross(ek, rr)[a]; row[6 * t + 3 + k] += sg * ek[a]; } });
      J.push(row); } });
    const m = r.length; let best = null;
    for (const lam of [1e-10, 1e-6, 1e-3]){
      const M = J.map((ra, a) => { const row = new Float64Array(m + 1); for (let b = 0; b < m; b++){ let s = a === b ? lam : 0; for (let k = 0; k < 48; k++) s += ra[k] * J[b][k]; row[b] = s; } row[m] = r[a]; return row; });
      for (let a = 0; a < m; a++){ let p = a; for (let b = a + 1; b < m; b++) if (Math.abs(M[b][a]) > Math.abs(M[p][a])) p = b; [M[a], M[p]] = [M[p], M[a]];
        for (let b = a + 1; b < m; b++){ const f = M[b][a] / M[a][a]; if (f) for (let k = a; k <= m; k++) M[b][k] -= f * M[a][k]; } }
      const y = new Float64Array(m); for (let a = m - 1; a >= 0; a--){ let s = M[a][m]; for (let k = a + 1; k < m; k++) s -= M[a][k] * y[k]; y[a] = s / M[a][a]; }
      const Q = P.map((p, t) => { const x = [0, 1, 2, 3, 4, 5].map(k => { let s = 0; for (let a = 0; a < m; a++) s -= J[a][6 * t + k] * y[a]; return s; });
        return {q: qnormJ(qmulJ(qexpJ(x.slice(0, 3)), p.q)), c: v3.add(p.c, x.slice(3))}; });
      const g = jointGap(Q); if (isFinite(g) && g < gap){ best = Q; gap = g; break; } }
    if (!best) break; P = best; }
  return P; }
function lateTriangles(u){ // u in (1, 3]
  const st = u <= 2 ? FOLD.s1 : FOLD.s2, t = u <= 2 ? u - 1 : u - 2, F = st.frames, n = F.length, x = Math.min(n - 1, Math.max(0, t * (n - 1))), k = Math.min(n - 2, Math.floor(x)), w = x - k;
  const pose = u <= 2 ? stage1Poses : stage2Poses, A = pose(F[k]), B = pose(F[k + 1]);
  const P = shutJoints(A.map((a, i) => ({q: slerpJ(a.q, B[i].q, w), c: a.c.map((v, j) => v + w * (B[i].c[j] - v))})), 6);
  return {tris: SIGNS.map((e, i) => ({e, T: triCorners(e, P[i])})), gap: jointGap(P)}; }
let JLAST = null, JM111 = true, JM100 = false;
const GAUGE = ['#e0453a', '#2f9e44', '#3b6fe0'];   // the plane a point lies in: yz, zx, xy (icoPoints pushes them in that order)
$('jm111').addEventListener('click', () => { JM111 = !JM111; $('jm111').classList.toggle('on', JM111); renderJit(); });
$('jm100').addEventListener('click', () => { JM100 = !JM100; $('jm100').classList.toggle('on', JM100); renderJit(); });
let JEDGE = true, JTRACE = false, JTR = null, JSHEET = false;
$('jsheet').addEventListener('click', () => { JSHEET = !JSHEET; $('jsheet').classList.toggle('on', JSHEET); renderJit(); });
{ const cv = $('c-jit'); cv.style.cursor = 'grab'; cv.style.touchAction = 'none';   // drag to turn the picture in 3D
  cv.addEventListener('pointerdown', e => { JDRAG = [e.clientX, e.clientY]; cv.setPointerCapture(e.pointerId); cv.style.cursor = 'grabbing'; });
  cv.addEventListener('pointermove', e => { if (!JDRAG) return; JROT += (e.clientX - JDRAG[0]) * 0.01; JTILT = Math.max(-1.55, Math.min(1.55, JTILT + (e.clientY - JDRAG[1]) * 0.01)); JDRAG = [e.clientX, e.clientY]; renderJit(); });
  const up = () => { JDRAG = null; cv.style.cursor = 'grab'; }; cv.addEventListener('pointerup', up); cv.addEventListener('pointercancel', up); }
$('jedge').addEventListener('click', () => { JEDGE = !JEDGE; $('jedge').classList.toggle('on', JEDGE); renderJit(); });
$('jtrace').addEventListener('click', () => { JTRACE = !JTRACE; $('jtrace').classList.toggle('on', JTRACE); renderJit(); });
// the trace: the 12 corners (corner c of each odd triangle e; at twist 0 to 1 the formula, from 1 to 3 the shut-joint path, from 3 to 6 the
// flow, where each colour's 4 corners are one corner of the triangle), sampled once in 3D and projected with the frame's own view
function traceData(){
  if (JTR && JTR.q === BQ) return JTR;
  const odd = SIGNS.filter(e => e[0] * e[1] * e[2] < 0), us = [], P = Array.from({length: 12}, () => []), push = (u, pos) => { us.push(u); pos.forEach((p, k) => P[k].push(p)); };
  for (let i = 0; i <= 200; i++){ const u = i / 200, x = 1 - u, y = (x + Math.sqrt(4 - 3 * x * x)) / 2; push(u, odd.flatMap(e => [[0, e[1] * x, e[2] * y], [e[0] * y, 0, e[2] * x], [e[0] * x, e[1] * y, 0]])); }
  for (let i = 1; i <= 200; i++){ const u = 1 + i / 100, L = lateTriangles(u); push(u, odd.flatMap(e => L.tris.find(t => t.e.join() === e.join()).T)); }
  for (let i = 1; i <= 200; i++){ const u = 3 + i / 100, F = flowState(u); push(u, odd.flatMap(() => F.P)); }
  return (JTR = {q: BQ, us, P}); }
function drawTrace(g, pr, faintBelow){
  if (!JTRACE) return; const T = traceData(); let n = 0; while (n < T.us.length && T.us[n] <= JU + 1e-9) n++; if (n < 2) return;
  g.lineWidth = 1.3; T.P.forEach((pts, k) => { g.strokeStyle = GAUGE[k % 3];
    [[0, T.us.findIndex(u => u > faintBelow), 0.22], [Math.max(0, T.us.findIndex(u => u > faintBelow) - 1), n, 0.7]].forEach(([a, b, al]) => { if (b < 0) b = n; b = Math.min(b, n); if (b - a < 2) return;
      g.globalAlpha = al; g.beginPath(); for (let i = a; i < b; i++){ const q = pr(pts[i]); i > a ? g.lineTo(q[0], q[1]) : g.moveTo(q[0], q[1]); } g.stroke(); }); });
  g.globalAlpha = 1; }
function renderJit(){
  if (JU > 3 + 1e-9) return renderJitFlow();
  if (JU > 1 + 1e-9) return renderJitLate();
  const x = 1 - JU, y = (x + Math.sqrt(4 - 3 * x * x)) / 2, P = icoPoints(x, y), A = adjOf(P, 2), deg = A[0].reduce((s, v) => s + v, 0);
  const cv = $('c-jit'), Wd = 520, Hd = 360, g = setupCanvas(cv, Wd, Hd), cx = Wd / 2, cy = Hd / 2, S = 100;
  g.fillStyle = cssv('--panel'); g.fillRect(0, 0, Wd, Hd);
  const ca = Math.cos(JROT), sa = Math.sin(JROT), cb = Math.cos(JTILT), sb = Math.sin(JTILT);
  const pr = p => { const X1 = ca * p[0] + sa * p[2], Z1 = -sa * p[0] + ca * p[2], Y2 = cb * p[1] - sb * Z1, Z2 = sb * p[1] + cb * Z1; return [cx + S * X1, cy - S * Y2, Z2]; };
  const Q = P.map(pr);
  drawTrace(g, pr, -1);
  const poly = (pts, fill, alpha) => { g.globalAlpha = alpha; g.fillStyle = fill; g.beginPath(); pts.forEach((q, k) => k ? g.lineTo(q[0], q[1]) : g.moveTo(q[0], q[1])); g.closePath(); g.fill(); g.globalAlpha = 1; };
  if (JM100) [0, 1, 2].forEach(c => { // the colour rectangle: the 4 points of one plane, in order round the rectangle
    const idx = [0, 1, 2, 3].map(q => 3 * q + c), ord = [idx[0], idx[1], idx[3], idx[2]]; poly(ord.map(i => Q[i]), GAUGE[c], 0.16); });
  if (JM111){ // the 8 rigid triangles, one in each {111} plane: (0, e2 x, e3 y), (e1 y, 0, e3 x), (e1 x, e2 y, 0)
    [-1, 1].forEach(e1 => [-1, 1].forEach(e2 => [-1, 1].forEach(e3 => { const T = [[0, e2 * x, e3 * y], [e1 * y, 0, e3 * x], [e1 * x, e2 * y, 0]].map(pr);
      const depth = (T[0][2] + T[1][2] + T[2][2]) / 3; poly(T, cssv('--ink'), 0.06 + 0.1 * (depth + 1.2) / 2.4); }))); }
  let sheetFact = '';
  if (JSHEET){ // the other root of x² − xy + y² = 1 over this x, y₋ = x − y (the swap of sheet_swap.py), gold and dashed
    const y2 = x - y, P2 = icoPoints(x, y2), Q2 = P2.map(pr), gold = cssv('--live');
    if (JM100) [0, 1, 2].forEach(c => { const idx = [0, 1, 2, 3].map(q => 3 * q + c), ord = [idx[0], idx[1], idx[3], idx[2]]; g.setLineDash([4, 3]); g.strokeStyle = GAUGE[c]; g.lineWidth = 1.2; g.globalAlpha = 0.8;
      g.beginPath(); ord.forEach((i, k) => k ? g.lineTo(Q2[i][0], Q2[i][1]) : g.moveTo(Q2[i][0], Q2[i][1])); g.closePath(); g.stroke(); g.globalAlpha = 1; g.setLineDash([]); });
    [-1, 1].forEach(e1 => [-1, 1].forEach(e2 => [-1, 1].forEach(e3 => { const T = [[0, e2 * x, e3 * y2], [e1 * y2, 0, e3 * x], [e1 * x, e2 * y2, 0]].map(pr);
      g.globalAlpha = 0.08; g.fillStyle = gold; g.beginPath(); T.forEach((q, k) => k ? g.lineTo(q[0], q[1]) : g.moveTo(q[0], q[1])); g.closePath(); g.fill();
      if (JEDGE){ g.globalAlpha = 0.85; g.strokeStyle = gold; g.lineWidth = 1.2; g.setLineDash([5, 3]); g.stroke(); g.setLineDash([]); } g.globalAlpha = 1; })));
    Q2.forEach((q, i) => { g.strokeStyle = GAUGE[i % 3]; g.lineWidth = 1.6; g.beginPath(); g.arc(q[0], q[1], 4.5, 0, 2 * Math.PI); g.stroke(); });
    const dist = (i, j) => Math.hypot(...P2[i].map((v, k) => v - P2[j][k])), ds = [];
    for (let i = 0; i < 12; i++) for (let j = i + 1; j < 12; j++) if (dist(i, j) > 1e-9) ds.push(dist(i, j));
    const d1 = Math.min(...ds), As = Array.from({length: 12}, (_, i) => Array.from({length: 12}, (_, j) => i !== j && Math.abs(dist(i, j) - Math.SQRT2) < 2e-3 ? 1 : 0));
    const dg = As.map(r => r.reduce((s, v) => s + v, 0)), weS = enumerate(genIB(As)), dS = weS.findIndex((v, i) => i > 0 && v > 0), golS = weS.join() === GOLAY_WE.join(), ratio = Math.SQRT2 / d1;
    sheetFact = `<span>drawn: the other sheet</span><b>gold and dashed, at y₋ = ${y2.toFixed(4)}: 12 points at radius ${Math.hypot(x, y2).toFixed(4)} (this sheet ${Math.hypot(x, y).toFixed(4)}). Its nearest pair is ${d1.toFixed(4)} apart and its rigid triangles have sides √2 = ${ratio.toFixed(4)} × that${Math.abs(ratio - PHI) < 2e-3 ? ' = φ: they join second neighbours, faces of the great icosahedron' : Math.abs(ratio - 1) < 1e-6 ? ': they join nearest neighbours' : ''}. Its strut graph (pairs √2 apart, to 2·10⁻³ as the page reads the icosahedron) is ${Math.min(...dg) === Math.max(...dg) ? dg[0] + '-regular' : 'irregular, degrees ' + Math.min(...dg) + ' to ' + Math.max(...dg)}, and [I | J − A] built from it is [24, 12, ${dS}]: ${golS ? 'the Golay code' : 'not the Golay code'}.</b>`; }
  if (JEDGE) for (let i = 0; i < 12; i++) for (let j = i + 1; j < 12; j++) if (A[i][j]){ const d = P[i].reduce((s, v, k) => s + (v - P[j][k]) ** 2, 0), strut = Math.abs(d - 2) < 1e-6;
    g.strokeStyle = strut ? cssv('--ink') : cssv('--accent'); g.lineWidth = strut ? 1.4 : 2.2; g.globalAlpha = 0.45 + 0.4 * ((Q[i][2] + Q[j][2]) / 4 + 0.5); g.beginPath(); g.moveTo(Q[i][0], Q[i][1]); g.lineTo(Q[j][0], Q[j][1]); g.stroke(); }
  g.globalAlpha = 1; Q.forEach((q, i) => { g.fillStyle = GAUGE[i % 3]; g.beginPath(); g.arc(q[0], q[1], 5, 0, 2 * Math.PI); g.fill(); });
  const key = deg + ':' + (x < 1e-9 ? 'o' : '');
  if (!JLAST || JLAST.key !== key){ const code = genIB(A), we = enumerate(code), d = we.findIndex((v, i) => i > 0 && v > 0), golay = we.join() === GOLAY_WE.join();
    let ev = ''; if (deg === 5){ const B = Array.from({length: 12}, (_, i) => Array.from({length: 12}, (_, j) => (i === j || !A[i][j]) ? 1 : 0)); ev = jacobi(B).map(v => v.toFixed(4)).join(', '); }
    JLAST = {key, we, d, golay, ev}; }
  const atIco = Math.abs(y / Math.max(x, 1e-9) - PHI) < 2e-3, shape = x > 0.9999 ? 'the cuboctahedron' : x < 1e-4 ? 'the octahedron (points doubled)' : atIco ? 'the icosahedron' : (x > 1 / Math.SQRT2 ? 'between cuboctahedron and icosahedron' : 'between icosahedron and octahedron');
  $('jxv').textContent = `${JU.toFixed(3)} — ${shape}`;
  $('cap-jit').innerHTML = `12 points (0, ±x, ±y) and their cyclic shifts with x² − xy + y² = 1, so the 8 triangles stay rigid (struts √2). Here x = ${x.toFixed(4)}, y = ${y.toFixed(4)}, y/x = ${x > 1e-6 ? (y / x).toFixed(4) : '∞'} (φ = ${PHI.toFixed(4)} at the icosahedron). Drawn: pairs no farther apart than a strut; blue are the pairs shorter than a strut.`;
  $('jit-facts').innerHTML = `<div class="kv"><span>graph</span><b>${deg}-regular, ${deg * 6} pairs</b><span>code [I | J − A]</span><b>[24, 12, ${JLAST.d}]</b><span>weight enumerator</span><b style="font-size:11.5px">${esc(weStr(JLAST.we))}</b>
    <span>is it the Golay code?</span><b class="${JLAST.golay ? 'okc' : 'warn'}">${JLAST.golay ? 'yes' : 'no'}</b>${JLAST.ev ? `<span>eigenvalues of B = J − A</span><b style="font-size:11.5px">${JLAST.ev}</b>` : ''}</div>
    <div class="kv" style="margin-top:6px"><span>{111} planes</span><b>each rigid triangle is fixed by the cyclic shift of coordinates, so it stays in a {111} plane, at distance (x + y)/√3 = ${((x + y) / Math.sqrt(3)).toFixed(4)} from the centre (2/√3 at the cuboctahedron, 1/√3 at the octahedron, whose faces they become)</b>
      <span>{100} planes</span><b>each colour’s 4 points span a 2x × 2y rectangle in a coordinate plane; side ratio y/x = ${x > 1e-6 ? (y / x).toFixed(4) : '∞'}${atIco ? ', golden: the three golden rectangles of the icosahedron' : ''}</b>
      <span>the other sheet</span><b>x² − xy + y² = 1 is the Eisenstein norm (RH.Lattice.ThermoPacking.enorm; its integer points are the 6 units, Thermo47.eunits_card: the cuboctahedron (1, 1) and the octahedron (0, 1) are two). Over this x its other root is y₋ = x − y = ${(x - y).toFixed(4)}. The swap (x, y) ↦ (x, x − y) keeps the norm and moves the 4 corners (0, ±x, ±y) to (0, ±x, ±(x − y)): the rectangle 2x × 2y becomes 2x × ${(2 * Math.abs(x - y)).toFixed(4)}${x > 1e-6 ? `, side ratio ${(Math.abs(x - y) / x).toFixed(4)}` : ''}.${atIco ? ' Here the two roots are φ/√2 and φ′/√2, so the swap is √5 ↦ −√5, the sigma of RH.SheetSwap (up to sign they are the roots of X·X = 1 − X, sheetPair). The golden rectangle turns from tall to wide, and on the other sheet the 8 rigid triangles are faces of the great icosahedron.' : ''} The two roots meet only at x = 2/√3, beyond the cuboctahedron (quick test sheet_swap.py).</b>${sheetFact}</div>
    <p class="note">B has 144 entries, and its row weight and top eigenvalue (on the all-ones vector) are both ${deg === 5 ? 7 : 12 - deg}. You read 144 − 7 = 137 as the count of coupling modes, the electromagnetic coupling. No Lean statement or receipt in the record ties this count to α. The page shows the count only.</p>`;
}
const GOLAY_WE = enumerate(GOLAY);
function renderJitLate(){
  const cv = $('c-jit'), Wd = 520, Hd = 360, g = setupCanvas(cv, Wd, Hd), cx = Wd / 2, cy = Hd / 2, S = 100;
  g.fillStyle = cssv('--panel'); g.fillRect(0, 0, Wd, Hd);
  const ca = Math.cos(JROT), sa = Math.sin(JROT), cb = Math.cos(JTILT), sb = Math.sin(JTILT);
  const pr = p => { const X1 = ca * p[0] + sa * p[2], Z1 = -sa * p[0] + ca * p[2], Y2 = cb * p[1] - sb * Z1, Z2 = sb * p[1] + cb * Z1; return [cx + S * X1, cy - S * Y2, Z2]; };
  drawTrace(g, pr, -1);
  const L = lateTriangles(JU), tris = L.tris.map(t => ({...t, Q: t.T.map(pr)})).sort((a, b) => (a.Q[0][2] + a.Q[1][2] + a.Q[2][2]) - (b.Q[0][2] + b.Q[1][2] + b.Q[2][2]));
  // each colour's 4 points: corner c of the 4 odd triangles (each is a shut joint with an even one), in the order of the {100} rectangle
  // they span at twist 0 to 1; skew = distance of the 4th from the plane of the other 3
  const quads = [0, 1, 2].map(c => { const o = [0, 1, 2].filter(k => k !== c);
    return [[1, 1], [1, -1], [-1, -1], [-1, 1]].map(([s1, s2]) => L.tris.find(t => t.e[o[0]] === s1 && t.e[o[1]] === s2 && t.e[0] * t.e[1] * t.e[2] < 0).T[c]); });
  const skew = quads.map(([a, b, c, d]) => { const n = v3.cross(v3.sub(b, a), v3.sub(c, a)), l = Math.hypot(...n); return l < 1e-9 ? 0 : Math.abs(v3.sub(d, a).reduce((s, v, i) => s + v * n[i], 0)) / l; });
  const span = quads.map(qd => Math.max(...qd.map(p => Math.max(...qd.map(q => Math.hypot(...v3.sub(p, q)))))));
  if (JM100) quads.forEach((qd, c) => { const Qd = qd.map(pr); g.globalAlpha = 0.16; g.fillStyle = GAUGE[c]; g.beginPath(); Qd.forEach((q, k) => k ? g.lineTo(q[0], q[1]) : g.moveTo(q[0], q[1])); g.closePath(); g.fill();
    g.globalAlpha = 0.85; g.strokeStyle = GAUGE[c]; g.lineWidth = 1.3; g.setLineDash([5, 3]); g.stroke(); g.setLineDash([]); g.globalAlpha = 1; });
  tris.forEach(t => { const odd = t.e[0] * t.e[1] * t.e[2] < 0; if (JM111){ g.globalAlpha = 0.16; g.fillStyle = odd ? cssv('--accent') : cssv('--ink'); g.beginPath(); t.Q.forEach((q, k) => k ? g.lineTo(q[0], q[1]) : g.moveTo(q[0], q[1])); g.closePath(); g.fill(); g.globalAlpha = 1; }
    if (JEDGE){ g.strokeStyle = cssv('--ink'); g.lineWidth = 1.4; g.beginPath(); t.Q.forEach((q, k) => k ? g.lineTo(q[0], q[1]) : g.moveTo(q[0], q[1])); g.closePath(); g.stroke(); }
    t.Q.forEach((q, ci) => { g.fillStyle = GAUGE[ci]; g.beginPath(); g.arc(q[0], q[1], 4.5, 0, 2 * Math.PI); g.fill(); }); });
  const s = JU, shape = s < 1.999 ? 'folding to the tetrahedron' : s < 2.001 ? 'the tetrahedron, each face two deep' : s < 2.999 ? 'folding into one triangle' : 'one triangle, eight deep';
  $('jxv').textContent = `${JU.toFixed(3)} — ${shape}`;
  $('cap-jit').innerHTML = `Past the octahedron (twist 1) the motion is not a formula. It is a path found numerically by <span class="mono">${esc(FOLD.path.replace('.json', '.py'))}</span> on the configurations where the 8 triangles stay rigid and all 12 joints stay shut. The linkage is not rigid, so this is one such path among many, and triangles may pass through each other. From 1 to 2 the path keeps the three half-turns about the axes and ends on the tetrahedron ½(±1, ±1, ±1) with every face two deep: each blue (odd) triangle on the face with its own normal, each grey (even) one on the opposite face. From 2 to 3 that symmetry has to break, and the 8 triangles end stacked on one, eight deep, every triangle's corner c on the same point. On this frame the largest joint gap is ${L.gap.toExponential(1)}. This is a quick test, not a Lean statement.`;
  $('jit-facts').innerHTML = `<div class="kv"><span>stage</span><b>${esc(shape)}</b><span>largest joint gap, this frame</span><b>${L.gap.toExponential(1)} (struts √2)</b>
    <span>stage 1 path</span><b>${esc(FOLD.s1.result)}; ${FOLD.s1.kept} keyframes; joint residual after each step ≤ ${FOLD.s1.residual.toExponential(1)}</b>
    <span>stage 2 path</span><b>${esc(FOLD.s2.result)}; ${FOLD.s2.kept} of ${FOLD.s2.computed} keyframes kept; joint residual after each step ≤ ${FOLD.s2.residual.toExponential(1)}</b>
    <span>{111} planes</span><b>the tetrahedron’s 4 faces lie in {111} planes; the final triangle is its bottom face</b>
    <span>{100} corners</span><b>each colour’s 4 points (corner c of the 4 odd triangles, each a shut joint) spanned a flat 2x × 2y rectangle up to twist 1. Here they are ${Math.max(...skew) < 1e-9 ? 'flat' : 'out of a plane'}: the 4th lies ${skew.map(v => v.toFixed(4)).join(', ')} from the plane of the other 3 (red, green, blue); their widest spans are ${span.map(v => v.toFixed(4)).join(', ')}. At the tetrahedron every colour’s 4 points are its 4 vertices; at the stack each colour’s 4 meet in one corner.</b>
    <span>code test</span><b>only on the symmetric part (twist 0 to 1), where the 12 points are distinct</b></div>${JSHEET ? '<p class="note">Other sheet: drawn for twist 0 to 1, where the corners lie on the curve x² − xy + y² = 1.</p>' : ''}`;
}

// ---------------------------------------------------------------- twist 3 to 5: the walk's Ricci flow, to the dot
// The record's flow x ↦ x − dt·H x, H = (3I − B)D (RH.Thesis.RicciClip.flowMap; rate 3 − 2√2 proved at 167 by ricci_flow_gap_167, measured
// at every level by d_motion/scratch/ricci_levels.py) fixes the photon and shrinks each cusp mode at its own rate. Here the stacked
// triangle's centroid carries the photon, its apex height the level's second slowest mode (λ₂) and its base the slowest (λ₁). Twist 3 to 4
// is the flow divided by the slowest mode's decay (the apex falls onto the base); 4 to 5 the slowest mode itself (the base closes on the
// centroid, the dot).
const RIC = D.ricci, JT = 1;   // flow time is measured in units of the slowest mode's time 1/λ₁
let JSTACK = null;
function stackTri(){ if (!JSTACK) JSTACK = lateTriangles(3).tris.find(t => t.e.every(v => v < 0)).T; return JSTACK; }
function flowLevel(){ return RIC.levels.find(l => l.q === BQ && l.lam2 !== null) || RIC.levels.find(l => l.q === 167); }
function flowState(u){
  const L = flowLevel(), [A, B, C] = stackTri(), G = [0, 1, 2].map(i => (A[i] + B[i] + C[i]) / 3), a = v3.mul(v3.sub(A, C), 0.5), v = v3.sub(B, v3.mul(v3.add(A, C), 0.5));
  const dl = Math.max(L.lam2 - L.lam1, 1e-12), clock = s => s >= 1 ? Infinity : JT * s / (1 - s) / L.lam1;
  let fh = 1, fb = 1, t, stage;
  if (u <= 4){ t = clock(u - 3); fh = Math.exp(-dl * t); stage = 3; }
  else { t = clock(Math.min(1, u - 4)); fh = 0; fb = Math.exp(-L.lam1 * t); stage = 4; }
  const base = v3.sub(G, v3.mul(v, fh / 3));
  return {L, G, t, fh, fb, stage, nrm: v3.cross(v3.sub(A, C), v3.sub(B, C)), P: [v3.add(base, v3.mul(a, fb)), v3.add(G, v3.mul(v, 2 * fh / 3)), v3.sub(base, v3.mul(a, fb))]}; }
// the Fano plane on the triangle: corners 100, 010, 001, midpoints 110, 011, 101, centroid 111; 3 sides, 3 medians and the inscribed ellipse
const FANO_PTS = ['100', '010', '001', '110', '011', '101', '111'];   // corners; a midpoint is the sum of its corners, the centroid of all three
const popc = x => { let c = 0; while (x){ x &= x - 1; c++; } return c; };
function fanoGeom(pts, G, e1, e2){ // the incidence read off the coordinates: collinear triples, and the points on the inscribed ellipse
  const dot = (p, q) => p[0] * q[0] + p[1] * q[1] + p[2] * q[2], sc = Math.max(1e-12, ...pts.map(p => Math.hypot(...v3.sub(p, G)))), tri = [];
  for (let a = 0; a < 7; a++) for (let b = a + 1; b < 7; b++) for (let c = b + 1; c < 7; c++) tri.push([a, b, c]);
  const col = tri.filter(([a, b, c]) => Math.hypot(...v3.cross(v3.sub(pts[b], pts[a]), v3.sub(pts[c], pts[a]))) < 1e-9 * sc * sc + 1e-15);
  const g11 = dot(e1, e1), g12 = dot(e1, e2), g22 = dot(e2, e2), det = g11 * g22 - g12 * g12;
  const conic = det > 1e-12 * sc ** 4 ? pts.map((p, i) => { const d = v3.sub(p, G), b1 = dot(d, e1), b2 = dot(d, e2), al = (g22 * b1 - g12 * b2) / det, be = (g11 * b2 - g12 * b1) / det;
    return Math.hypot(...v3.sub(d, v3.add(v3.mul(e1, al), v3.mul(e2, be)))) < 1e-9 * sc && Math.abs(al * al + be * be - 1) < 1e-9 ? i : -1; }).filter(i => i >= 0) : [];
  const lines = col.concat(conic.length === 3 ? [conic] : []), lab = FANO_PTS.map(b => parseInt(b, 2));
  const pairsOk = [...Array(7).keys()].every(a => [...Array(7).keys()].every(b => a === b || lines.filter(l => l.includes(a) && l.includes(b)).length === 1));
  const xor = lines.filter(l => (lab[l[0]] ^ lab[l[1]] ^ lab[l[2]]) === 0).length, basis = [];
  lines.map(l => l.reduce((w, i) => w | (1 << i), 0)).forEach(w => { let x = w; basis.forEach(b => { x = Math.min(x, x ^ b); }); if (x){ basis.push(x); basis.sort((p, q) => q - p); } });
  const we = new Array(8).fill(0), we8 = new Array(9).fill(0);
  for (let m = 0; m < (1 << basis.length); m++){ let c = 0; basis.forEach((b, i) => { if (m >> i & 1) c ^= b; }); const w = popc(c); we[w]++; we8[w + (w & 1)]++; }
  return {nCol: col.length, conic: conic.length, lines: lines.length, pairsOk, xor, k: basis.length, we, we8, rm: we8.join() === enumerate(CODES[2].c).join(), flat: col.length !== 6 || conic.length !== 3}; }
function dimCode(m){ // F₂^m minus 0 = the points of PG(m − 1, 2); its lines {a, b, a ⊕ b}; their code, a parity bit, and its dual
  const n = (1 << m) - 1, lines = [], basis = [];
  for (let a = 1; a <= n; a++) for (let b = a + 1; b <= n; b++){ const c = a ^ b; if (c > b) lines.push([a, b, c]); }
  lines.map(l => l.reduce((w, p) => w | (1 << (p - 1)), 0)).forEach(w => { let x = w; basis.forEach(bb => { x = Math.min(x, x ^ bb); }); if (x){ basis.push(x); basis.sort((p, q) => q - p); } });
  const words = []; for (let msk = 0; msk < (1 << basis.length); msk++){ let c = 0; basis.forEach((bb, i) => { if (msk >> i & 1) c ^= bb; }); words.push(c | ((popc(c) & 1) << n)); }
  const we = new Array(n + 1).fill(0), dual = new Array(n + 2).fill(0); words.forEach(w => we[popc(w & ((1 << n) - 1))]++);
  for (let x = 0; x < (1 << (n + 1)); x++) if (words.every(w => (popc(w & x) & 1) === 0)) dual[popc(x)]++;
  return {m, n, lines: lines.length, k: basis.length, we, dual, rm: dual.join() === enumerate(CODES[m - 1].c).join()}; }
const DIMCODE = [1, 2, 3].map(dimCode);
function walkAngles(n){ const l = Math.hypot(...n); return [0, 1, 2].map(c => Math.acos(Math.abs(n[c]) / l)); }
function renderJitFlow(){ // in the same 3D view as twist 0 to 3, so the triangle carries on from where the stack left it
  const cv = $('c-jit'), Wd = 520, Hd = 360, g = setupCanvas(cv, Wd, Hd), cx = Wd / 2, cy = Hd / 2, S = 100;
  g.fillStyle = cssv('--panel'); g.fillRect(0, 0, Wd, Hd);
  const ca = Math.cos(JROT), sa = Math.sin(JROT), cb = Math.cos(JTILT), sb = Math.sin(JTILT);
  const pr = p => { const X1 = ca * p[0] + sa * p[2], Z1 = -sa * p[0] + ca * p[2], Y2 = cb * p[1] - sb * Z1, Z2 = sb * p[1] + cb * Z1; return [cx + S * X1, cy - S * Y2, Z2]; };
  drawTrace(g, pr, 3);
  const F = flowState(JU), L = F.L, [P0, P1, P2] = F.P, G = F.G, mid = (p, q) => v3.mul(v3.add(p, q), 0.5);
  const pts = [P0, P1, P2, mid(P0, P1), mid(P1, P2), mid(P0, P2), G], Q = pts.map(pr);
  const Dk = 2 + (L.q - 1) * Math.abs(F.fb), rp = Math.max(0.5, (Dk - 1) / 2), rm = Math.min(0.5, (Dk - 1) / 2), M = Dk / 4;
  // the hole: the Steiner inellipse G + cos θ (apex − G)/2 + sin θ (P0 − P2)/(2√3), through the three midpoints, the incircle when the
  // triangle is equilateral, Fano's seventh line; inside it the inner horizon at r₋/r₊ of its size
  const e1 = v3.mul(v3.sub(P1, G), 0.5), e2 = v3.mul(v3.sub(P0, P2), 1 / (2 * Math.sqrt(3)));
  const FG = fanoGeom(pts, G, e1, e2);
  const ring = k => Array.from({length: 97}, (_, i) => { const th = 2 * Math.PI * i / 96; return pr(v3.add(G, v3.add(v3.mul(e1, k * Math.cos(th)), v3.mul(e2, k * Math.sin(th))))); });
  const path = (P, close) => { g.beginPath(); P.forEach((q, i) => i ? g.lineTo(q[0], q[1]) : g.moveTo(q[0], q[1])); if (close) g.closePath(); };
  const outer = ring(1); g.fillStyle = '#05060a'; path(outer, true); g.fill();
  g.strokeStyle = cssv('--live'); g.lineWidth = 1.6; path(outer, true); g.stroke();
  g.setLineDash([3, 3]); g.strokeStyle = '#9aa0aa'; g.lineWidth = 1.2; path(ring(rm / rp), true); g.stroke(); g.setLineDash([]);
  if (JM111){ g.globalAlpha = 0.14; g.fillStyle = cssv('--accent'); path(Q.slice(0, 3), true); g.fill(); g.globalAlpha = 1; }
  if (JEDGE){ g.strokeStyle = cssv('--ink'); g.lineWidth = 1.5; path(Q.slice(0, 3), true); g.stroke();
    g.setLineDash([4, 4]); g.strokeStyle = cssv('--muted'); g.lineWidth = 1; [[0, 4], [1, 5], [2, 3]].forEach(([i, j]) => { path([Q[i], Q[j]]); g.stroke(); }); g.setLineDash([]); }
  [3, 4, 5].forEach(i => { g.fillStyle = cssv('--muted'); g.beginPath(); g.arc(Q[i][0], Q[i][1], 3.2, 0, 2 * Math.PI); g.fill(); });
  g.fillStyle = cssv('--live'); g.beginPath(); g.arc(Q[6][0], Q[6][1], 5, 0, 2 * Math.PI); g.fill();
  [0, 1, 2].forEach(i => { g.fillStyle = GAUGE[i]; g.beginPath(); g.arc(Q[i][0], Q[i][1], 5.5, 0, 2 * Math.PI); g.fill(); });
  const gs = pr(G), names = ['spinAxis D', 'D/4', '½'];
  // how many independent directions the corners span: a triangle (labels in F₂³), a line (F₂²) or the dot (F₂)
  const area = Math.hypot(...v3.cross(v3.sub(P1, P0), v3.sub(P2, P0))), ext = Math.max(Math.hypot(...v3.sub(P0, P2)), Math.hypot(...v3.sub(P0, P1)), Math.hypot(...v3.sub(P1, P2)));
  const dimM = area > 1e-9 ? 3 : ext > 1e-9 ? 2 : 1, DC = DIMCODE[dimM - 1], LABS = dimM === 3 ? FANO_PTS : dimM === 2 ? ['10', '', '01', '', '', '', '11'] : ['', '', '', '', '', '', '1'];
  g.font = '11px ui-monospace, SFMono-Regular, Menlo, monospace'; g.textAlign = 'center'; g.textBaseline = 'middle';
  Q.forEach((q, i) => { let dx = q[0] - gs[0], dy = q[1] - gs[1], l = Math.hypot(dx, dy); if (l < 1){ dx = i < 3 ? 0 : -0.6; dy = i < 3 ? -1 : 0.8; l = 1; }
    const off = i < 3 ? 26 : 15, x = i === 6 ? q[0] + 22 : q[0] + dx / l * off, y = i === 6 ? q[1] + 12 : q[1] + dy / l * off;
    g.fillStyle = i === 6 ? cssv('--live') : cssv('--muted'); g.fillText(LABS[i], x, y - (i < 3 ? 7 : 0)); if (i < 3){ g.fillStyle = GAUGE[i]; g.fillText(names[i], x, y + 7); } });
  const shape = F.stage === 3 ? (JU > 3.999 ? 'a line' : 'the flow at the slowest mode: triangle to line') : (JU > 4.999 ? 'a dot: the photon' : 'the slowest mode: line to dot');
  $('jxv').textContent = `${JU.toFixed(3)} — ${shape}`;
  const tt = isFinite(F.t) ? `${F.t.toFixed(3)} (λ₁t = ${(F.t * L.lam1).toFixed(3)})` : '∞', ang = walkAngles(F.nrm).map(x => x * 180 / Math.PI);
  $('cap-jit').innerHTML = `Twist 3 to 5: the walk's Ricci flow at level q = ${L.q}, the level chosen in the Brandt section below. The record's flow x ↦ x − dt·H x with H = (3I − B)D fixes the photon and shrinks each cusp mode at its own rate. Here the triangle's centroid (gold) carries the photon, its apex height the second slowest mode (λ₂ = ${L.lam2}) and its base the slowest (λ₁ = ${L.lam1}); the slider runs in units of the slowest mode's time 1/λ₁, so what changes from level to level is how much faster the apex falls, λ₂/λ₁ = ${(L.lam2 / L.lam1).toFixed(3)}. From 3 to 4 the flow is divided by the slowest mode's decay, the frame of ricci_flow_gap_167, and the apex falls onto the base. From 4 to 5 the slowest mode decays and the base closes on the centroid: the limit c·photon of ricci_flow_tendsto_167. The motion ends at the dot. As the corners lose a dimension the labels lose one. Three independent corners label the 7 points of the Fano plane in F₂³; the line's two ends and middle are 10, 01, 11 in F₂²; the dot is one bit. The code carried is, with a parity bit and dualised, the code ladder's RM(1, m) at D = 8, 4, 2 (computed on each frame). Those D = 2^m are ladder rows, not the D of the Kerr reading below, which runs from q + 1 down to 2; the two agree only at the dot. Drawn on the triangle is the Fano plane: 3 corners, 3 midpoints and the centroid; 3 sides, 3 medians, and as the seventh line the ellipse through the midpoints, which is the incircle while the triangle is equilateral. That ellipse is filled as the hole, with the inner horizon dashed inside. The corners are read as the fold's three axes spinAxis D, D/4 and ½ at D = 2 + (q − 1)·|base|. The fold proves r₊ = spinAxis D, r₋ = ½ and M = D/4 (foldKerr_horizons), and the three meet exactly at D = 2 (threeAxes_merge_iff). That reading, and which mode goes to which corner, are this page's picture, not Lean statements.`;
  $('jit-facts').innerHTML = `<div class="kv"><span>stage</span><b>${esc(shape)}</b><span>level</span><b>q = ${L.q}, ${L.n} classes; λ₁ = ${L.lam1}, λ₂ = ${L.lam2}, largest ${L.lammax}</b>
    <span>flow time, amplitudes</span><b>t = ${tt}; apex ${F.fh.toFixed(4)}, base ${F.fb.toFixed(4)}</b>
    <span>rate at this level</span><b class="${L.lam1 >= RIC.gap ? 'okc' : 'warn'}">λ₁ = ${L.lam1} ${L.lam1 >= RIC.gap ? '≥' : '<'} 3 − 2√2 = ${RIC.gap.toFixed(6)}; ${RIC.N} steps at dt = 1/18 end ${L.dist.toExponential(2)} from c·photon, bound ${L.bound.toExponential(2)}</b>
    <span>the fold read on the corners</span><b>D = ${Dk.toFixed(4)}: r₊ = ${rp.toFixed(4)}, r₋ = ${rm.toFixed(4)}, M = D/4 = ${M.toFixed(4)}, r₋/r₊ = ${(rm / rp).toFixed(4)}</b>
    <span>Fano plane, read off the coordinates</span><b class="${!FG.flat && FG.pairsOk && FG.xor === 7 && FG.k === 4 && FG.rm ? 'okc' : 'warn'}">${FG.flat ? `the triangle is flat here: ${FG.nCol} of the 35 triples of the 7 points are collinear${FG.conic === 3 ? '' : ' and the inscribed ellipse has closed up'}, so the coordinates no longer pick out 7 lines` : `${FG.nCol} collinear triples (the sides and medians) and ${FG.conic} points on the inscribed ellipse (the midpoints) make ${FG.lines} lines, with every pair of the 7 points on exactly one: ${FG.pairsOk ? 'yes' : 'no'}. Labelling the corners 100, 010, 001 and giving each midpoint the sum of its corners and the centroid the sum of all three, ${FG.xor} of ${FG.lines} lines add to 0 over F₂. The lines span [7, ${FG.k}, 3] with weights ${esc(weStr(FG.we))}; with a parity bit ${esc(weStr(FG.we8))}, ${FG.rm ? 'equal to' : 'not'} RM(1, 3) at D = 8`}</b>
    <span>the code of the shape</span><b class="${DC.rm ? 'okc' : 'warn'}">the corners span ${dimM === 3 ? 'a plane' : dimM === 2 ? 'a line' : 'a point'}, so the labels live in F₂${dimM === 3 ? '³' : dimM === 2 ? '²' : ''}: adding corners gives the ${DC.n} point${DC.n > 1 ? 's' : ''} of PG(${dimM - 1}, 2) (${dimM === 3 ? 'the 3 corners, 3 midpoints and the centroid' : dimM === 2 ? 'the two ends 10, 01 and the middle 11' : 'the dot, 1: one bit'}). Its ${DC.lines} line${DC.lines === 1 ? ' spans' : 's span'} [${DC.n}, ${DC.k}]${DC.k ? ` with weights ${esc(weStr(DC.we))}` : ', the zero code'}; with a parity bit the dual code has weights ${esc(weStr(DC.dual))}, ${DC.rm ? 'equal to' : 'not'} RM(1, ${dimM}), the code ladder's row at D = ${1 << dimM}${dimM === 1 ? ': every binary word of length 2' : ''}</b>
    <span>walk angle</span><b>the triangle's normal makes ${ang.map(x => x.toFixed(4) + '°').join(', ')} with the x, y, z axes; arccos(1/√3) = ${(Math.acos(1 / Math.sqrt(3)) * 180 / Math.PI).toFixed(4)}°, and tan(θ − π/4) = ${Math.tan(ang[0] * Math.PI / 180 - Math.PI / 4).toFixed(6)} = (√2 − 1)²</b></div>
    ${JM100 ? '<p class="note">Miller {100}: each colour’s 4 corners met in one corner of this triangle at twist 3 (red, green and blue are its corners), so there is no rectangle left to draw.</p>' : ''}
    <p class="note">The flow is the record's (proved at 167, measured at every level). Putting its modes on the triangle's corners, the Fano labels and the Kerr reading of the corners are this page's picture.</p>`;
}
// the flow at every level (Brandt section)
function renderRicci(){
  const lv = RIC.levels.filter(l => l.lam1 !== null), cur = lv.find(l => l.q === BQ), mn = lv.reduce((a, b) => (b.lam1 < a.lam1 ? b : a)), l167 = lv.find(l => l.q === 167);
  const tip = (l, k) => `q = ${l.q}, ${l.n} classes: λ₁ = ${l.lam1}${l.lam2 !== null ? `, λ₂ = ${l.lam2}` : ''}, largest ${l.lammax} (${k})`;
  plot($('c-bricci'), {w: 560, h: 300, x: {min: 0, max: 300, label: 'level q'}, y: {min: 0.1, max: 20, log: true, label: 'eigenvalue of H = (3I − B)D'},
    hlines: [{y: RIC.gap, label: '3 − 2√2', color: 'var(--live)'}],
    series: [{pts: lv.filter(l => l.lam2 !== null).map(l => [l.q, l.lam2, tip(l, 'λ₂')]), color: 'var(--open)', r: 2.6},
      {pts: lv.map(l => [l.q, l.lam1, tip(l, 'λ₁')]), color: 'var(--accent)', r: 3},
      ...(cur ? [{pts: [[cur.q, cur.lam1, tip(cur, 'chosen level')]], color: 'var(--ink)', open: true, r: 7}] : [])]});
  $('cap-bricci').innerHTML = `${lv.length} levels have a cusp mode (q = 13 has one class and none). At every one H is symmetric, kills the photon 1/w and nothing else, has λ₁ ≥ 3 − 2√2 and largest eigenvalue ≤ 18 (here at most ${Math.max(...lv.map(l => l.lammax))}): what the 167 proof uses for the rate at dt ≤ 1/18 holds at each level, numerically (${RIC.allok ? 'yes, at all' : 'NOT at all'}). The smallest λ₁ is ${mn.lam1} at q = ${mn.q}, the level nearest the Ramanujan edge; at 167 it is ${l167.lam1}. ${cur ? `Level ${cur.q}: λ₁ = ${cur.lam1}${cur.lam2 !== null ? `, λ₂ = ${cur.lam2}` : ' (one cusp mode)'}; ${RIC.N} steps at dt = 1/18 end ${cur.dist.toExponential(2)} from c·photon, inside the bound ${cur.bound.toExponential(2)}.` : ''}`;
  const n = [-1, -1, -1], ang = walkAngles(n)[0], th = Math.acos(1 / Math.sqrt(3));
  $('b-walk').innerHTML = `<div class="kv"><span>a backward step</span><b>On the 3-regular tree of T₂ a step goes back with probability 1/3 = cos² θ, so θ = arccos(1/√3) = ${(th * 180 / Math.PI).toFixed(4)}° (gap_eq_angle at q = 2)</b>
    <span>the gap</span><b>tan(θ − π/4) = ${Math.tan(th - Math.PI / 4).toFixed(6)} = (√2 − 1)² = 3 − 2√2 (magic_angle), the rate of ricci_flow_gap_167</b>
    <span>on the jitterbug</span><b>Each rigid triangle lies in a {111} plane, with normal a cube diagonal (±1, ±1, ±1)/√3. Its angle with each coordinate axis is ${(ang * 180 / Math.PI).toFixed(4)}°, the same θ. At the octahedron every corner sits on a coordinate axis, the axis of one of the three half-turns the fold keeps.</b></div>
    <p class="note">The two angles agree because both cosines are 1/√3. No Lean statement ties the jitterbug to the walk.</p>`;
  if (JU > 3 + 1e-9) renderJit(); }

// ---------------------------------------------------------------- Kerr
function renderKerr(){
  const M = DV / 4, a = Math.sqrt(DV - 1) / 2, ys = Math.log(DV - 1) / 2, H = Math.PI / 2, out = [], inn = [], N = 80;
  for (let i = 0; i <= N; i++){ const s = i / N * H, c = Math.sin(s), q = Math.sqrt(Math.max(0, M * M - a * a * c * c)); out.push([s, M + q]); inn.push([s, M - q]); }
  for (let i = 0; i <= N; i++){ const y = i / N * ys, c = Math.cosh(y), q = Math.sqrt(Math.max(0, M * M - a * a * c * c)); out.push([H + y, M + q]); inn.push([H + y, M - q]); }
  plot($('c-kerr'), {w: 560, h: 300, x: {min: 0, max: H + Math.max(ys, 0.05), label: 'real angle from the equator, then imaginary angle y past the pole'}, y: {min: 0, max: 2 * M * 1.05, label: 'r'},
    hlines: [{y: M, label: 'r = M', color: 'var(--muted)'}], series: [{pts: out, line: true, r: 0, color: 'var(--accent)'}, {pts: inn, line: true, r: 0, color: 'var(--open)'}, {pts: [[H + ys, M, `touch: y = ½ log(D − 1) = ${ys.toFixed(4)}`]], color: 'var(--ink)', r: 5}]});
  const svg = $('c-kerr').querySelector('svg'); if (svg){ const X = 58 + H / (H + Math.max(ys, 0.05)) * (560 - 74); svg.insertAdjacentHTML('beforeend', `<line x1="${X}" x2="${X}" y1="14" y2="258" stroke="var(--line)" stroke-dasharray="3 3"/><text x="${X + 4}" y="28" class="hl-t" fill="var(--muted)">pole</text>`); }
  $('cap-kerr').innerHTML = `D = ${dLabel(DV)}: M = ${fmt(M, 4)}, a = ${fmt(a, 4)}, r₊ = ${fmt((DV - 1) / 2, 4)}, r₋ = ½; the surfaces meet at r = M after an imaginary angle y = ½ log(D − 1) = ${fmt(ys, 4)}`;
  const ns = [3, 4, 5, 6, 7, 8, 9, 10, 12], name = {5: 'icosahedron', 6: 'torus', 7: 'Klein', 8: 'Bolza'};
  bars($('c-tri'), {w: 520, h: 260, y: {max: 0.2, label: '|1/n − 1/6|'}, cats: ns.map(n => ({label: `${n}${name[n] ? '\n' + name[n] : ''}`, bars: [{v: Math.abs(1 / n - 1 / 6), color: 1 / n - 1 / 6 > 1e-12 ? 'var(--accent)' : Math.abs(1 / n - 1 / 6) < 1e-12 ? 'var(--muted)' : 'var(--open)', text: (1 / n - 1 / 6).toFixed(3), tip: `(2,3,${n}): ${1 / n - 1 / 6 > 1e-12 ? 'sphere' : Math.abs(1 / n - 1 / 6) < 1e-12 ? 'flat' : 'hyperbolic'}`}]}))});
}

// ---------------------------------------------------------------- Brandt levels
const BR = D.brandt, BRQ = BR.levels.map(l => l.q), R2B = 2 * Math.SQRT2;
let BQ = 23, BTQ = '9973', BLASTD = null;
const bsel = $('bq'), btsel = $('btq');
bsel.innerHTML = BR.levels.map(l => `<option value="${l.q}">${l.q}: genus ${l.genus}${l.monster ? ', Ogg prime' : ''}${l.q % 8 === 7 ? ', QR code prime' : ''}</option>`).join('');
btsel.innerHTML = Object.keys(BR.traces).sort((a, b) => +a - +b).map(q => `<option value="${q}">${q}</option>`).join('');
bsel.value = BQ; btsel.value = BTQ;
bsel.addEventListener('change', () => { BQ = +bsel.value; renderBrandt(); });
btsel.addEventListener('change', () => { BTQ = btsel.value; renderBrandt(); });
document.querySelectorAll('[data-bq]').forEach(b => b.addEventListener('click', () => { BQ = +b.dataset.bq; bsel.value = BQ; renderBrandt(); }));
function curvePoints(lams, rmax){ // N_r = 2^r + 1 − Σ (α^r + ᾱ^r), α ᾱ = 2, α + ᾱ = λ; |λ| ≤ 2√2 so α = √2 e^{iθ}
  const out = []; for (let r = 1; r <= rmax; r++){ let s = 0; lams.forEach(l => { const th = Math.acos(Math.max(-1, Math.min(1, l / R2B))); s += 2 * Math.pow(Math.SQRT2, r) * Math.cos(r * th); }); out.push(Math.pow(2, r) + 1 - s); } return out; }
function polyStr(c){ const n = c.length - 1, sup = d => String(d).split('').map(x => '⁰¹²³⁴⁵⁶⁷⁸⁹'[+x]).join(''); if (n === 0) return '1';
  return c.map((a, i) => { const d = n - i; if (a === 0) return ''; const mag = Math.abs(a), co = (mag === 1 && d > 0) ? '' : String(mag); return `${a < 0 ? ' − ' : (i ? ' + ' : '')}${co}${d > 0 ? 'x' + (d > 1 ? sup(d) : '') : ''}`; }).join('').trim(); }
const bkey = b => b.c.join(',');
function partnersOf(L){ // levels sharing a T₂ block with L: with the same Fricke sign (same reflection) or the opposite one (reflected)
  const same = [], refl = [];
  BR.levels.forEach(m => { if (m.q === L.q) return; let s = false, r = false;
    L.blocks.forEach(b => m.blocks.forEach(c => { if (bkey(b) === bkey(c)){ if (b.s === c.s) s = true; else r = true; } }));
    if (s) same.push(m.q); if (r) refl.push(m.q); });
  return {same, refl}; }
function partnersHTML(L){
  const P = partnersOf(L), uns = BR.unsigned.filter(([a, b]) => a === L.q || b === L.q).map(([a, b]) => a === L.q ? b : a);
  const golden = L.blocks.some(b => bkey(b) === '1,1,-1'), G = BR.golden;
  const lst = a => a.length ? a.join(', ') : 'none';
  return `<div class="kv" style="margin-top:10px"><span>levels sharing a T₂ block with ${L.q}, same reflection</span><b class="okc">${lst(P.same)}</b>
    <span>sharing a block, reflected (opposite Fricke sign, opposite root number)</span><b style="color:var(--open)">${lst(P.refl)}</b>
    <span>maps from ${L.q} commuting with T₂ when the Fricke sign is dropped</span><b>${uns.length ? uns.join(', ') : 'none'} <span style="font-weight:400;color:var(--muted)">(${BR.unsigned.length} such pairs among all levels, against ${BR.joins.length} joins)</span></b></div>
    ${golden ? `<div class="cap" style="margin-top:8px">The golden block x² + x − 1 of the Golay prime, in LMFDB up to level 10000 (2-dimensional orbits; ${esc(G.meaning.split(';')[0])}):
      with 23's reflection (Fricke −1) at rank 0: ${G.same.rank0.join(', ')}; at rank 2: ${G.same.rank2.join(', ')}.
      Reflected (Fricke +1), every one at rank 1: ${[...new Set(G.reflected.rank1)].join(', ')}. The reflection is the parity of the rank. All share a₂ only.</div>` : ''}
    <div class="cap" style="margin-top:6px">Hamming: the QR code mod 7 at D = 8 sits over level 7, where X₀(7) has genus 0 and the Brandt module is the photon alone (like level 13 here), so it has no cusp partners. Its group PSL₂(7) of order 168 (RH.RHCurves.card_PSL2_7) is the Klein curve's (RH.TriangleFamily.klein_riemann_hurwitz), in the Hodge panel.</div>`; }
function cellsStr(L){
  if (!L.cells) return 'not read (q ≤ 13: the CM j-invariants coincide)';
  const ring = ['ω', 'i', '√−7'].filter(k => L.cells[k] !== null), low = BR.levels.find(m => m.q === L.q - 168);
  return `${ring.length ? ring.join(', ') : 'none'}${ring.length === 3 ? ' (all three: the thesis\'s balanced vacuum shed)' : ''}${L.cells['√−2'] !== null ? ', plus the √−2 cell' : ''}${low ? ` <span style="font-weight:400;color:var(--muted)">(the cells of ${low.q} = ${L.q} − 168)</span>` : ''}`; }
function electronHTML(L){
  const E = BR.electron; if (!E || L.q !== E.q) return '';
  const f = E.forms, lam = -2, t = Math.acos(lam / R2B) / Math.LN2;
  return `<div class="cap" style="margin-top:8px"><b>The record's electron level.</b> Its curve is the thesis's E₁₉₇ = 197a1, y² + y = x³ − 5x + 4
    (RH.Connect.OrderLadder.E197_galois_cases_vendored; LMFDB ${esc(E.curve.label)}, rank ${E.curve.rank}). On the Brandt module it is the Fricke-odd line x + 2
    (a₂ = −2), beside the quintic x⁵ − 5x³ + x² + 3x − 1; LMFDB 197.2.a.a and 197.2.a.b (dimensions ${f['197.2.a.a'][0]}, ${f['197.2.a.b'][0]}), both Fricke +1, root number −1, rank 1.
    The Fricke-even cusp forms are one block of degree 10 (197.2.a.c, rank ${f['197.2.a.c'][2]}). Not golden: no block x² ± x − 1, and 197 ≡ 5 mod 8, so no binary QR code.
    The electron line's mode: λ/2√2 = −1/√2, ω = 3π/(4 log 2) = ${t.toFixed(4)}; the Frobenius at 2 is −1 ± i, and mod 2 the curve is y² + y = x³ + x, supersingular.
    The colour defect, in the thesis's reading (Ch. 4, colour balance and the shed, receipt 132): of the three force-ring cells the vacuum 167 has all three
    and 197 the ω cell alone. 191 and 199, on either side, have ω and i, and i and √−7. 191, 197 and 199 are 23, 29 and 31 mod 168 and have the cells of those
    levels: the three levels with 17 classes repeat the three with 3. ℚ(√−197) splits at 167, so 197's CM points reach the 167 level as Heegner points, not
    cells (thesis defect_picture). Quick tests, not receipts (<span class="mono">${esc(BR.dir)}/scratch/colour_cells.py</span>, <span class="mono">lmfdb/electron197_2026-11-18.json</span>).</div>`; }
function renderBrandt(){
  const q1 = Math.round(DV - 1), onRung = Math.abs(DV - 1 - q1) < 0.006 && BRQ.includes(q1);
  if (onRung && BLASTD !== DV){ BQ = q1; bsel.value = BQ; }
  BLASTD = DV;
  $('bq-follow').innerHTML = onRung ? `following the slider: D = ${dLabel(DV)} is the rung of level ${q1}` : `the slider follows level q at D = q + 1 (now D = ${dLabel(DV)}, the rung of q = ${(DV - 1).toFixed(2)})`;
  const L = BR.levels.find(l => l.q === BQ), cusp = L.even.concat(L.odd);
  // Kerr modes on the circle
  const circ = Array.from({length: 73}, (_, i) => { const t = Math.PI * i / 72; return [Math.cos(t), Math.sin(t)]; });
  const mode = (l, sg) => { const c = l / R2B, t = Math.acos(Math.max(-1, Math.min(1, c))); return [Math.cos(t), Math.sin(t), `λ = ${l.toFixed(5)} (${sg}): λ/2√2 = ${c.toFixed(4)}, ω = ${(t / Math.LN2).toFixed(4)}, real`]; };
  plot($('c-bkerr'), {w: 380, h: 240, x: {min: -1.2, max: 1.2, label: 'λ / 2√2 = cos(ω log 2)'}, y: {min: 0, max: 1.1, label: 'sin(ω log 2)'},
    series: [{pts: circ, line: true, r: 0, color: 'var(--muted)'}, {pts: L.even.map(l => mode(l, 'Fricke-even')), color: 'var(--accent)', r: 4}, {pts: L.odd.map(l => mode(l, 'Fricke-odd')), color: 'var(--open)', r: 4},
      {pts: [[3 / R2B, 0.02, 'photon λ = 3: ρ = 1, ω = −i/2 (RH.KerrModeMap.omega_photon)']], color: 'var(--live)', r: 5}]});
  const mx = Math.max(0, ...cusp.map(Math.abs)) / R2B;
  $('cap-bkerr').innerHTML = `${cusp.length} cusp modes at level ${BQ}, all on the circle: the largest |λ|/2√2 is ${mx.toFixed(4)}. ${L.golden.length ? 'Golden block: ' + esc(L.golden.join(', ')) + '.' : ''}`;
  // the curve
  const N = curvePoints(cusp, 6), g = L.genus, mg = 2 * g * Math.SQRT2 - Math.abs(N[0] - 3), ok = N.every(x => Math.abs(x - Math.round(x)) < 1e-6 && x > -1e-9);
  $('b-curve').innerHTML = `<div class="kv"><span>genus</span><b>${g}</b><span>N₁ … N₆</span><b>${N.map(x => Math.round(x)).join(', ')}</b>
    <span>whole and ≥ 0</span><b class="${ok ? 'okc' : 'warn'}">${ok ? 'yes' : 'no'}</b><span>Hasse–Weil margin 2g√2 − |N₁ − 3|</span><b class="${mg >= -1e-9 ? 'okc' : 'warn'}">${mg.toFixed(3)}</b>
    <span>tr T₂ on cusp forms</span><b>${Math.round(cusp.reduce((a, b) => a + b, 0))}</b><span>Fricke fixes every class</span><b>${L.fricke_trivial ? 'yes' : 'no'}${L.monster ? ' (Ogg prime)' : ''}</b>
    <span>q ≡ −1 mod 8 (a QR code)</span><b>${BQ % 8 === 7 ? 'yes: extended QR code of length ' + (BQ + 1) : 'no'}</b>
    <span>Fricke-even T₂</span><b style="font-size:11px">${esc(polyStr(L.evenPoly))}</b><span>Fricke-odd T₂</span><b style="font-size:11px">${esc(polyStr(L.oddPoly))}</b>
    <span>CM cells ω, i, √−7 (the thesis's force rings)</span><b>${cellsStr(L)}</b></div>
    <div class="cap" style="margin-top:6px">Z(t) of X₀(${BQ}) over F₂ from the eigenvalues; the even polynomial includes the photon factor x − 3.
    The cells are read off the Lean data: ω is the class of mass 2 (j = 0), i the class of mass 3 (j = 1728, one self-loop of T₂), √−7 the class with two self-loops. The pattern repeats with q mod 168, and q + 168 has 14 more classes.</div>${electronHTML(L)}`;
  // the joins
  const fm = BR.forms, fr = k => fm[k];
  $('b-joins').innerHTML = `<div class="tbl" style="margin:0"><table class="lv"><thead><tr><th>join</th><th>forms (LMFDB)</th><th>a₂ traces</th><th>a₃ traces</th></tr></thead><tbody>${BR.joins.map(([a, b, fa, fb]) => {
    const A = fr(fa)[3], Bb = fr(fb)[3], cur = a === BQ || b === BQ; return `<tr${cur ? ' class="cur"' : ''}><td class="n">${a} → ${b}</td><td class="mono" style="font-size:11px">${fa}, ${fb}</td><td class="n okc">${A[0]} = ${Bb[0]}</td><td class="n warn">${A[1]} ≠ ${Bb[1]}</td></tr>`; }).join('')}</tbody></table></div>
    <div class="cap" style="margin-top:6px">A join moves every T₂ block of q, with its Fricke sign, into q′ (exact division, recomputed here; the five of LIVE_PROOF 2026-11-07). The forms agree at 2 and part at 3, so the primes connect through 2 alone. The tower that keeps every prime goes up through the 167·N Eichler levels (RH.FillM8.Deg501.map167_501).</div>${partnersHTML(L)}`;
  // every level
  const ev = [], od = [], og = [], cur = [];
  BR.levels.forEach(l => { l.even.forEach(x => ev.push([l.q, x / R2B, `q = ${l.q}: λ = ${x.toFixed(4)} (Fricke-even)`])); l.odd.forEach(x => od.push([l.q, x / R2B, `q = ${l.q}: λ = ${x.toFixed(4)} (Fricke-odd)`])); if (l.monster) og.push([l.q, -1.12, `q = ${l.q}: Ogg prime, Fricke fixes every class`]); });
  L.even.concat(L.odd).forEach(x => cur.push([BQ, x / R2B]));
  const PP = partnersOf(L);
  plot($('c-ball'), {w: 560, h: 300, x: {min: 0, max: 300, label: 'level q'}, y: {min: -1.18, max: 1.18, label: 'λ / 2√2'},
    hlines: [{y: 1, label: '+1', color: 'var(--open)'}, {y: -1, label: '−1', color: 'var(--open)'}, {y: 3 / R2B, label: 'photon', color: 'var(--live)'}],
    series: [{pts: ev, color: 'var(--accent)', r: 1.9}, {pts: od, color: 'var(--open)', r: 1.9}, {pts: og, color: 'var(--sealed)', r: 3}, {pts: cur, color: 'var(--live)', r: 3.6},
      {pts: PP.same.map(q => [q, 1.13, `q = ${q}: shares a block with ${BQ}, same reflection`]), color: 'var(--sealed)', open: true, r: 4},
      {pts: PP.refl.map(q => [q, 1.13, `q = ${q}: shares a block with ${BQ}, reflected`]), color: 'var(--open)', open: true, r: 4}]});
  // the trace and its reflection
  const T = BR.traces[BTQ], tot = T['-1'].map((v, i) => v + T['1'][i]), refl = T['-1'].map((v, i) => T['1'][i] - v), gg = tot[0], issq = n => Number.isInteger(Math.sqrt(n));
  const tn = tot.map((v, i) => [i + 1, v / gg, `n = ${i + 1}: tr T_n / g = ${(v / gg).toFixed(3)} (sectors w = −1: ${T['-1'][i]}, w = +1: ${T['1'][i]})`]);
  const s1 = tn.reduce((a, p) => a + p[1] / p[0], 0), s2 = tn.reduce((a, p) => a + p[1] / (p[0] * p[0]), 0);
  let z1 = 0, z2 = 0; for (let m = 1; m <= 10; m++){ z1 += 1 / (m * m); z2 += 1 / Math.pow(m, 4); }
  const off = Math.max(...tn.filter(p => !issq(p[0])).map(p => Math.abs(p[1]))), rmax = Math.max(...refl.map(v => Math.abs(v))) / gg;
  plot($('c-btr'), {w: 560, h: 300, x: {min: 0, max: 101, label: 'n'}, y: {min: -1.6, max: 1.8, label: 'trace / genus'},
    hlines: [{y: 1, label: 'ζ(2s): 1 at squares', color: 'var(--live)'}, {y: 0, label: '0', color: 'var(--muted)'}],
    series: [{pts: refl.map((v, i) => [i + 1, v / gg, `n = ${i + 1}: reflected trace tr(W T_n) / g = ${(v / gg).toFixed(3)}`]), color: 'var(--open)', open: true, r: 2.6},
      {pts: tn.filter(p => !issq(p[0])), color: 'var(--accent)', r: 2.6}, {pts: tn.filter(p => issq(p[0])), color: 'var(--live)', r: 4}]});
  $('cap-btr').innerHTML = `level ${BTQ}, genus ${gg}: at the squares t(n) = ${tn.filter(p => issq(p[0])).map(p => p[1].toFixed(3)).join(', ')}; off them at most ${off.toFixed(3)}.
    Σ t(n)/n to n = 100 is ${s1.toFixed(4)} against ζ(2) truncated alike ${z1.toFixed(4)}; Σ t(n)/n² is ${s2.toFixed(4)} against ${z2.toFixed(4)}. The reflected trace reaches ${rmax.toFixed(3)}: the two Fricke sectors each carry it with opposite signs, and their sum drops it. Points beyond the frame are not drawn.`;
  renderRicci();
}

// ---------------------------------------------------------------- all
function renderAll(fast){ renderNow(); renderTable(); renderProof(); renderLine(); renderStrip(fast); renderSat(); renderCodes(); renderKerr(); renderBrandt(); }
renderAll(); renderHodge(); renderJit();
setTimeout(() => { d2check(); computeLineMap(); renderLine(); }, 30);
