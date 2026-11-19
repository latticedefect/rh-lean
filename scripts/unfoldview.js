// scripts/unfoldview.js — the script of dag/viewer/unfold.html (inlined by scripts/unfoldview.py; D is the page's data blob).
// Everything drawn is computed here from its definition, except the fold keyframes and the flow rates, which come from the record's quick tests.
const cssv = v => getComputedStyle(document.documentElement).getPropertyValue(v).trim() || '#888';
const PHI = (1 + Math.sqrt(5)) / 2, GAUGE = ['#e0453a', '#2f9e44', '#3b6fe0'];
const RING8 = ['#2c7bb6', '#00a6ca', '#00ccbc', '#90eb9d', '#f9d057', '#f29e2e', '#e76818', '#d7191c'];   // ring 1 (inner) to 8 (outer) of the first sheet
const HUE10 = ['#e6194b', '#3cb44b', '#ffb000', '#4363d8', '#f58231', '#911eb4', '#42d4f4', '#f032e6', '#9a9a00', '#a0522d'];
const v3 = {sub: (a, b) => a.map((v, i) => v - b[i]), add: (a, b) => a.map((v, i) => v + b[i]), mul: (a, s) => a.map(v => v * s),
  dot: (a, b) => a.reduce((s, v, i) => s + v * b[i], 0), cross: (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]],
  norm: a => Math.hypot(...a), unit: a => { const l = Math.hypot(...a); return a.map(v => v / l); }};
const smooth = w => { const x = Math.max(0, Math.min(1, w)); return x * x * (3 - 2 * x); };
const ramp = (w, a, b) => smooth((w - a) / (b - a));
// quaternions [re, i, j, k]
function qmul(p, q){ const [a, b, c, d] = p, [e, f, g, h] = q; return [a * e - b * f - c * g - d * h, a * f + b * e + c * h - d * g, a * g - b * h + c * e + d * f, a * h + b * g - c * f + d * e]; }
const qconj = q => [q[0], -q[1], -q[2], -q[3]], qN = q => q.reduce((s, v) => s + v * v, 0);
function qrot(q, v){ const u = [q[1], q[2], q[3]], t = v3.mul(v3.cross(u, v), 2); return v3.add(v3.add(v, v3.mul(t, q[0])), v3.cross(u, t)); }
const qnorm = q => { const l = Math.hypot(...q); return q.map(v => v / l); };
function qexp(w){ const a = Math.hypot(...w); if (a < 1e-15) return [1, w[0] / 2, w[1] / 2, w[2] / 2]; const k = Math.sin(a / 2) / a; return [Math.cos(a / 2), w[0] * k, w[1] * k, w[2] * k]; }
function slerp(a, b, t){ let d = a[0] * b[0] + a[1] * b[1] + a[2] * b[2] + a[3] * b[3]; if (d < 0){ b = b.map(v => -v); d = -d; }
  if (d > 0.9995) return qnorm(a.map((v, i) => v + t * (b[i] - v))); const th = Math.acos(d), s = Math.sin(th); return a.map((v, i) => (Math.sin((1 - t) * th) * v + Math.sin(t * th) * b[i]) / s); }

// ---------------------------------------------------------------- the fold (keyframes of jitterbug_fold.json, joints shut by Gauss-Newton)
const FOLD = D.fold, SIGNS = FOLD.signs;
const octaCorners = e => [[0, 0, e[2]], [e[0], 0, 0], [0, e[1], 0]];
function triCorners(e, P){ const c0 = e.map(v => v / 3); return octaCorners(e).map(p => v3.add(P.c, qrot(P.q, v3.sub(p, c0)))); }
const HALF = {'1,1,1': [1, 0, 0, 0], '1,-1,-1': [0, 1, 0, 0], '-1,1,-1': [0, 0, 1, 0], '-1,-1,1': [0, 0, 0, 1]};
function stage1Poses(fr){ const [o, E] = FOLD.free; return SIGNS.map(e => { const odd = e[0] * e[1] * e[2] < 0, f = odd ? fr[0] : fr[1], g = e.map((v, i) => v * (odd ? o : E)[i]), h = HALF[g.join()];
  return {q: qnorm(qmul(qmul(h, f.slice(0, 4)), [h[0], -h[1], -h[2], -h[3]])), c: g.map((v, i) => v * f[4 + i])}; }); }
const stage2Poses = fr => fr.map(f => ({q: qnorm(f.slice(0, 4)), c: f.slice(4)}));
const JOINTS = []; SIGNS.forEach((e, i) => { if (e[0] * e[1] * e[2] < 0) [0, 1, 2].forEach(c => { const f = e.slice(); f[c] = -f[c]; JOINTS.push([i, SIGNS.findIndex(s => s.join() === f.join()), c]); }); });
function jointGap(P){ const C = SIGNS.map((e, i) => triCorners(e, P[i])); return Math.max(...JOINTS.map(([i, j, c]) => v3.norm(v3.sub(C[i][c], C[j][c])))); }
function shutJoints(P, iters){ let gap = jointGap(P);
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
        return {q: qnorm(qmul(qexp(x.slice(0, 3)), p.q)), c: v3.add(p.c, x.slice(3))}; });
      const g = jointGap(Q); if (isFinite(g) && g < gap){ best = Q; gap = g; break; } }
    if (!best) break; P = best; }
  return P; }
function foldAt(stage, t){ // stage 1 (octahedron, t = 0, to tetrahedron, t = 1) or 2 (tetrahedron to stack); t in [0, 1]
  const F = stage === 1 ? FOLD.s1 : FOLD.s2, pose = stage === 1 ? stage1Poses : stage2Poses, n = F.length, x = Math.min(n - 1, Math.max(0, t * (n - 1))), k = Math.min(n - 2, Math.floor(x)), w = x - k;
  const A = pose(F[k]), B = pose(F[k + 1]), P = shutJoints(A.map((a, i) => ({q: slerp(a.q, B[i].q, w), c: a.c.map((v, j) => v + w * (B[i].c[j] - v))})), 6);
  return {tris: SIGNS.map((e, i) => ({e, T: triCorners(e, P[i])})), gap: jointGap(P)}; }
const STACK = foldAt(2, 1).tris.find(t => t.e.every(v => v < 0)).T;          // the stacked triangle: the bottom face's odd triangle (−,−,−)
const G0 = [0, 1, 2].map(i => (STACK[0][i] + STACK[1][i] + STACK[2][i]) / 3);
const TA = v3.mul(v3.sub(STACK[0], STACK[2]), 0.5), TV = v3.sub(STACK[1], v3.mul(v3.add(STACK[0], STACK[2]), 0.5));
const EX = v3.unit(TA), EY = v3.unit(TV), EN = v3.unit(v3.cross(EX, EY));

// ---------------------------------------------------------------- the flow, backwards (the record's H = (3I − B)D at the chosen level)
const RIC = D.ricci; let LEV = RIC.levels.find(l => l.q === 167);
const JT = 1; // flow time in units of the slowest mode's time 1/λ₁: amplitude e^(−JT (1 − p)/p) as the chapter runs p: 0 → 1
const back = (p, rate) => p <= 0 ? 0 : p >= 1 ? 1 : Math.exp(-rate * JT * (1 - p) / p);
function flowCorners(fb, fh){ const base = v3.sub(G0, v3.mul(TV, fh / 3)); return [v3.add(base, v3.mul(TA, fb)), v3.add(G0, v3.mul(TV, 2 * fh / 3)), v3.sub(base, v3.mul(TA, fb))]; }

// ---------------------------------------------------------------- the spheres
const R2 = Math.SQRT2;
const EIS = [0, 1, 2, 3, 4, 5].map(k => [Math.cos(k * Math.PI / 3), Math.sin(k * Math.PI / 3)]);         // the 6 Eisenstein units on S¹
const UNITS = []; for (let k = 0; k < 4; k++) for (const s of [1, -1]){ const v = [0, 0, 0, 0]; v[k] = s; UNITS.push(v); }
for (let m = 0; m < 16; m++) UNITS.push([0, 1, 2, 3].map(b => (m >> b & 1 ? -0.5 : 0.5)));                 // the 24 Hurwitz units on S³
const I4 = [0, 1, 0, 0], hopf2 = q => qmul(qmul(q, I4), qconj(q)).slice(1).map(v => Math.round(v * 1e9) / 1e9);
const FIB3 = []; UNITS.forEach(q => { const h = hopf2(q).join(); let f = FIB3.find(x => x.key === h); if (!f) FIB3.push(f = {key: h, base: hopf2(q), qs: []}); f.qs.push(q); });
// the pole of the stereographic picture: off the 6 fibre circles, chosen to keep the picture small
const circlePts = q => Array.from({length: 97}, (_, i) => { const t = 2 * Math.PI * i / 96; return qmul(q, [Math.cos(t), Math.sin(t), 0, 0]); });
function frameOf(p){ const B = [p], E4 = [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]];
  for (const e of E4){ let v = e.slice(); B.forEach(b => { const d = v.reduce((s, x, i) => s + x * b[i], 0); v = v.map((x, i) => x - d * b[i]); }); const l = Math.hypot(...v); if (l > 1e-6 && B.length < 4) B.push(v.map(x => x / l)); }
  return B; }
const stereo = (B, q) => { const d = 1 - q.reduce((s, x, i) => s + x * B[0][i], 0); return [1, 2, 3].map(k => q.reduce((s, x, i) => s + x * B[k][i], 0) / d); };
const POLE = (() => { let seed = 7, best = null; const rnd = () => (seed = (seed * 48271) % 2147483647) / 2147483647;
  for (let t = 0; t < 300; t++){ const p = qnorm([rnd() - 0.5, rnd() - 0.5, rnd() - 0.5, rnd() - 0.5]), B = frameOf(p);
    const r = Math.max(...FIB3.flatMap(f => circlePts(f.qs[0]).map(q => v3.norm(stereo(B, q))))); if (!best || r < best.r) best = {B, r}; }
  return best; })();
// S⁷: the 240 roots of E₈ as Hurwitz pairs (a, b), N(a) + N(b) = 2 (hopf_e8/HopfE8.lean), and their Coxeter-plane picture
const HUR2 = []; { const hv = [-2, -1.5, -1, -0.5, 0, 0.5, 1, 1.5, 2];
  for (const a of hv) for (const b of hv) for (const c of hv) for (const d of hv){ const q = [a, b, c, d], par = q.map(x => Math.round(2 * x) & 1); if (par.every(x => x === par[0]) && Math.abs(qN(q) - 2) < 1e-9) HUR2.push(q); } }
const ROOTS = HUR2.map(x => x.concat([0, 0, 0, 0])).concat(HUR2.map(x => [0, 0, 0, 0].concat(x)));
UNITS.forEach(u => UNITS.forEach(v => { if (Math.round(qN(u.map((x, i) => x - v[i]))) % 2 === 0) ROOTS.push(u.concat(v)); }));
const hopf4 = r => { const a = r.slice(0, 4), b = r.slice(4); return [qN(a) - qN(b)].concat(qmul(a, qconj(b)).map(v => 2 * v)).map(v => Math.round(v * 1e9) / 1e9).join(); };
const FIB7 = []; ROOTS.forEach(r => { const k = hopf4(r); let i = FIB7.indexOf(k); if (i < 0){ FIB7.push(k); i = FIB7.length - 1; } r.fib = i; });
const COX = (() => { // simple roots for a generic functional, the Coxeter element, and its invariant planes at angles 2π/30 and 2π·7/30
  const f = [1, 0.31, 0.173, 0.0727, 0.0219, 0.00813, 0.00271, 0.00097], key = r => r.map(v => Math.round(v * 4)).join(), all = new Set(ROOTS.map(key));
  const pos = ROOTS.filter(r => r.reduce((s, v, i) => s + v * f[i], 0) > 0), simple = pos.filter(a => !pos.some(b => b !== a && all.has(key(a.map((v, i) => v - b[i]))) && a.map((v, i) => v - b[i]).reduce((s, v, i) => s + v * f[i], 0) > 0));
  let W = Array.from({length: 8}, (_, i) => Array.from({length: 8}, (_, j) => +(i === j)));
  simple.forEach(a => { const n = a.reduce((s, v) => s + v * v, 0), S = Array.from({length: 8}, (_, i) => Array.from({length: 8}, (_, j) => +(i === j) - 2 * a[i] * a[j] / n));
    W = W.map(row => S[0].map((_, j) => row.reduce((s, v, k) => s + v * S[k][j], 0))); });
  const plane = m => { const c = Math.cos(2 * Math.PI * m / 30), W2 = W.map(row => W[0].map((_, j) => row.reduce((s, v, k) => s + v * W[k][j], 0)));
    const M = W2.map((row, i) => row.map((v, j) => v - 2 * c * W[i][j] + (i === j ? 1 : 0))), A = M.map(r => r.slice()), piv = [];
    let rr = 0; for (let col = 0; col < 8 && rr < 8; col++){ let p = rr; for (let i = rr + 1; i < 8; i++) if (Math.abs(A[i][col]) > Math.abs(A[p][col])) p = i;
      if (Math.abs(A[p][col]) < 1e-9) continue; [A[rr], A[p]] = [A[p], A[rr]]; const d = A[rr][col]; A[rr] = A[rr].map(v => v / d);
      for (let i = 0; i < 8; i++) if (i !== rr){ const g = A[i][col]; if (g) A[i] = A[i].map((v, j) => v - g * A[rr][j]); } piv.push(col); rr++; }
    const free = [...Array(8).keys()].filter(c2 => !piv.includes(c2)), basis = free.map(fc => { const v = new Array(8).fill(0); v[fc] = 1; piv.forEach((pc, i) => { v[pc] = -A[i][fc]; }); return v; });
    const out = []; basis.forEach(b => { let v = b.slice(); out.forEach(o => { const d = v.reduce((s, x, i) => s + x * o[i], 0); v = v.map((x, i) => x - d * o[i]); }); const l = Math.hypot(...v); out.push(v.map(x => x / l)); });
    return out; };
  const mm = (A, B) => A.map(row => B[0].map((_, j) => row.reduce((s2, v, k) => s2 + v * B[k][j], 0)));
  let W6 = W; for (let k = 1; k < 6; k++) W6 = mm(W6, W); let W24 = W6; for (let k = 1; k < 4; k++) W24 = mm(W24, W6);
  const Gm = W6.map((row, i) => row.map((v, j) => v + W24[i][j])), Gres = Math.max(...mm(Gm, Gm).map((row, i) => row.map((v, j) => Math.abs(v + Gm[i][j] - (i === j ? 1 : 0)))).flat());   // G² + G − 1 = 0
  const P1 = plane(1), P7 = plane(7), xy = ROOTS.map(r => [r.reduce((s, v, i) => s + v * P1[0][i], 0), r.reduce((s, v, i) => s + v * P1[1][i], 0), r.reduce((s, v, i) => s + v * P7[0][i], 0)]);
  const coords = ROOTS.map(r => [P1[0], P1[1], P7[0], P7[1]].map(u => r.reduce((s, v, i) => s + v * u[i], 0)));   // in the two planes
  const rad = [...new Set(xy.map(p => Math.hypot(p[0], p[1]).toFixed(6)))].map(Number).sort((a, b) => a - b), rmax = rad[rad.length - 1];
  const rings = rad.map(r0 => xy.filter(p => Math.abs(Math.hypot(p[0], p[1]) - r0) < 1e-5).length);
  const gOn = u => Gm.map(row => row.reduce((s2, v, k) => s2 + v * u[k], 0)).reduce((s2, v, k) => s2 + v * u[k], 0);   // G on a unit vector of a plane
  const radW = [...new Set(coords.map(c => Math.hypot(c[2], c[3]).toFixed(6)))].map(Number).sort((a, b) => a - b);
  const iu = coords.map(c => rad.findIndex(r0 => Math.abs(Math.hypot(c[0], c[1]) - r0) < 1e-5)), iw = coords.map(c => radW.findIndex(r0 => Math.abs(Math.hypot(c[2], c[3]) - r0) < 1e-5));
  const perm = rad.map((_, k) => [...new Set(iw.filter((_, r) => iu[r] === k))]);
  return {simple: simple.length, kernel: [P1.length, P7.length], xy: xy.map(p => p.map(v => v / rmax)), coords: coords.map(c => c.map(v => v / rmax)), rings, rad,
    radW: radW.map(r0 => r0 / rmax), iu, iw, perm, Gres, gU: gOn(P1[0]), gW: gOn(P7[0])}; })();
// the 3D shadow of S⁷ at angle β: axes cos β u₁ + sin β w₁, cos β u₂ + sin β w₂, −sin β u₁ + cos β w₁ (u: the plane at 2π/30, w: at 2π·7/30);
// β = 0 is the Coxeter plane with depth along w₁
let BETA = 0;
const s7xyz = c => { const cb = Math.cos(BETA), sb = Math.sin(BETA); return [cb * c[0] + sb * c[2], cb * c[1] + sb * c[3], -sb * c[0] + cb * c[2]]; };
const nearest = (P, dist) => { let d0 = Infinity; P.forEach((p, i) => P.forEach((q, j) => { if (i < j) d0 = Math.min(d0, dist(p, q)); })); return {d0, count: P.filter((q, j) => j > 0 && Math.abs(dist(P[0], q) - d0) < 1e-9).length}; };
const d4 = (p, q) => Math.hypot(...p.map((v, i) => v - q[i]));
const NEAR = {s1: nearest(EIS, d4), s3: nearest(UNITS, d4), s7: nearest(ROOTS, d4)};
// the labels: the points made by adding corners, in F₂^m (the Cayley-Dickson units of C, H, O)
function dimCodeLabels(m){ return m === 3 ? ['100', '010', '001', '110', '011', '101', '111'] : m === 2 ? ['10', '', '01', '', '', '', '11'] : ['', '', '', '', '', '', '1']; }
const CDNAME = {1: {1: 'i'}, 2: {2: 'i', 1: 'j', 3: 'k'}, 3: {}};

// ---------------------------------------------------------------- the jitterbug's formula (twist 0 to 1 on the levels page)
function jitTris(x){ const y = (x + Math.sqrt(4 - 3 * x * x)) / 2, out = [];
  for (const e of SIGNS) out.push({e, T: [[0, e[1] * x, e[2] * y], [e[0] * y, 0, e[2] * x], [e[0] * x, e[1] * y, 0]]}); return {tris: out, x, y}; }

// equal corner travel per eased step in the fold and jitterbug chapters: the path length of the 12 corners against the parameter
const ARC = {};
function arcOf(kind){ if (ARC[kind]) return ARC[kind]; const odd = SIGNS.filter(e => e[0] * e[1] * e[2] < 0), ts = [], A = [0]; let prev = null;
  for (let i = 0; i <= 160; i++){ const t = i / 160, tris = kind === 'jit' ? jitTris(t).tris : foldAt(kind, t).tris, pts = odd.flatMap(e => tris.find(x => x.e.join() === e.join()).T);
    if (prev) A.push(A[A.length - 1] + pts.reduce((s2, p, k) => s2 + v3.norm(v3.sub(p, prev[k])), 0)); ts.push(t); prev = pts; }
  return (ARC[kind] = {ts, A}); }
function tOf(kind, frac){ const {ts, A} = arcOf(kind), a = frac * A[A.length - 1]; let lo = 0, hi = A.length - 1;
  while (hi - lo > 1){ const m = (lo + hi) >> 1; if (A[m] <= a) lo = m; else hi = m; } const da = A[hi] - A[lo]; return ts[lo] + (da > 1e-15 ? (a - A[lo]) / da : 0) * (ts[hi] - ts[lo]); }

// ---------------------------------------------------------------- the timeline
const CH = [
  {id: '1', title: '1', sub: 'the dot: the real unit, where every label grows from', dur: 3},
  {id: 'C', title: 'C: the circle', sub: 'S¹ around the dot, with the 6 Eisenstein units: the integer points of the jitterbug curve x² − xy + y² = 1', dur: 5},
  {id: 'flow', title: 'H, then O: the flow backwards', sub: 'both modes grow at once: the base (λ₁) opens the line, ends i = 10, j = 01, middle k = 11; the apex (λ₂, faster forward, so it lags) rises into the triangle, whose 7 Fano points are the octonion units; the hole grows S¹ → S² → S³ → S⁷', dur: 16},
  {id: 'stack', title: 'the stack opens', sub: 'the 8 triangles stacked on one face open to the tetrahedron (the computed joint-shut path, backwards)', dur: 6},
  {id: 'tetra', title: 'the tetrahedron opens', sub: 'to the octahedron, keeping the three half-turns (the computed path, backwards)', dur: 6},
  {id: 'jit', title: 'the jitterbug', sub: 'Fuller’s formula: octahedron, icosahedron, cuboctahedron, whose 12 points kiss S²', dur: 8}];
let acc = 0; CH.forEach(c => { c.t0 = acc; acc += c.dur; c.t1 = acc; }); const TOTAL = acc;
function chapterAt(T){ const c = CH.find(c => T < c.t1) || CH[CH.length - 1]; return {c, p: Math.max(0, Math.min(1, (T - c.t0) / c.dur))}; }
function sceneAt(T){ // the shape at time T
  const {c, p} = chapterAt(T), e = smooth(p);
  if (c.id === '1' || c.id === 'C') return {kind: 'flow', P: flowCorners(0, 0), fb: 0, fh: 0, c, p};
  if (c.id === 'flow'){ const t = e <= 0 ? Infinity : 1.4 * (1 - e) / e, fb = Math.exp(-t), fh = Math.exp(-t * LEV.lam2 / LEV.lam1); return {kind: 'flow', P: flowCorners(fb, fh), fb, fh, t, c, p}; }
  if (c.id === 'stack'){ const F = foldAt(2, tOf(2, 1 - e)); return {kind: 'fold', tris: F.tris, gap: F.gap, c, p}; }
  if (c.id === 'tetra'){ const F = foldAt(1, tOf(1, 1 - e)); return {kind: 'fold', tris: F.tris, gap: F.gap, c, p}; }
  const J = jitTris(tOf('jit', e)); return {kind: 'jit', tris: J.tris, x: J.x, y: J.y, c, p}; }
function holeCentre(T){ const {c, p} = chapterAt(T); if (['1', 'C', 'flow'].includes(c.id)) return G0; if (c.id === 'stack') return v3.mul(G0, 1 - 0.5 * smooth(p));
  if (c.id === 'tetra') return v3.mul(G0, 0.5 * (1 - smooth(p))); return [0, 0, 0]; }

// ---------------------------------------------------------------- view and controls
const YAW0 = -Math.PI / 4, PITCH0 = Math.asin(1 / Math.sqrt(3));   // face-on to the triangle's plane, normal (1, 1, 1)/√3
let TNOW = 0, RUN = 0, LAST = 0, SPEED = 1, YAW = YAW0, PITCH = PITCH0, ZOOM = 1, DRAG = null, OPT = {edge: true, lab: true, hole: true, fib: true, trace: false, rot: true};
let HOLE = 'auto', COLOR = 'rings';
const cv = $('cv'), W = 960, H = 600;
function setup(){ const dpr = Math.min(2, window.devicePixelRatio || 1); cv.width = W * dpr; cv.height = H * dpr; const g = cv.getContext('2d'); g.setTransform(dpr, 0, 0, dpr, 0, 0); return g; }
const G = setup();
function viewScale(T){ const {c, p} = chapterAt(T); const s = {1: 330, C: 330, flow: 320, stack: 210, tetra: 160, jit: 150}[c.id], n = {1: 330, C: 320, flow: 210, stack: 160, tetra: 150, jit: 150}[c.id]; return (s + (n - s) * smooth(p)) * ZOOM; }
function projector(T){ const S = viewScale(T), tc = holeCentre(T), cy = Math.cos(YAW), sy = Math.sin(YAW), cp = Math.cos(PITCH), sp = Math.sin(PITCH);
  return p => { const d = v3.sub(p, tc), X1 = cy * d[0] + sy * d[2], Z1 = -sy * d[0] + cy * d[2], Y2 = cp * d[1] - sp * Z1, Z2 = sp * d[1] + cp * Z1; return [W / 2 + S * X1, H / 2 + 20 - S * Y2, Z2]; }; }
// the trace: the 12 corners (corner c of each odd triangle) over the whole timeline, sampled once per level
let TRACE = null;
function traceData(){ if (TRACE && TRACE.q === LEV.q) return TRACE; const odd = SIGNS.filter(e => e[0] * e[1] * e[2] < 0), ts = [], P = Array.from({length: 12}, () => []);
  for (let T = 0; T <= TOTAL + 1e-9; T += 0.05){ const S = sceneAt(Math.min(T, TOTAL - 1e-9)); ts.push(T);
    const pts = S.kind === 'flow' ? odd.flatMap(() => S.P) : odd.flatMap(e => S.tris.find(t => t.e.join() === e.join()).T); pts.forEach((p, k) => P[k].push(p)); }
  return (TRACE = {q: LEV.q, ts, P}); }

function draw(){
  const T = TNOW, S = sceneAt(T), pr = projector(T), g = G, ink = cssv('--ink'), muted = cssv('--muted'), live = cssv('--live'), accent = cssv('--accent');
  g.fillStyle = cssv('--panel'); g.fillRect(0, 0, W, H);
  const path = (pts, close) => { g.beginPath(); pts.forEach((q, i) => i ? g.lineTo(q[0], q[1]) : g.moveTo(q[0], q[1])); if (close) g.closePath(); };
  // trace
  if (OPT.trace){ const tr = traceData(); let n = 0; while (n < tr.ts.length && tr.ts[n] <= T + 1e-9) n++;
    if (n > 1){ g.lineWidth = 1.2; g.globalAlpha = 0.55; tr.P.forEach((pts, k) => { g.strokeStyle = GAUGE[k % 3]; path(pts.slice(0, n).map(pr)); g.stroke(); }); g.globalAlpha = 1; } }
  // the hole
  const {c, p} = chapterAt(T), hc = holeCentre(T), hole = [];
  if (OPT.hole) drawHole(g, pr, c.id, p, hc, path, hole);
  // the shape
  g.font = '12px ui-monospace, SFMono-Regular, Menlo, monospace'; g.textAlign = 'center'; g.textBaseline = 'middle';
  let m = 0;
  if (S.kind === 'flow'){
    const [P0, P1, P2] = S.P, Q = S.P.map(pr), hgt = S.fh * v3.norm(TV), base = 2 * S.fb * v3.norm(TA);
    m = base < 0.01 ? 1 : hgt < 0.1 * base ? 2 : 3;
    if (base >= 0.01 && OPT.edge){ g.strokeStyle = ink; g.lineWidth = 2; path(Q, true); g.stroke(); }
    if (base >= 0.01){ g.globalAlpha = 0.12 * Math.min(1, hgt / (0.3 * base)); g.fillStyle = accent; path(Q, true); g.fill(); g.globalAlpha = 1; }
    if (m === 3){
      if (OPT.edge){ const mid = (a, b) => v3.mul(v3.add(a, b), 0.5); g.setLineDash([4, 4]); g.strokeStyle = muted; g.lineWidth = 1; [[P0, mid(P1, P2)], [P1, mid(P0, P2)], [P2, mid(P0, P1)]].forEach(([a, b]) => { path([pr(a), pr(b)]); g.stroke(); }); g.setLineDash([]); } }
    const mid = (a, b) => v3.mul(v3.add(a, b), 0.5), pts = [P0, P1, P2, mid(P0, P1), mid(P1, P2), mid(P0, P2), G0], Qp = pts.map(pr), labs = dimCodeLabels(m);
    if (m >= 2) [3, 4, 5].forEach(i => { if (labs[i] || m === 3){ g.fillStyle = muted; g.beginPath(); g.arc(Qp[i][0], Qp[i][1], 3.4, 0, 2 * Math.PI); g.fill(); } });
    g.fillStyle = live; g.beginPath(); g.arc(Qp[6][0], Qp[6][1], m === 1 ? 7 : 5, 0, 2 * Math.PI); g.fill();
    if (m >= 2) [0, 1, 2].forEach(i => { if (i === 1 && hgt < 0.02) return; g.fillStyle = GAUGE[i]; g.beginPath(); g.arc(Qp[i][0], Qp[i][1], 6, 0, 2 * Math.PI); g.fill(); });
    if (OPT.lab){ const gs = pr(G0); Qp.forEach((q, i) => { if (!labs[i]) return; let dx = q[0] - gs[0], dy = q[1] - gs[1], l = Math.hypot(dx, dy); if (l < 1){ dx = 0.7; dy = 0.7; l = 1; }
      const bits = parseInt(labs[i], 2), name = m === 3 ? `e${bits}` : (CDNAME[m][bits] || ''), x = q[0] + dx / l * 24, y = q[1] + dy / l * 24;
      g.fillStyle = i === 6 ? live : muted; g.fillText(labs[i], x, y - 7); g.fillStyle = ink; g.fillText(name, x, y + 7); }); }
  } else {
    const tris = S.tris.map(t => ({...t, Q: t.T.map(pr)})).sort((a, b) => (a.Q[0][2] + a.Q[1][2] + a.Q[2][2]) - (b.Q[0][2] + b.Q[1][2] + b.Q[2][2]));
    tris.forEach(t => { const odd = t.e[0] * t.e[1] * t.e[2] < 0; g.globalAlpha = 0.16; g.fillStyle = odd ? accent : ink; path(t.Q, true); g.fill(); g.globalAlpha = 1;
      if (OPT.edge){ g.strokeStyle = ink; g.lineWidth = 1.4; path(t.Q, true); g.stroke(); }
      t.Q.forEach((q, ci) => { g.fillStyle = GAUGE[ci]; g.beginPath(); g.arc(q[0], q[1], 4.5, 0, 2 * Math.PI); g.fill(); }); });
    m = 3; }
  const now = performance.now(); if (!RUN || now - LASTUI > 150 || c.id !== LASTCH){ LASTUI = now; LASTCH = c.id; $('chap').innerHTML = `${esc(c.title)} <small>${esc(c.sub)}</small>`; facts(S, m, hole); syncUI(); } }
let LASTUI = 0, LASTCH = '';

function drawHole(g, pr, id, p, hc, path, info){
  const rH = 0.42, live = cssv('--live'), muted = cssv('--muted'), ink = cssv('--ink');
  const ring = (r, a, b, n = 96) => Array.from({length: n + 1}, (_, i) => { const t = 2 * Math.PI * i / n; return pr(v3.add(hc, v3.add(v3.mul(a, r * Math.cos(t)), v3.mul(b, r * Math.sin(t))))); });
  const dots = (P, col, r = 3.2) => P.forEach((q, i) => { g.fillStyle = Array.isArray(col) ? col[i] : col; g.beginPath(); g.arc(q[0], q[1], r, 0, 2 * Math.PI); g.fill(); });
  // S¹: the circle in the triangle's plane, with the 6 Eisenstein units
  let s1, sweep, a3, a7, a2end, showS12;
  if (HOLE === 'auto'){ s1 = id === 'C' ? smooth(p / 0.6) : id === '1' ? 0 : 1; sweep = id === 'flow' ? ramp(p, 0.04, 0.26) : ['1', 'C'].includes(id) ? 0 : 1;
    a3 = id === 'flow' ? ramp(p, 0.28, 0.45) * (1 - ramp(p, 0.58, 0.78)) : 0; a7 = id === 'flow' ? ramp(p, 0.6, 0.8) : ['stack', 'tetra'].includes(id) ? 1 : id === 'jit' ? 1 - ramp(p, 0.45, 0.85) : 0;
    a2end = id === 'jit' ? ramp(p, 0.6, 1) : 0; showS12 = ['C', 'flow'].includes(id); }
  else { s1 = 1; sweep = HOLE === 'S1' ? 0 : 1; a3 = HOLE === 'S3' ? 1 : 0; a7 = HOLE === 'S7' ? 1 : 0; a2end = 0; showS12 = HOLE !== 'S7'; }
  if (s1 > 0 && a7 < 0.99 && showS12){
    const alpha = (1 - a3 * 0.8) * (1 - a7);
    g.globalAlpha = alpha; g.strokeStyle = live; g.lineWidth = 1.8; path(ring(rH * s1, EX, EY), true); g.stroke();
    if (sweep > 0){ g.lineWidth = 1; g.strokeStyle = muted; for (let k = 1; k < 8; k++){ const ph = k * Math.PI / 8 * sweep, b = v3.add(v3.mul(EY, Math.cos(ph)), v3.mul(EN, Math.sin(ph))); path(ring(rH, EX, b), true); g.stroke(); }
      for (let k = 1; k < 4; k++){ const z = Math.cos(k * Math.PI / 4), r = Math.sqrt(1 - z * z); if (sweep > 0.5){ g.globalAlpha = alpha * (sweep - 0.5) * 2; path(Array.from({length: 97}, (_, i) => { const t = 2 * Math.PI * i / 96; return pr(v3.add(hc, v3.add(v3.mul(EN, rH * z), v3.add(v3.mul(EX, rH * r * Math.cos(t)), v3.mul(EY, rH * r * Math.sin(t)))))); }), true); g.stroke(); g.globalAlpha = alpha; } } }
    const nu = HOLE === 'auto' && id === 'C' ? Math.floor(1 + 6 * Math.min(1, p / 0.8)) : 6;
    dots(EIS.slice(0, Math.min(6, nu)).map(([x, y]) => pr(v3.add(hc, v3.add(v3.mul(EX, rH * s1 * x), v3.mul(EY, rH * s1 * y))))), live, 4);
    if (sweep > 0.3){ g.globalAlpha = alpha * ramp(sweep, 0.3, 1); dots(FIB3.map(f => pr(v3.add(hc, v3.add(v3.mul(EX, rH * f.base[0]), v3.add(v3.mul(EY, rH * f.base[1]), v3.mul(EN, rH * f.base[2])))))), FIB3.map((_, i) => HUE10[i]), 4.5); }
    g.globalAlpha = 1;
    info.s = sweep > 0.99 ? (a3 > 0.5 ? 'S³' : 'S²') : 'S¹'; }
  // S³: the 24 Hurwitz units stereographically, on the 6 Hopf circles over the octahedron
  if (a3 > 0.01){ const sc = rH * 1.25 / POLE.r, pt = q => { const s = stereo(POLE.B, q); return pr(v3.add(hc, [s[0] * sc, s[1] * sc, s[2] * sc])); };
    g.globalAlpha = a3; if (OPT.fib) FIB3.forEach((f, i) => { g.strokeStyle = HUE10[i]; g.lineWidth = 1.4; path(circlePts(f.qs[0]).map(pt), true); g.stroke(); });
    dots(UNITS.map(pt), UNITS.map(q => HUE10[FIB3.findIndex(f => f.qs.includes(q))]), 3.6); g.globalAlpha = 1; if (a3 > 0.5) info.s = 'S³'; }
  // S⁷: the 240 roots in the Coxeter plane (8 rings of 30), depth from the plane at 2π·7/30, coloured by the 10 Hopf fibres
  if (a7 > 0.01){ const sc = 0.5 + 0.35 * (['stack', 'tetra', 'jit'].includes(id) ? 1 : 0), M = COX.coords.map(c => { const q = s7xyz(c); return pr(v3.add(hc, v3.add(v3.mul(EX, q[0] * sc), v3.add(v3.mul(EY, q[1] * sc), v3.mul(EN, q[2] * sc))))); });
    const ringA = Math.pow(Math.cos(BETA), 6); if (ringA > 0.02){ g.globalAlpha = a7 * 0.35 * ringA; g.strokeStyle = muted; g.lineWidth = 0.8; COX.rad.forEach(r0 => { path(ring(r0 / COX.rad[COX.rad.length - 1] * sc * Math.abs(Math.cos(BETA)), EX, EY), true); g.stroke(); }); }
    const ringB = Math.pow(Math.sin(BETA), 6); if (ringB > 0.02){ g.globalAlpha = a7 * 0.35 * ringB; g.strokeStyle = muted; g.lineWidth = 0.8; COX.radW.forEach(r0 => { path(ring(r0 * sc * Math.abs(Math.sin(BETA)), EX, EY), true); g.stroke(); }); }
    g.globalAlpha = a7; dots(M, ROOTS.map((r, k) => COLOR === 'rings' ? RING8[COX.iu[k]] : COLOR === 'fibres' ? HUE10[r.fib] : live), 2.6); g.globalAlpha = 1; if (a7 > 0.5) info.s = 'S⁷'; }
  // S² again at the end: the sphere of radius √2 through the cuboctahedron's 12 vertices
  if (a2end > 0.01){ g.globalAlpha = a2end * 0.6; g.strokeStyle = live; g.lineWidth = 1; for (let k = 0; k < 6; k++){ const ph = k * Math.PI / 6, b = [Math.cos(ph), 0, Math.sin(ph)]; path(ring(R2, [0, 1, 0], b), true); g.stroke(); }
    g.globalAlpha = 1; if (a2end > 0.5) info.s = 'S² (the 12 kissing points)'; }
}

function facts(S, m, hole){
  const {c, p} = chapterAt(TNOW), L = LEV, cd = {1: 'C (one imaginary unit, i)', 2: 'H (i, j, k)', 3: 'O (seven imaginary units on the Fano points)'}[m];
  let shape = '';
  if (S.kind === 'flow') shape = `<span>flow, backwards</span><b>level q = ${L.q}: λ₁ = ${L.lam1}, λ₂ = ${L.lam2} (λ₂/λ₁ = ${(L.lam2 / L.lam1).toFixed(3)}); base amplitude ${S.fb.toFixed(4)}, apex ${S.fh.toFixed(4)}</b>
      <span>the shape</span><b>${m === 1 ? 'a point' : m === 2 ? 'a line' : 'a triangle'}: labels in F₂${m === 3 ? '³' : m === 2 ? '²' : ''}, the imaginary units of ${cd}</b>`;
  else if (S.kind === 'fold') shape = `<span>the fold, backwards</span><b>${c.id === 'stack' ? 'stack → tetrahedron' : 'tetrahedron → octahedron'}; largest joint gap this frame ${S.gap.toExponential(1)} (struts √2); a computed path, one of many, with crossings</b>`;
  else shape = `<span>the jitterbug</span><b>x = ${S.x.toFixed(4)}, y = ${S.y.toFixed(4)}, y/x = ${S.x > 1e-6 ? (S.y / S.x).toFixed(4) : '∞'}${Math.abs(S.y / Math.max(S.x, 1e-9) - PHI) < 3e-3 ? ': the icosahedron' : S.x > 0.9999 ? ': the cuboctahedron' : ''}; on x² − xy + y² = 1, the Eisenstein norm</b>`;
  $('facts').innerHTML = `<div class="kv"><span>chapter</span><b>${esc(c.title)} (${(100 * p).toFixed(0)}%)</b>${shape}</div>`;
  $('hole').innerHTML = `<div class="kv"><span>the hole</span><b>${esc(hole.s || '—')}</b>
    <span>S¹</span><b>6 Eisenstein units, ${NEAR.s1.count} nearest each at distance ${NEAR.s1.d0.toFixed(4)} (the radius): A₂</b>
    <span>S³</span><b>24 Hurwitz units, ${NEAR.s3.count} nearest each at ${NEAR.s3.d0.toFixed(4)}; ${FIB3.length} Hopf fibres of ${FIB3[0].qs.length} over the octahedron; stereographic from a pole off the fibres (largest radius ${POLE.r.toFixed(3)})</b>
    <span>S⁷</span><b>${ROOTS.length} roots of E₈ as Hurwitz pairs, ${NEAR.s7.count} nearest each at ${NEAR.s7.d0.toFixed(4)}; ${FIB7.length} Hopf fibres of ${ROOTS.filter(r => r.fib === 0).length}; Coxeter plane from ${COX.simple} simple roots: ${COX.rings.length} rings of ${[...new Set(COX.rings)].join(', ')}</b>
    <span>the swap</span><b>G = W⁶ + W²⁴ (W the Coxeter element) satisfies G² + G − 1 = 0 to ${COX.Gres.toExponential(1)}. On the Coxeter plane G = ${COX.gU.toFixed(6)} (1/φ), on the plane at 2π·7/30 G = ${COX.gW.toFixed(6)} (−φ): the two planes lie in the two golden sheets, which sigma swaps. Each quarter turn of β carries the roots to the other sheet: ring k of the first goes to ring ${COX.perm.map((pp, k) => `${k + 1}→${pp.map(x => x + 1).join('/')}`).join(', ')} of the second (colour = the ring in the first sheet). β = ${(((BETA * 180 / Math.PI) % 360) + 360) % 360 | 0}°: ${Math.abs(Math.cos(BETA)) > 0.995 ? 'the 1/φ sheet' : Math.abs(Math.sin(BETA)) > 0.995 ? 'the −φ sheet' : 'between the sheets'}.</b></div>
    <p class="note">The spheres, their points and fibres are computed here; the S³ picture is a stereographic projection and the S⁷ picture is a 3D shadow of ℝ⁸: at β = 0 the Coxeter plane (8 rings of 30) with depth from the second invariant plane, and as β turns (with Turn on, or the slider) the shadow rotates through the second plane, so the roots are not in a plane, only their most symmetric shadow is.</p>`; }

// controls
const tl = $('tl'), playBtn = $('play');
function syncUI(){ tl.value = Math.round(1000 * TNOW / TOTAL); $('beta').value = Math.round((((BETA * 180 / Math.PI) % 360) + 360) % 360); $('betav').textContent = `${$('beta').value}°`; const {c} = chapterAt(TNOW); document.querySelectorAll('#chips button').forEach(b => b.classList.toggle('on', b.dataset.id === c.id)); }
function frame(now){ if (!RUN) return; const dt = Math.min(0.1, (now - LAST) / 1000); LAST = now; TNOW += dt * SPEED; if (TNOW >= TOTAL){ TNOW = TOTAL; RUN = 0; playBtn.textContent = 'Play'; }
  if (OPT.rot){ YAW += dt * 0.12; BETA = (BETA + dt * (Math.PI / 2) / 6) % (2 * Math.PI); } draw(); if (RUN) requestAnimationFrame(frame); }
function play(){ if (RUN){ RUN = 0; playBtn.textContent = 'Play'; return; } if (TNOW >= TOTAL - 1e-6) TNOW = 0; RUN = 1; LAST = performance.now(); playBtn.textContent = 'Pause'; requestAnimationFrame(frame); }
playBtn.addEventListener('click', play);
$('restart').addEventListener('click', () => { TNOW = 0; if (!RUN) draw(); });
tl.addEventListener('input', () => { TNOW = TOTAL * tl.value / 1000; if (!RUN) draw(); });
$('speed').addEventListener('change', e => { SPEED = +e.target.value; });
$('fs').addEventListener('click', () => { const st = $('stage'); if (document.fullscreenElement) document.exitFullscreen(); else if (st.requestFullscreen) st.requestFullscreen(); });
$('chips').innerHTML = CH.map((c, i) => `<button type="button" data-id="${c.id}" title="${esc(c.sub)}">${i + 1}. ${esc(c.title)}</button>`).join('');
document.querySelectorAll('#chips button').forEach(b => b.addEventListener('click', () => { TNOW = CH.find(c => c.id === b.dataset.id).t0; if (!RUN) draw(); }));
[['t-edge', 'edge'], ['t-lab', 'lab'], ['t-hole', 'hole'], ['t-fib', 'fib'], ['t-trace', 'trace'], ['t-rot', 'rot']].forEach(([id, k]) => $(id).addEventListener('click', () => { OPT[k] = !OPT[k]; $(id).classList.toggle('on', OPT[k]); if (!RUN) draw(); }));
$('holesel').addEventListener('change', e => { HOLE = e.target.value; if (!RUN) draw(); });
$('colsel').addEventListener('change', e => { COLOR = e.target.value; if (!RUN) draw(); });
$('beta').addEventListener('input', e => { BETA = +e.target.value * Math.PI / 180; if (!RUN) draw(); });
const lev = $('lev'); lev.innerHTML = RIC.levels.map(l => `<option value="${l.q}">${l.q}${l.q === 167 ? ' (Lean)' : ''}: λ₂/λ₁ = ${(l.lam2 / l.lam1).toFixed(3)}</option>`).join(''); lev.value = 167;
lev.addEventListener('change', () => { LEV = RIC.levels.find(l => l.q === +lev.value); if (!RUN) draw(); });
cv.addEventListener('pointerdown', e => { DRAG = [e.clientX, e.clientY]; cv.setPointerCapture(e.pointerId); cv.style.cursor = 'grabbing'; });
cv.addEventListener('pointermove', e => { if (!DRAG) return; YAW += (e.clientX - DRAG[0]) * 0.01; PITCH = Math.max(-1.55, Math.min(1.55, PITCH + (e.clientY - DRAG[1]) * 0.01)); DRAG = [e.clientX, e.clientY]; if (!RUN) draw(); });
const up = () => { DRAG = null; cv.style.cursor = 'grab'; }; cv.addEventListener('pointerup', up); cv.addEventListener('pointercancel', up);
cv.addEventListener('wheel', e => { e.preventDefault(); ZOOM = Math.max(0.3, Math.min(5, ZOOM * Math.exp(-e.deltaY * 0.0015))); if (!RUN) draw(); }, {passive: false});
cv.addEventListener('dblclick', () => { YAW = YAW0; PITCH = PITCH0; ZOOM = 1; if (!RUN) draw(); });
document.addEventListener('keydown', e => { if (['INPUT', 'SELECT', 'TEXTAREA'].includes(document.activeElement.tagName) && e.key !== ' ') return;
  if (e.key === ' '){ e.preventDefault(); play(); } else if (e.key === 'ArrowRight'){ TNOW = Math.min(TOTAL, TNOW + 0.25); if (!RUN) draw(); } else if (e.key === 'ArrowLeft'){ TNOW = Math.max(0, TNOW - 0.25); if (!RUN) draw(); }
  else if (/^[1-9]$/.test(e.key) && +e.key <= CH.length){ TNOW = CH[+e.key - 1].t0; if (!RUN) draw(); } });
draw();
setTimeout(() => arcOf('jit'), 300); setTimeout(() => arcOf(2), 600); setTimeout(() => arcOf(1), 1200);
