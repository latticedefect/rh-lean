// Quick test (not a receipt), 2026-11-18: run in the console of dag/viewer/unfold.html (it uses the page's ROOTS, E8, dotN, PHI,
// SIGNS8, triCross, v3, R3, DEG). Tom: "it should be one picture ... doing a swap at every step", "the steps are a 1/4 a turn",
// "what does the math give the whole e8 circles but also all the other forms across". Output in unified_checks.out.

// 1. The jitterbug with tetrahedral symmetry: triangle(+,+,+) = (P, CP, C²P), triangle(−,−,−) = (Q, CQ, C²Q), Q = DP, D = diag(1,−1,−1),
//    the rest by sign flips. Every joint is shut by symmetry; the sides are √2 iff P lies on both cylinders of radius √(2/3) around
//    (1,1,1) and (1,−1,−1), i.e. P1 (P2 + P3) = 0: the twist ellipse P = (0, x, y) and the ellipse P = (cos u, sin u/√3, −sin u/√3).
const Cm = p => [p[2], p[0], p[1]];
function tris8(P){ const Q = [P[0], -P[1], -P[2]], A0 = [P, Cm(P), Cm(Cm(P))], B0 = [Q, Cm(Q), Cm(Cm(Q))];
  return SIGNS8.map(e => { const par = e[0] * e[1] * e[2], S = par > 0 ? e : e.map(v => -v); return {e, T: (par > 0 ? A0 : B0).map(v => v.map((c, i) => c * S[i]))}; }); }
const E2 = u => [Math.cos(u * DEG), Math.sin(u * DEG) / R3, -Math.sin(u * DEG) / R3];
const jointErr = tr => Math.max(...tr.flatMap(o => [0, 1, 2].map(j => { const f = o.e.slice(); f[j] = -f[j]; const p = tr.find(q => q.e.join() === f.join()); return v3.norm(v3.sub(o.T[j], p.T[j])); })));
const sideErr = tr => Math.max(...tr.flatMap(o => [[0, 1], [1, 2], [0, 2]].map(([a, b]) => Math.abs(v3.norm(v3.sub(o.T[a], o.T[b])) - Math.SQRT2))));
const crossRuns = () => { const rows = []; let cur = null; for (let i = 0; i <= 3600; i++){ const u = i * 0.1, tr = tris8(E2(u)); let c = 0;
  for (let a = 0; a < 8; a++) for (let b = a + 1; b < 8; b++) if (triCross(tr[a].T, tr[b].T)) c++; if (!cur || cur.c !== c){ if (cur) rows.push(cur); cur = {c, from: u, to: u}; } else cur.to = u; } rows.push(cur); return rows; };

// 2. E₈ in the golden sheets: the shells, the 600-cells, the vertex figure in both sheets
function sheets(){ const W = E8.W, Wp = E8.Wp;
  const plane = m => { const c = Math.cos(2 * Math.PI * m / 30), A = Wp[2].map((row, i) => row.map((v, j) => v - 2 * c * W[i][j] + (i === j ? 1 : 0))), piv = []; let rr = 0;
    for (let col = 0; col < 8 && rr < 8; col++){ let p = rr; for (let i = rr + 1; i < 8; i++) if (Math.abs(A[i][col]) > Math.abs(A[p][col])) p = i; if (Math.abs(A[p][col]) < 1e-9) continue;
      [A[rr], A[p]] = [A[p], A[rr]]; const d = A[rr][col]; A[rr] = A[rr].map(v => v / d); for (let i = 0; i < 8; i++) if (i !== rr){ const gg = A[i][col]; if (gg) A[i] = A[i].map((v, j) => v - gg * A[rr][j]); } piv.push(col); rr++; }
    const free = [...Array(8).keys()].filter(c2 => !piv.includes(c2)), out = [];
    free.map(fc => { const v = new Array(8).fill(0); v[fc] = 1; piv.forEach((pc, i) => { v[pc] = -A[i][fc]; }); return v; }).forEach(b => { let v = b.slice(); out.forEach(o => { const d = dotN(v, o); v = v.map((x, i) => x - d * o[i]); }); const l = Math.hypot(...v); out.push(v.map(x => x / l)); }); return out; };
  const S1 = plane(1).concat(plane(11)), S2 = plane(7).concat(plane(13)), pr = (B, r) => B.map(b => dotN(b, r));
  const P1 = ROOTS.map(r => pr(S1, r)), P2 = ROOTS.map(r => pr(S2, r)), n2 = v => dotN(v, v), dist = (a, b) => Math.hypot(...a.map((x, i) => x - b[i]));
  const inner = ROOTS.map((_, i) => i).filter(i => n2(P1[i]) < 1);
  const nb = i => { const ds = inner.filter(j => j !== i).map(j => [dist(P1[i], P1[j]), j]).sort((a, b) => a[0] - b[0]); return ds.filter(x => Math.abs(x[0] - ds[0][0]) < 1e-6).map(x => x[1]); };
  const v0 = inner[0], N0 = nb(v0), perp = (P, w) => { const u = P[v0], k = dotN(P[w], u) / n2(u); return P[w].map((x, i) => x - k * u[i]); };
  const fig1 = N0.map(j => perp(P1, j)), fig2 = N0.map(j => perp(P2, j)), m1 = Math.min(...fig1.flatMap((p, i) => fig1.map((q, j) => i < j ? dist(p, q) : 9))), tris = [];
  for (let a = 0; a < 12; a++) for (let b = a + 1; b < 12; b++) for (let c = b + 1; c < 12; c++) if ([dist(fig1[a], fig1[b]), dist(fig1[a], fig1[c]), dist(fig1[b], fig1[c])].every(x => Math.abs(x - m1) < 1e-6)) tris.push([a, b, c]);
  const R1 = Math.sqrt(n2(fig1[0])), R2 = Math.sqrt(n2(fig2[0]));
  return {inner: inner.length, ringsInner: [...new Set(inner.map(i => E8.ringU[i] + 1))].sort().join(), ratios: [[1, 2], [3, 6], [4, 7], [5, 8]].map(([a, b]) => (E8.radU[b - 1] / E8.radU[a - 1]).toFixed(6)),
    neighbours: [...new Set(inner.map(i => nb(i).length))], cos: (dotN(P1[v0], P1[N0[0]]) / n2(P1[v0])).toFixed(6), triangles: tris.length,
    edgeR1: (m1 / R1).toFixed(5), edgeR2: [...new Set(tris.flatMap(([a, b, c]) => [dist(fig2[a], fig2[b]), dist(fig2[a], fig2[c]), dist(fig2[b], fig2[c])].map(x => (x / R2).toFixed(5))))], R2overR1: (R2 / R1).toFixed(6)}; }

// 3. E₄ and E₆ at the quarter-turn point i and the sixth-turn point ω; where e^{2πiD/8} closes
const cmul = (a, b) => [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]], cadd = (a, b) => [a[0] + b[0], a[1] + b[1]], cscale = (a, s) => [a[0] * s, a[1] * s];
const sigma = (n, k) => { let s = 0; for (let d = 1; d <= n; d++) if (n % d === 0) s += Math.pow(d, k); return s; };
const Eis = (k, c, tau) => { const q = [Math.exp(-2 * Math.PI * tau[1]) * Math.cos(2 * Math.PI * tau[0]), Math.exp(-2 * Math.PI * tau[1]) * Math.sin(2 * Math.PI * tau[0])]; let qn = [1, 0], s = [1, 0];
  for (let n = 1; n <= 40; n++){ qn = cmul(qn, q); s = cadd(s, cscale(qn, c * sigma(n, k - 1))); } return s; };

({cylinders: {E2joint: Math.max(...[...Array(100).keys()].map(i => jointErr(tris8(E2(i * 3.7))))), E2side: Math.max(...[...Array(100).keys()].map(i => sideErr(tris8(E2(i * 3.7))))),
   crossings: crossRuns().map(r => `${r.c} on [${r.from.toFixed(1)}, ${r.to.toFixed(1)}]`)},
  e8: sheets(), forms: {E4_i: Eis(4, 240, [0, 1]), E6_i: Eis(6, -504, [0, 1]), E4_w: Eis(4, 240, [-0.5, Math.sqrt(3) / 2]), E6_w: Eis(6, -504, [-0.5, Math.sqrt(3) / 2])},
  closes: [...Array(37).keys()].filter(D => Math.abs(Math.cos(2 * Math.PI * D / 8) - 1) < 1e-12)})
