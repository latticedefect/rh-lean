// scripts/unfoldview.js — the script of dag/viewer/unfold.html (inlined by scripts/unfoldview.py; D is the page's data blob).
// Derived only: every panel is computed here from its definition; where a picture needs a choice, the panel says which.
const cssv = v => getComputedStyle(document.documentElement).getPropertyValue(v).trim() || '#888';
const PHI = (1 + Math.sqrt(5)) / 2, R3 = Math.sqrt(3), DEG = Math.PI / 180, GAP = 3 - 2 * Math.SQRT2;
const GAUGE = ['#e0453a', '#2f9e44', '#3b6fe0'];
const HUE10 = ['#e6194b', '#3cb44b', '#ffb000', '#4363d8', '#f58231', '#911eb4', '#42d4f4', '#f032e6', '#9a9a00', '#a0522d'];
const RING8 = ['#2c7bb6', '#00a6ca', '#00ccbc', '#90eb9d', '#f9d057', '#f29e2e', '#e76818', '#d7191c'];
const v3 = {sub: (a, b) => a.map((v, i) => v - b[i]), add: (a, b) => a.map((v, i) => v + b[i]), mul: (a, s) => a.map(v => v * s),
  dot: (a, b) => a.reduce((s, v, i) => s + v * b[i], 0), cross: (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]], norm: a => Math.hypot(...a)};
function qmul(p, q){ const [a, b, c, d] = p, [e, f, g, h] = q; return [a * e - b * f - c * g - d * h, a * f + b * e + c * h - d * g, a * g - b * h + c * e + d * f, a * h + b * g - c * f + d * e]; }
const qconj = q => [q[0], -q[1], -q[2], -q[3]], qN = q => q.reduce((s, v) => s + v * v, 0), qnorm = q => { const l = Math.hypot(...q); return q.map(v => v / l); };
const dotN = (a, b) => a.reduce((s, v, i) => s + v * b[i], 0);
const mmul = (A, B) => A.map(row => B[0].map((_, j) => row.reduce((s, v, k) => s + v * B[k][j], 0)));
const mvec = (A, x) => A.map(row => row.reduce((s, v, k) => s + v * x[k], 0));
const eye = n => Array.from({length: n}, (_, i) => Array.from({length: n}, (_, j) => +(i === j)));
function nullOrtho(A0){ const A = A0.map(r => r.slice()), n = A[0].length, piv = []; let rr = 0;
  for (let col = 0; col < n && rr < A.length; col++){ let p = rr; for (let i = rr + 1; i < A.length; i++) if (Math.abs(A[i][col]) > Math.abs(A[p][col])) p = i; if (Math.abs(A[p][col]) < 1e-9) continue;
    [A[rr], A[p]] = [A[p], A[rr]]; const d = A[rr][col]; A[rr] = A[rr].map(v => v / d); for (let i = 0; i < A.length; i++) if (i !== rr){ const gg = A[i][col]; if (gg) A[i] = A[i].map((v, j) => v - gg * A[rr][j]); } piv.push(col); rr++; }
  const out = []; [...Array(n).keys()].filter(c => !piv.includes(c)).map(fc => { const v = new Array(n).fill(0); v[fc] = 1; piv.forEach((pc, i) => { v[pc] = -A[i][fc]; }); return v; })
    .forEach(b => { let v = b.slice(); out.forEach(o => { const d = dotN(v, o); v = v.map((x, i) => x - d * o[i]); }); const l = Math.hypot(...v); out.push(v.map(x => x / l)); }); return out; }

// a 3D canvas that turns by dragging, zooms by the wheel, resets by double-click
function view3(id, W, H, S, yaw0, pitch0){
  const cv = $(id), dpr = Math.min(2, window.devicePixelRatio || 1); cv.width = W * dpr; cv.height = H * dpr; const g = cv.getContext('2d'); g.setTransform(dpr, 0, 0, dpr, 0, 0);
  const V = {g, W, H, yaw: yaw0, pitch: pitch0, zoom: 1, draw: () => {}};
  V.pr = p => { const cy = Math.cos(V.yaw), sy = Math.sin(V.yaw), cp = Math.cos(V.pitch), sp = Math.sin(V.pitch), X1 = cy * p[0] + sy * p[2], Z1 = -sy * p[0] + cy * p[2], Y2 = cp * p[1] - sp * Z1;
    return [W / 2 + S * V.zoom * X1, H / 2 - S * V.zoom * Y2, sp * p[1] + cp * Z1]; };
  let drag = null;
  cv.addEventListener('pointerdown', e => { drag = [e.clientX, e.clientY]; cv.setPointerCapture(e.pointerId); });
  cv.addEventListener('pointermove', e => { if (!drag) return; V.yaw += (e.clientX - drag[0]) * 0.01; V.pitch = Math.max(-1.55, Math.min(1.55, V.pitch + (e.clientY - drag[1]) * 0.01)); drag = [e.clientX, e.clientY]; V.draw(); });
  cv.addEventListener('pointerup', () => { drag = null; }); cv.addEventListener('pointercancel', () => { drag = null; });
  cv.addEventListener('wheel', e => { e.preventDefault(); V.zoom = Math.max(0.3, Math.min(5, V.zoom * Math.exp(-e.deltaY * 0.0015))); V.draw(); }, {passive: false});
  cv.addEventListener('dblclick', () => { V.yaw = yaw0; V.pitch = pitch0; V.zoom = 1; V.draw(); });
  V.clear = () => { g.fillStyle = cssv('--panel'); g.fillRect(0, 0, W, H); };
  V.path = (pts, close) => { g.beginPath(); pts.forEach((q, i) => i ? g.lineTo(q[0], q[1]) : g.moveTo(q[0], q[1])); if (close) g.closePath(); };
  V.dot = (q, r, col) => { g.fillStyle = col; g.beginPath(); g.arc(q[0], q[1], r, 0, 2 * Math.PI); g.fill(); };
  return V; }

// ================================================================ 1. the jitterbug's full turn
const SIGNS8 = []; for (const a of [1, -1]) for (const b of [1, -1]) for (const c of [1, -1]) SIGNS8.push([a, b, c]);
const curvePt = t => [Math.cos(t) + Math.sin(t) / R3, 2 * Math.sin(t) / R3];
const jtris = (x, y) => SIGNS8.map(e => ({e, T: [[0, e[1] * x, e[2] * y], [e[0] * y, 0, e[2] * x], [e[0] * x, e[1] * y, 0]]}));
// with tetrahedral symmetry the whole jitterbug comes from the corner P of triangle (+,+,+): that triangle is (P, CP, C²P) with C the cyclic shift,
// triangle (−,−,−) is (Q, CQ, C²Q) with Q = (P₁, −P₂, −P₃), and the other six are sign flips of these two. Every joint is shut by this symmetry;
// the sides are √2 exactly when P lies on the cylinders of radius √(2/3) around (1,1,1) and (1,−1,−1): P₁ (P₂ + P₃) = 0, two ellipses.
const Cyc = p => [p[2], p[0], p[1]];
function tris8(P){ const Q = [P[0], -P[1], -P[2]], A0 = [P, Cyc(P), Cyc(Cyc(P))], B0 = [Q, Cyc(Q), Cyc(Cyc(Q))];
  return SIGNS8.map(e => { const par = e[0] * e[1] * e[2], S = par > 0 ? e : e.map(v => -v); return {e, T: (par > 0 ? A0 : B0).map(v => v.map((c, i) => c * S[i]))}; }); }
const E2 = u => [Math.cos(u * DEG), Math.sin(u * DEG) / R3, -Math.sin(u * DEG) / R3];
const sideErr = tr => Math.max(...tr.flatMap(o => [[0, 1], [1, 2], [0, 2]].map(([a, b]) => Math.abs(v3.norm(v3.sub(o.T[a], o.T[b])) - Math.SQRT2))));
const jointErr = tr => Math.max(...tr.flatMap(o => [0, 1, 2].map(j => { const f = o.e.slice(); f[j] = -f[j]; const q = tr.find(r => r.e.join() === f.join()); return v3.norm(v3.sub(o.T[j], q.T[j])); })));
const SPECIAL = [];
[[0, 'octahedron (1, 0)'], [60, 'cuboctahedron (1, 1)'], [120, 'octahedron (0, 1)'], [180, 'octahedron (−1, 0)'], [240, 'cuboctahedron (−1, −1)'], [300, 'octahedron (0, −1)']].forEach(([d, n]) => SPECIAL.push({t: d, name: n, kind: 'unit'}));
[30, 210].forEach(d => SPECIAL.push({t: d, name: `the roots meet (${d}°)`, kind: 'branch'}));
[[150, 270], [330, 90]].forEach(([d, u]) => SPECIAL.push({t: d, name: `all through the centre (${d}°): meets the other ellipse at ${u}°`, kind: 'centre', other: u}));
[[PHI, 'icosahedron, y/x = φ'], [1 / PHI, 'icosahedron, y/x = 1/φ'], [-1 / PHI, 'great icosahedron, y/x = −1/φ'], [-PHI, 'great icosahedron, y/x = −φ']].forEach(([r, n]) => {
  let t = Math.atan(R3 * r / (2 - r)) / DEG; t = ((t % 180) + 180) % 180; SPECIAL.push({t, name: n, kind: 'golden'}, {t: t + 180, name: n, kind: 'golden'}); });
SPECIAL.sort((a, b) => a.t - b.t);
const TSPECIAL = [[0, 'four doubled faces of the octahedron (0°)', 'unit'], [60, 'doubled tetrahedron (60°)', 'unit'], [90, 'all through the centre (90°): meets the twist at 330°', 'centre', 330],
  [120, 'doubled tetrahedron (120°)', 'unit'], [180, 'the other four doubled faces (180°)', 'unit'], [240, 'doubled tetrahedron (240°)', 'unit'],
  [270, 'all through the centre (270°): meets the twist at 150°', 'centre', 150], [300, 'doubled tetrahedron (300°)', 'unit']].map(([t, name, kind, other]) => ({t, name, kind, other}));
// do two triangles' interiors cross? (they meet in a segment whose midpoint lies inside both by a margin; touching at an edge does not count)
function triCross(T1, T2){ const n1 = v3.cross(v3.sub(T1[1], T1[0]), v3.sub(T1[2], T1[0])), n2 = v3.cross(v3.sub(T2[1], T2[0]), v3.sub(T2[2], T2[0])), L = v3.cross(n1, n2);
  if (v3.norm(L) < 1e-9) return false;
  const iv = (T, n, p0) => { const d = T.map(v => v3.dot(n, v3.sub(v, p0))); if (d.every(x => x > 1e-12) || d.every(x => x < -1e-12)) return null; const pts = [];
    [[0, 1], [1, 2], [0, 2]].forEach(([a, b]) => { if (Math.abs(d[a]) <= 1e-12) pts.push(T[a]); if (d[a] * d[b] < 0 && Math.abs(d[a]) > 1e-12 && Math.abs(d[b]) > 1e-12) pts.push(v3.add(T[a], v3.mul(v3.sub(T[b], T[a]), d[a] / (d[a] - d[b])))); });
    if (Math.abs(d[2]) <= 1e-12) pts.push(T[2]); if (!pts.length) return null; const s = pts.map(p => v3.dot(L, p)); return [Math.min(...s), Math.max(...s), pts]; };
  const I1 = iv(T1, n2, T2[0]), I2 = iv(T2, n1, T1[0]); if (!I1 || !I2) return false; const lo = Math.max(I1[0], I2[0]), hi = Math.min(I1[1], I2[1]); if (hi - lo < 1e-9) return false;
  const mid = (lo + hi) / 2, all = I1[2].concat(I2[2]), a = all.reduce((best, p) => Math.abs(v3.dot(L, p) - mid) < Math.abs(v3.dot(L, best) - mid) ? p : best, all[0]);
  const m = v3.add(a, v3.mul(L, (mid - v3.dot(L, a)) / v3.dot(L, L)));
  const depth = T => { const v0 = v3.sub(T[1], T[0]), v1 = v3.sub(T[2], T[0]), v2 = v3.sub(m, T[0]), d00 = v3.dot(v0, v0), d01 = v3.dot(v0, v1), d11 = v3.dot(v1, v1), d20 = v3.dot(v2, v0), d21 = v3.dot(v2, v1), den = d00 * d11 - d01 * d01, b = (d11 * d20 - d01 * d21) / den, c = (d00 * d21 - d01 * d20) / den; return Math.min(1 - b - c, b, c); };
  return Math.min(depth(T1), depth(T2)) > 1e-4; }
let JT = 60, JSW = false, JRUN = 0, W8F = false;
const J3 = view3('j3', 560, 420, 120, 0.55, 0.42);
const rootSide = (x, y) => { const d = y - x / 2; return Math.abs(d) < 1e-9 ? 'where the two roots meet' : d > 0 ? 'y₊ = (x + √(4 − 3x²))/2' : 'y₋ = (x − √(4 − 3x²))/2'; };
let JBR = 'twist';
const jitP = (br, t) => br === 'twist' ? [0, ...curvePt(t * DEG)] : E2(t);
const partnerT = (br, t) => br === 'twist' ? ((60 - t) % 360 + 360) % 360 : ((360 - t) % 360 + 360) % 360;
function drawJit(){
  const V = J3, g = V.g, P = jitP(JBR, JT), tris = tris8(P), ink = cssv('--ink'), accent = cssv('--accent'), live = cssv('--live'); V.clear();
  const tp = partnerT(JBR, JT), Pp = jitP(JBR, tp), twist = JBR === 'twist', [x, y] = [P[1], P[2]];
  if (JSW) tris8(Pp).forEach(tr => { g.setLineDash([5, 3]); g.strokeStyle = live; g.lineWidth = 1.2; V.path(tr.T.map(V.pr), true); g.stroke(); g.setLineDash([]); });
  tris.map(tr => ({...tr, Q: tr.T.map(V.pr)})).sort((a, b) => a.Q.reduce((s, q) => s + q[2], 0) - b.Q.reduce((s, q) => s + q[2], 0)).forEach(tr => {
    const odd = tr.e[0] * tr.e[1] * tr.e[2] < 0; g.globalAlpha = 0.16; g.fillStyle = odd ? accent : ink; V.path(tr.Q, true); g.fill(); g.globalAlpha = 1;
    g.strokeStyle = ink; g.lineWidth = 1.3; V.path(tr.Q, true); g.stroke(); tr.Q.forEach((q, c) => V.dot(q, 4, GAUGE[c])); });
  let cross = 0; for (let i = 0; i < 8; i++) for (let j = i + 1; j < 8; j++) if (triCross(tris[i].T, tris[j].T)) cross++;
  const SP = twist ? SPECIAL : TSPECIAL, near = SP.reduce((b, s) => { const d = Math.abs(((JT - s.t + 540) % 360) - 180); return d < b.d ? {d, s} : b; }, {d: 1e9});
  const cyl = v => dotN(v, v) - dotN(v, [1, 1, 1]) ** 2 / 3 - 2 / 3, Dp = [P[0], -P[1], -P[2]];
  $('jtv').textContent = `${twist ? 't' : 'u'} = ${JT.toFixed(2)}°`;
  $('jfacts').innerHTML = `<div class="kv"><span>corner P</span><b>(${P.map(v => v.toFixed(5)).join(', ')}); on both cylinders to ${Math.max(Math.abs(cyl(P)), Math.abs(cyl(Dp))).toExponential(1)}</b>
    <span>triangles</span><b>8, sides √2 to ${sideErr(tris).toExponential(1)}, joints shut to ${jointErr(tris).toExponential(1)}; ${cross ? `${cross} pair${cross > 1 ? 's' : ''} pass through each other` : 'none pass through each other'}</b>
    ${twist ? `<span>root</span><b>${rootSide(x, y)}</b><span>swap partner</span><b>t′ = 60° − t = ${tp.toFixed(2)}°: (x, x − y) = (${Pp[1].toFixed(5)}, ${Pp[2].toFixed(5)})${JSW ? ', drawn dashed' : ''}</b>`
      : `<span>ellipse</span><b>P = (cos u, sin u/√3, −sin u/√3): p² + 3s² = 1 with P = (p, s, −s)</b><span>swap partner</span><b>u′ = −u = ${tp.toFixed(2)}°: the two classes of triangles exchange${JSW ? ', drawn dashed' : ''}</b>`}
    <span>nearest named point</span><b>${near.d < 0.06 ? esc(near.s.name) + ' (here)' : `${esc(near.s.name)}`}</b>
    ${near.d < 0.06 && near.s.kind === 'centre' ? `<span>here</span><b>the same configuration lies on the other ellipse: choose it above to go on there</b>` : ''}</div>`;
  if (twist){ const arc = (a, b) => Array.from({length: 181}, (_, i) => curvePt((a + (b - a) * i / 180) * DEG));
    plot($('jcurve'), {w: 420, h: 400, x: {min: -1.4, max: 1.4, label: 'x'}, y: {min: -1.4, max: 1.4, label: 'y'},
      series: [{pts: arc(30, 210), line: true, r: 0, color: 'var(--accent)'}, {pts: arc(210, 390), line: true, r: 0, color: 'var(--open)'},
        {pts: SPECIAL.filter(s => s.kind === 'unit').map(s => [...curvePt(s.t * DEG), `${s.name}, t = ${s.t}°`]), color: 'var(--ink)', r: 4},
        {pts: SPECIAL.filter(s => s.kind === 'golden').map(s => [...curvePt(s.t * DEG), `${s.name}, t = ${s.t.toFixed(2)}°`]), color: 'var(--live)', r: 3.5},
        {pts: SPECIAL.filter(s => s.kind === 'branch').map(s => [...curvePt(s.t * DEG), s.name]), color: 'var(--muted)', r: 5, open: true},
        {pts: SPECIAL.filter(s => s.kind === 'centre').map(s => [...curvePt(s.t * DEG), s.name]), color: '#2f9e44', r: 5},
        ...(JSW ? [{pts: [[Pp[1], Pp[2], `swap partner, t′ = ${tp.toFixed(2)}°`]], color: 'var(--live)', r: 6, open: true}] : []), {pts: [[x, y, `t = ${JT.toFixed(2)}°`]], color: '#e0453a', r: 6}]});
    renderQuads(x, y); }
  else { const ell = Array.from({length: 361}, (_, i) => { const q = E2(i); return [q[0], q[1]]; });
    plot($('jcurve'), {w: 420, h: 400, x: {min: -1.4, max: 1.4, label: 'p'}, y: {min: -1.4, max: 1.4, label: 's'},
      series: [{pts: ell, line: true, r: 0, color: 'var(--accent)'}, {pts: TSPECIAL.filter(s => s.kind === 'unit').map(s => { const q = E2(s.t); return [q[0], q[1], s.name]; }), color: 'var(--ink)', r: 4},
        {pts: TSPECIAL.filter(s => s.kind === 'centre').map(s => { const q = E2(s.t); return [q[0], q[1], s.name]; }), color: '#2f9e44', r: 5},
        ...(JSW ? [{pts: [[Pp[0], Pp[1], `swap partner, u′ = ${tp.toFixed(2)}°`]], color: 'var(--live)', r: 6, open: true}] : []), {pts: [[P[0], P[1], `u = ${JT.toFixed(2)}°`]], color: '#e0453a', r: 6}]}); }
  if (W8F) drawE8(); }
J3.draw = drawJit;
$('jt').addEventListener('input', e => { JT = +e.target.value; drawJit(); });
$('jsw').addEventListener('click', () => { JSW = !JSW; $('jsw').classList.toggle('on', JSW); drawJit(); });
$('jplay').addEventListener('click', () => { if (JRUN){ cancelAnimationFrame(JRUN); JRUN = 0; $('jplay').textContent = 'Turn'; return; } $('jplay').textContent = 'Stop'; let last = performance.now();
  const step = now => { JT = (JT + (now - last) / 1000 * 20) % 360; last = now; $('jt').value = JT; drawJit(); JRUN = requestAnimationFrame(step); }; JRUN = requestAnimationFrame(step); });
function renderStops(){ const SP = JBR === 'twist' ? SPECIAL : TSPECIAL;
  $('jstops').innerHTML = SP.filter((s, i, a) => a.findIndex(o => o.name === s.name) === i).map(s => `<button class="btn" type="button" data-t="${s.t}" title="${s.t.toFixed(2)}°">${esc(s.name)}</button>`).join('');
  document.querySelectorAll('#jstops button').forEach(b => b.addEventListener('click', () => { JT = +b.dataset.t; $('jt').value = JT; drawJit(); })); }
renderStops();
$('jbr').addEventListener('change', e => { const SP = JBR === 'twist' ? SPECIAL : TSPECIAL, here = SP.find(s => s.kind === 'centre' && Math.abs(((JT - s.t + 540) % 360) - 180) < 0.06);
  JBR = e.target.value; JT = here ? here.other : 60; $('jt').value = JT; renderStops(); drawJit(); });

// ================================================================ 2. the swap of the roots, three times
let QD = 8;
function quadCard(title, eq, roots, sum, prod, disc, swap, meet, extra){
  const lo = Math.min(...roots, sum / 2) - 0.6, hi = Math.max(...roots, sum / 2) + 0.6;
  return `<div class="card"><h4 style="margin:0 0 4px">${title}</h4><div class="kv"><span>equation</span><b>${eq}</b><span>roots</span><b>${roots.map(r => r.toFixed(6)).join(' and ')}</b>
    <span>sum, product</span><b>${sum.toFixed(6)}, ${prod.toFixed(6)}</b><span>discriminant</span><b>${disc.toFixed(6)}</b><span>the swap</span><b>${swap}</b><span>the roots meet</span><b>${meet}</b>${extra || ''}</div>
    <div class="qline" data-lo="${lo}" data-hi="${hi}" data-r="${roots.join(',')}" data-c="${sum / 2}"></div></div>`; }
function renderQuads(x, y){
  const s = Math.sqrt(Math.max(0, 4 - 3 * x * x)), yr = [(x + s) / 2, (x - s) / 2], dx = Math.abs(Math.abs(x) - 1 / Math.SQRT2), ico = dx < 3e-3, exact = dx < 1e-12, sg = -Math.sign(x);
  const D = QD, rr = [0.5, (D - 1) / 2];
  $('quads').innerHTML = quadCard('The jitterbug: y at the current x', `y² − (${x.toFixed(4)}) y + (${(x * x - 1).toFixed(4)}) = 0`, yr, x, x * x - 1, 4 - 3 * x * x, 'y ↦ x − y, the swap of panel 1',
      'at x = ±2/√3 (t = 30°, 210°)', ico ? `<span>${exact ? 'at x = ±1/√2' : 'near x = ±1/√2'}</span><b>${sg < 0 ? '−' : ''}√2 · y± = ${yr.map(r => (sg * Math.SQRT2 * r).toFixed(6)).join(', ')}${exact ? `: the golden roots 1/φ and −φ of the card on the right` : `; at x = ±1/√2 exactly (the stop buttons) they are the golden roots 1/φ and −φ`}</b>` : '')
    + quadCard('The E-series rung: the axes of eisL', `r² − ${(D / 2).toFixed(3)} r + ${((D - 1) / 4).toFixed(4)} = 0`, rr, D / 2, (D - 1) / 4, (D - 2) ** 2 / 4, 'r ↦ D/2 − r (rungRefl_axes); as Kerr horizons, r ↦ 2M − r',
      'only at D = 2 (threeAxes_merge_iff)', `<span>Kerr</span><b>M = D/4 = ${(D / 4).toFixed(4)}: r₊ = ${Math.max(...rr).toFixed(4)}, r₋ = ${Math.min(...rr).toFixed(4)}${D < 2 ? '; below D = 2 the axis ½ is the outer one: the roots have passed through each other' : ''}</b>`)
    + quadCard('E₈: the eigenvalues of G on the two sheets', 'λ² + λ − 1 = 0', [1 / PHI, -PHI], -1, -1, 5, 'λ ↦ −1 − λ, the Galois swap √5 ↦ −√5 (sigma), exchanging the sheets', 'never: the discriminant is 5');
  document.querySelectorAll('.qline').forEach(el => { const lo = +el.dataset.lo, hi = +el.dataset.hi, r = el.dataset.r.split(',').map(Number), c = +el.dataset.c;
    plot(el, {w: 320, h: 86, x: {min: lo, max: hi, label: ''}, y: {min: -1, max: 1, label: '', ticks: []}, series: [{pts: [[lo, 0], [hi, 0]], line: true, r: 0, color: 'var(--line)'},
      {pts: [[c, 0, `the centre, fixed by the swap: ${c.toFixed(4)}`]], color: 'var(--muted)', r: 4, open: true}, {pts: r.map(v => [v, 0, v.toFixed(6)]), color: 'var(--live)', r: 5}]}); });
  $('qdv').textContent = QD.toFixed(2); }
$('qd').addEventListener('input', e => { QD = +e.target.value; const [x, y] = curvePt(JT * DEG); renderQuads(x, y); });

// ================================================================ 3. E₈: W, its two sheets, the swap by sevens, the torus
const UNITS = []; for (let k = 0; k < 4; k++) for (const s of [1, -1]){ const v = [0, 0, 0, 0]; v[k] = s; UNITS.push(v); }
for (let m = 0; m < 16; m++) UNITS.push([0, 1, 2, 3].map(b => (m >> b & 1 ? -0.5 : 0.5)));
const HUR2 = []; { const hv = [-2, -1.5, -1, -0.5, 0, 0.5, 1, 1.5, 2];
  for (const a of hv) for (const b of hv) for (const c of hv) for (const d of hv){ const q = [a, b, c, d], par = q.map(x => Math.round(2 * x) & 1); if (par.every(x => x === par[0]) && Math.abs(qN(q) - 2) < 1e-9) HUR2.push(q); } }
const ROOTS = HUR2.map(x => x.concat([0, 0, 0, 0])).concat(HUR2.map(x => [0, 0, 0, 0].concat(x)));
UNITS.forEach(u => UNITS.forEach(v => { if (Math.round(qN(u.map((x, i) => x - v[i]))) % 2 === 0) ROOTS.push(u.concat(v)); }));
const E8 = (() => {
  const f = [1, 0.31, 0.173, 0.0727, 0.0219, 0.00813, 0.00271, 0.00097], key = r => r.map(v => Math.round(v * 4)).join(), all = new Set(ROOTS.map(key)), fv = r => dotN(r, f);
  const pos = ROOTS.filter(r => fv(r) > 0), simple = pos.filter(a => !pos.some(b => b !== a && all.has(key(a.map((v, i) => v - b[i]))) && fv(a.map((v, i) => v - b[i])) > 0));
  let W = eye(8); simple.forEach(a => { const n = dotN(a, a); W = mmul(W, eye(8).map((row, i) => row.map((v, j) => v - 2 * a[i] * a[j] / n))); });
  const Wp = [eye(8)]; for (let k = 1; k <= 30; k++) Wp.push(mmul(Wp[k - 1], W));
  const offI = M => Math.max(...M.flatMap((row, i) => row.map((v, j) => Math.abs(v - (i === j ? 1 : 0)))));
  const ordErr = offI(Wp[30]), firstOrder = [...Array(31).keys()].slice(1).find(k => offI(Wp[k]) < 1e-9);
  const Gm = Wp[6].map((row, i) => row.map((v, j) => v + Wp[24][i][j])), GG = mmul(Gm, Gm), Gres = Math.max(...GG.flatMap((row, i) => row.map((v, j) => Math.abs(v + Gm[i][j] - (i === j ? 1 : 0)))));
  const plane = m => { const c = Math.cos(2 * Math.PI * m / 30), A = Wp[2].map((row, i) => row.map((v, j) => v - 2 * c * W[i][j] + (i === j ? 1 : 0))), piv = []; let rr = 0;
    for (let col = 0; col < 8 && rr < 8; col++){ let p = rr; for (let i = rr + 1; i < 8; i++) if (Math.abs(A[i][col]) > Math.abs(A[p][col])) p = i; if (Math.abs(A[p][col]) < 1e-9) continue;
      [A[rr], A[p]] = [A[p], A[rr]]; const d = A[rr][col]; A[rr] = A[rr].map(v => v / d); for (let i = 0; i < 8; i++) if (i !== rr){ const gg = A[i][col]; if (gg) A[i] = A[i].map((v, j) => v - gg * A[rr][j]); } piv.push(col); rr++; }
    const free = [...Array(8).keys()].filter(c2 => !piv.includes(c2)), out = [];
    free.map(fc => { const v = new Array(8).fill(0); v[fc] = 1; piv.forEach((pc, i) => { v[pc] = -A[i][fc]; }); return v; })
      .forEach(b => { let v = b.slice(); out.forEach(o => { const d = dotN(v, o); v = v.map((x, i) => x - d * o[i]); }); const l = Math.hypot(...v); out.push(v.map(x => x / l)); }); return out; };
  const EXP = [1, 7, 11, 13, 17, 19, 23, 29], planes = {}; [1, 7, 11, 13].forEach(m => { planes[m] = plane(m); planes[30 - m] = planes[m]; });
  const PO = {}; [1, 7, 11, 13].forEach(m => { let [a, b] = planes[m]; if (dotN(mvec(W, a), b) * Math.sin(2 * Math.PI * m / 30) < 0) b = b.map(x => -x); PO[m] = [a, b]; });
  const dims = [1, 7, 11, 13].map(m => planes[m].length), gOn = u => dotN(mvec(Gm, u), u), gval = {}; EXP.forEach(m => { gval[m] = gOn(planes[m][0]); });
  const par = EXP.filter(m => Math.abs(gval[m] - 1 / PHI) < 1e-6), perp = EXP.filter(m => Math.abs(gval[m] + PHI) < 1e-6);
  const seven = par.every(m => perp.includes(7 * m % 30)) && perp.every(m => par.includes(7 * m % 30));
  const P1 = planes[1], P7 = planes[7], pr2 = (P, r) => [dotN(r, P[0]), dotN(r, P[1])];
  const ang = (P, r) => { const a = pr2(P, r), b = pr2(P, mvec(W, r)), d = (Math.atan2(b[1], b[0]) - Math.atan2(a[1], a[0])) / DEG; return ((d % 360) + 540) % 360 - 180; };
  const d1 = ang(P1, ROOTS[0]), d7 = ang(P7, ROOTS[0]);
  const rad = P => [...new Set(ROOTS.map(r => Math.hypot(...pr2(P, r)).toFixed(6)))].map(Number).sort((a, b) => a - b);
  const radU = rad(P1), radW = rad(P7), ring = (P, R) => ROOTS.map(r => R.findIndex(x => Math.abs(Math.hypot(...pr2(P, r)) - x) < 1e-5)), ringU = ring(P1, radU), ringW = ring(P7, radW);
  const perm = radU.map((_, k) => [...new Set(ringW.filter((_, i) => ringU[i] === k))]), ringSize = radU.map((_, k) => ringU.filter(x => x === k).length);
  const idx = new Map(ROOTS.map((r, i) => [key(r), i]));
  const orbits = p => { const seen = new Set(), sizes = new Set(); let count = 0; ROOTS.forEach((r, i) => { if (seen.has(i)) return; let v = r, n = 0;
      do { seen.add(idx.get(key(v))); n++; v = mvec(Wp[p], v); } while (key(v) !== key(r) && n < 40); sizes.add(n); count++; }); return {sizes: [...sizes], count}; };
  const ringIsOrbit = radU.every((_, k) => { const i0 = ringU.indexOf(k); let v = ROOTS[i0], n = 0; do { if (ringU[idx.get(key(v))] !== k) return false; n++; v = mvec(W, v); } while (key(v) !== key(ROOTS[i0])); return n === 30; });
  const P11 = planes[11], shells = [...new Set(ROOTS.map(r => (dotN(r, P1[0]) ** 2 + dotN(r, P1[1]) ** 2 + dotN(r, P11[0]) ** 2 + dotN(r, P11[1]) ** 2).toFixed(6)))].map(Number).sort((a, b) => a - b);
  return {PO, simple: simple.length, W, Wp, ordErr, firstOrder, Gres, dims, gval, par, perp, seven, P1, P7, d1, d7, radU, radW, ringU, ringW, perm, ringSize, ringIsOrbit, orbits, shells, pr2}; })();
const ORB = {5: E8.orbits(5), 6: E8.orbits(6), 10: E8.orbits(10), 15: E8.orbits(15)};
let WK = 0, WRING = 'all';
const TOR = view3('tor', 560, 420, 130, 0.3, 0.9);
const rot2 = (p, deg) => { const c = Math.cos(deg * DEG), s = Math.sin(deg * DEG); return [c * p[0] - s * p[1], s * p[0] + c * p[1]]; };
// the roots after k steps: W^k exactly at integer k; between, the turn by k·d₁ in plane 1 and k·d₇ in plane 7 (what W does on these two planes)
const e8At = k => ROOTS.map(r => [rot2(E8.pr2(E8.P1, r), k * E8.d1), rot2(E8.pr2(E8.P7, r), k * E8.d7)]);
// the torus of the two angles θ (plane 1) and ψ (plane 7): along a W-orbit θ moves by d₁ and ψ by d₇ = 7d₁, so ψ − 7θ (its phase) is fixed.
// Roots with the same two angles land on the same point of the torus (they differ only in their radii in the two planes).
const TORUS = (() => { const s7 = E8.d7 / E8.d1, P = e8At(0), ang = v => Math.atan2(v[1], v[0]) / DEG, wrap = x => ((x % 360) + 360) % 360, key = x => Math.round(wrap(x) * 1000) % 360000;
  const phase = P.map(p => key(ang(p[1]) - s7 * ang(p[0]))), phases = [...new Set(phase)].sort((a, b) => a - b);
  const ringPhase = RING8.map((_, k) => phases.indexOf(phase[E8.ringU.indexOf(k)])), ringOneCurve = RING8.every((_, k) => phase.every((c, i) => E8.ringU[i] !== k || c === phases[ringPhase[k]]));
  const pos = new Map(); P.forEach((p, i) => { const kk = key(ang(p[0])) + ',' + key(ang(p[1])); if (!pos.has(kk)) pos.set(kk, []); pos.get(kk).push(i); });
  const groups = [...pos.values()], share = [...new Set(groups.map(gr => [...new Set(gr.map(i => E8.ringU[i] + 1))].sort((x, y) => x - y).join(' & ')))];
  return {s7, phases: phases.map(v => v / 1000), ringPhase, ringOneCurve, groups, share, perPoint: [...new Set(groups.map(gr => gr.length))]}; })();
function drawE8(){
  if (W8F){ WK = (JT / Math.abs(E8.d1)) % 30; $('wk').value = WK; }
  const P = e8At(WK), mU = E8.radU[7], mW = E8.radW[7], circ = (r0, m) => Array.from({length: 97}, (_, i) => [r0 / m * Math.cos(2 * Math.PI * i / 96), r0 / m * Math.sin(2 * Math.PI * i / 96)]);
  const sel = WRING === 'all' ? null : +WRING, show = i => sel === null || E8.ringU[i] === sel;
  const panel = (el, which, rads, m) => plot($(el), {w: 380, h: 380, x: {min: -1.1, max: 1.1, label: ''}, y: {min: -1.1, max: 1.1, label: ''},
    series: rads.map(r0 => ({pts: circ(r0, m), line: true, r: 0, color: 'var(--line)'})).concat(RING8.map((col, k) => ({pts: P.map((p, i) => [p[which][0] / m, p[which][1] / m,
      `root ${i}: ring ${E8.ringU[i] + 1} in plane 1, ring ${E8.ringW[i] + 1} in plane 7`]).filter((_, i) => E8.ringU[i] === k), color: col, r: sel === null || sel === k ? 2.8 : 1.5})))});
  panel('e8u', 0, E8.radU, mU); panel('e8w', 1, E8.radW, mW);
  // one torus of the two angles: θ (plane 1) around the core, ψ (plane 7) through the tube; its two radii are the picture's choice
  const V = TOR, g = V.g, s7 = TORUS.s7, R0 = 1, r0 = 0.45, line = cssv('--line'), ink = cssv('--ink'); V.clear();
  const tpt = (th, ps) => [(R0 + r0 * Math.cos(ps)) * Math.cos(th), r0 * Math.sin(ps), (R0 + r0 * Math.cos(ps)) * Math.sin(th)];
  g.strokeStyle = cssv('--muted'); g.lineWidth = 0.6; g.globalAlpha = 0.3;
  for (let a = 0; a < 36; a++){ const th = 2 * Math.PI * a / 36; V.path(Array.from({length: 49}, (_, j) => V.pr(tpt(th, 2 * Math.PI * j / 48)))); g.stroke(); }
  for (let b = 0; b < 12; b++){ const ps = 2 * Math.PI * b / 12; V.path(Array.from({length: 97}, (_, j) => V.pr(tpt(2 * Math.PI * j / 96, ps)))); g.stroke(); }
  // the orbits as sets: ψ = s₇θ + c for each phase c (fixed by W, so the curves stand still while the roots move along them)
  TORUS.phases.forEach((c, n) => { const mine = sel !== null && TORUS.ringPhase[sel] === n; g.globalAlpha = sel === null ? 0.55 : mine ? 0.95 : 0.25;
    g.strokeStyle = mine ? RING8[sel] : sel === null ? ink : line; g.lineWidth = mine ? 2 : 1.3;
    V.path(Array.from({length: 1441}, (_, j) => { const a = 2 * Math.PI * j / 1440; return V.pr(tpt(a, s7 * a + c * DEG)); })); g.stroke(); });
  g.globalAlpha = 1;
  // the roots: one dot per point of the torus, split between the roots that land on it
  TORUS.groups.map(gr => { const p = P[gr[0]]; return {gr, q: V.pr(tpt(Math.atan2(p[0][1], p[0][0]), Math.atan2(p[1][1], p[1][0])))}; }).sort((a, b) => a.q[2] - b.q[2]).forEach(({gr, q}) => {
    const n = gr.length, on = gr.some(show); g.globalAlpha = 0.35 + 0.65 * Math.max(0, Math.min(1, (q[2] + R0 + r0) / (2 * (R0 + r0))));
    gr.forEach((i, m) => { g.fillStyle = show(i) ? RING8[E8.ringU[i]] : line; g.beginPath(); g.moveTo(q[0], q[1]); g.arc(q[0], q[1], on ? 4 : 2.6, -Math.PI / 2 + 2 * Math.PI * m / n, -Math.PI / 2 + 2 * Math.PI * (m + 1) / n); g.closePath(); g.fill(); }); });
  g.globalAlpha = 1;
  const kint = Math.abs(WK - Math.round(WK)) < 1e-6, k0 = Math.round(WK) % 30;
  let err = 0; if (kint) ROOTS.forEach((r, i) => { const w = mvec(E8.Wp[k0], r), a = E8.pr2(E8.P1, w), b = E8.pr2(E8.P7, w); err = Math.max(err, Math.hypot(a[0] - P[i][0][0], a[1] - P[i][0][1]), Math.hypot(b[0] - P[i][1][0], b[1] - P[i][1][1])); });
  const okPar = E8.par.join() === '1,11,19,29' && E8.perp.join() === '7,13,17,23';
  $('wkv').textContent = WK.toFixed(2);
  $('e8facts').innerHTML = `<div class="kv"><span>W</span><b>the product of ${E8.simple} simple reflections; first power equal to 1: W^${E8.firstOrder} (to ${E8.ordErr.toExponential(1)})</b>
    <span>G = W⁶ + W²⁴</span><b>G² + G − 1 = 0 to ${E8.Gres.toExponential(1)}</b>
    <span>exponents by sheet</span><b>G = 1/φ on the planes of k = ${E8.par.join(', ')}; G = −φ on k = ${E8.perp.join(', ')}; each plane of dimension ${[...new Set(E8.dims)].join()} (the record's parExp and perpExp: ${okPar ? 'the same' : 'DIFFERENT'})</b>
    <span>the swap by sevens</span><b>k ↦ 7k mod 30: ${E8.par.map(m => `${m}→${7 * m % 30}`).join(', ')}; ${E8.perp.map(m => `${m}→${7 * m % 30}`).join(', ')}: ${E8.seven ? 'each sheet onto the other' : 'NOT a swap'}</b>
    <span>W on the two planes</span><b>turns ${E8.d1.toFixed(4)}° on plane 1 and ${E8.d7.toFixed(4)}° on plane 7, ratio ${(E8.d7 / E8.d1).toFixed(4)}</b>
    <span>rings</span><b>${E8.ringSize.length} rings in each plane, of sizes ${[...new Set(E8.ringSize)].join()}; each ring one W-orbit: ${E8.ringIsOrbit ? 'yes' : 'no'}. Ring k of plane 1 is ring ${E8.perm.map((p, k) => `${k + 1}→${p.map(x => x + 1).join('/')}`).join(', ')} of plane 7, same radii: ${E8.radU.every((r, k) => Math.abs(r / E8.radU[7] - E8.radW[k] / E8.radW[7]) < 1e-6) ? 'yes' : 'no'}</b>
    <span>powers of W</span><b>W⁵: ${ORB[5].count} orbits of ${ORB[5].sizes}; W⁶: ${ORB[6].count} of ${ORB[6].sizes}; W¹⁰: ${ORB[10].count} of ${ORB[10].sizes}; W¹⁵: ${ORB[15].count} of ${ORB[15].sizes} (the record's c5, c6, c10, c15 orbits: 40 of 6, 48 of 5, 80 of 3, 120 of 2)</b>
    <span>two shells</span><b>projected to the 1/φ sheet (planes 1 and 11) the roots have squared lengths ${E8.shells.map(v => v.toFixed(6)).join(' and ')} (1 ± √5/5 = ${(1 - Math.sqrt(5) / 5).toFixed(6)}, ${(1 + Math.sqrt(5) / 5).toFixed(6)}), ratio ${(E8.shells[E8.shells.length - 1] / E8.shells[0]).toFixed(6)}; φ² = ${(PHI * PHI).toFixed(6)} (two_shells)</b>
    <span>this frame</span><b>k = ${WK.toFixed(2)}${kint ? `: W^${k0} exactly (drawn points against W^${k0} applied to the roots: ${err.toExponential(1)})` : ': between steps, the turn of the two planes, not an element of the Weyl group'}${W8F ? `; following the jitterbug, k = t/12° at t = ${JT.toFixed(2)}°` : ''}</b>
    <span>the torus</span><b>on one torus of the two angles (plane 1 around, plane 7 through) each W-orbit winds once around and ${Math.round(Math.abs(s7))} times through: a (1, ${Math.round(Math.abs(s7))}) curve ψ = ${Math.round(s7)}θ + c, each ring on one curve: ${TORUS.ringOneCurve ? 'yes' : 'no'}. The phase c takes ${TORUS.phases.length} values, ${TORUS.phases.length === 2 ? `${wrap360(TORUS.phases[1] - TORUS.phases[0]).toFixed(4)}° apart` : TORUS.phases.map(v => v.toFixed(3) + '°').join(', ')}: ${TORUS.phases.map((_, n) => `rings ${RING8.map((_, k) => k).filter(k => TORUS.ringPhase[k] === n).map(k => k + 1).join(', ')} on one curve`).join('; ')}. The 240 roots land on ${TORUS.groups.length} points, ${TORUS.perPoint.join(' or ')} at each (the dots are split between them): rings ${TORUS.share.join(', ')} share points. The angle in each plane is measured from an axis the page chose, which shifts every c by the same amount; the two radii of the torus are the picture's choice.</b></div>`; }
const wrap360 = x => ((x % 360) + 360) % 360;
TOR.draw = drawE8;
$('wring').innerHTML += RING8.map((_, k) => `<option value="${k}">ring ${k + 1} of plane 1</option>`).join(''); $('wring').value = WRING;
$('wring').addEventListener('change', e => { WRING = e.target.value; drawE8(); });
$('wk').addEventListener('input', e => { WK = +e.target.value; W8F = false; $('wfollow').classList.remove('on'); drawE8(); });
$('wfollow').addEventListener('click', () => { W8F = !W8F; $('wfollow').classList.toggle('on', W8F); drawE8(); });

// ================================================================ 0. one picture: the D-ladder is the jitterbug's turn
// Rung D is the Kerr hole M = D/4, a² = (D − 1)/4 with horizons ½ and (D − 1)/2 (foldKerr_horizons). Its two points (2M, r) = (D/2, ½) and (D/2, (D − 1)/2)
// have Eisenstein norm x² − xy + y² = (D² − D + 1)/4. Scaled by 2/√(D² − D + 1) they lie on the jitterbug's curve: the ½-horizon at t(D) = atan2(√3/2, D − ½),
// the other at the swap partner 60° − t(D). So D runs the jitterbug: D = 0 at 120°, D = 1/φ at the icosahedron, D = 1 at 60°, D = 2 at 30°, D → ∞ towards 0°.
const NE = D => Math.sqrt(D * D - D + 1), tOf = D => Math.atan2(R3 / 2, D - 0.5) / DEG, DOf = t => 0.5 + (R3 / 2) * Math.cos(t * DEG) / Math.sin(t * DEG);
const T_MIN = tOf(32), GOLD_D = (5 + Math.sqrt(5)) / 2;
const LSTOPS = [[0, 'D = 0: octahedron'], [1 / PHI, 'D = 1/φ: icosahedron'], [1, 'D = 1: cuboctahedron'], [2, 'D = 2: the horizons meet'], [GOLD_D, 'D = (5 + √5)/2: κ₋/κ₊ = φ²'],
  [4, 'D = 4: photon rung'], [8, 'D = 8: E₈'], [16, 'D = 16'], [24, 'D = 24'], [32, 'D = 32']];
let LT = 120, LRUN = 0, LSW = true;
const LJ = view3('lj', 460, 380, 105, 0.55, 0.42);
const ringPts = (() => { const inner = new Set(ROOTS.map((r, i) => i).filter(i => [0, 2, 3, 4].includes(E8.ringU[i]))); return ROOTS.map((r, i) => { const p = E8.pr2(E8.P1, r); return [p[0] / E8.radU[7], p[1] / E8.radU[7], inner.has(i)]; }); })();
function drawLadder(full){
  const t = LT, D = DOf(t), N = NE(D), lam = 2 / N, [x, y] = curvePt(t * DEG), tp = 60 - t, [xp, yp] = curvePt(tp * DEG), tris = jtris(x, y);
  { const V = LJ, g = V.g, ink = cssv('--ink'), accent = cssv('--accent'), live = cssv('--live'); V.clear();
    if (LSW) jtris(xp, yp).forEach(tr => { g.setLineDash([5, 3]); g.strokeStyle = live; g.lineWidth = 1.1; V.path(tr.T.map(V.pr), true); g.stroke(); g.setLineDash([]); });
    tris.map(tr => ({...tr, Q: tr.T.map(V.pr)})).sort((a, b) => a.Q.reduce((s, q) => s + q[2], 0) - b.Q.reduce((s, q) => s + q[2], 0)).forEach(tr => {
      const odd = tr.e[0] * tr.e[1] * tr.e[2] < 0; g.globalAlpha = 0.16; g.fillStyle = odd ? accent : ink; V.path(tr.Q, true); g.fill(); g.globalAlpha = 1;
      g.strokeStyle = ink; g.lineWidth = 1.3; V.path(tr.Q, true); g.stroke(); tr.Q.forEach((q, c) => V.dot(q, 4, GAUGE[c])); }); }
  $('ltv').textContent = `D = ${D.toFixed(D < 10 ? 4 : 3)}, t = ${t.toFixed(3)}°`;
  if (!full) return;
  const arc = (a, b) => Array.from({length: 121}, (_, i) => curvePt((a + (b - a) * i / 120) * DEG));
  plot($('lclock'), {w: 420, h: 400, x: {min: -1.4, max: 1.4, label: 'x = D/√(D² − D + 1)'}, y: {min: -1.4, max: 1.4, label: 'y'},
    series: [{pts: arc(120, 180), line: true, r: 0, color: 'var(--line)'}, {pts: arc(180, 360), line: true, r: 0, color: 'var(--line)'}, {pts: arc(0, 60), line: true, r: 0, color: 'var(--accent)'},
      {pts: arc(60, 120), line: true, r: 0, color: '#2f9e44'},
      {pts: LSTOPS.map(([d, n]) => [...curvePt(tOf(d) * DEG), `${n}, t = ${tOf(d).toFixed(3)}°`]), color: 'var(--ink)', r: 3.5},
      {pts: [[0, 0], [x, y]], line: true, r: 0, color: '#e0453a'}, ...(LSW ? [{pts: [[0, 0], [xp, yp]], line: true, r: 0, color: 'var(--live)', dash: true}, {pts: [[xp, yp, `the other horizon, t = ${tp.toFixed(3)}°`]], color: 'var(--live)', r: 5, open: true}] : []),
      {pts: [[x, y, `the ½-horizon of rung D = ${D.toFixed(4)}, t = ${t.toFixed(3)}°`]], color: '#e0453a', r: 6}]});
  const rp = (D - 1) / 2, M = D / 4, hi = Math.max(2, rp + 0.6, M + 0.6), lo = Math.min(-0.4, rp - 0.4);
  plot($('lkerr'), {w: 420, h: 150, x: {min: lo, max: hi, label: 'r'}, y: {min: -1, max: 1, label: '', ticks: []},
    series: [{pts: [[lo, 0], [hi, 0]], line: true, r: 0, color: 'var(--line)'}, {pts: [[M, 0, `M = D/4 = ${M.toFixed(4)}, fixed by r ↦ 2M − r`]], color: 'var(--muted)', r: 5, open: true},
      {pts: [[0.5, 0, 'r = ½']], color: '#e0453a', r: 6}, {pts: [[rp, 0, `r = (D − 1)/2 = ${rp.toFixed(4)}`]], color: 'var(--live)', r: 6}]});
  const near8 = Math.abs(D - 8) < 0.02;
  if (near8) plot($('le8'), {w: 420, h: 300, x: {min: -1.1, max: 1.1, label: ''}, y: {min: -1.1, max: 1.1, label: ''},
    series: [{pts: ringPts.filter(p => p[2]).map(p => [p[0], p[1], 'inner 600-cell']), color: '#3b6fe0', r: 2.6}, {pts: ringPts.filter(p => !p[2]).map(p => [p[0], p[1], 'outer 600-cell']), color: '#f58231', r: 2.6}]});
  else $('le8').innerHTML = `<p class="note" style="margin:8px 0">E₈ is the object of rung 8 only. Move to D = 8 to see it: its 240 roots in the Coxeter plane, the two 600-cells of the golden sheet.</p>`;
  let cross = 0; for (let i = 0; i < 8; i++) for (let j = i + 1; j < 8; j++) if (triCross(tris[i].T, tris[j].T)) cross++;
  const errJ = Math.hypot(lam * D / 2 - x, lam * 0.5 - y), errP = Math.hypot(lam * D / 2 - xp, lam * rp - yp), normErr = Math.max(Math.abs((D / 2) ** 2 - D / 4 + 0.25 - N * N / 4), Math.abs((D / 2) ** 2 - D / 2 * rp + rp * rp - N * N / 4));
  const a2 = (D - 1) / 4, km = (D - 2) / D, kp = (D - 2) / (D * (D - 1)), Dsw = D / (D - 1);
  const near = LSTOPS.reduce((b, [d, n]) => { const e = Math.abs(tOf(d) - t); return e < b.e ? {e, n} : b; }, {e: 1e9}), obj = Math.abs(D - 8) < 0.02 ? 'E₈: its theta series is E₄, the Eisenstein series of weight 4, and its L-function is this rung, ζ(w)ζ(w − 3)'
    : Math.abs(D - 16) < 0.02 ? 'E₈ ⊕ E₈ and D₁₆⁺: their theta series is E₄² = E₈, and its L-function is this rung, ζ(w)ζ(w − 7)'
    : Math.abs(D - 24) < 0.02 ? 'the 24 Niemeier lattices, Leech among them; their theta series are E₁₂ plus multiples of Δ'
    : Math.abs(D - 32) < 0.02 ? 'BW₃₂ in the record\'s cascade; the horizon gap (D − 2)/2 = 15 is the dimension of the level-167 model' : '';
  $('lfacts').innerHTML = `<div class="kv"><span>rung D</span><b>D = ${D.toFixed(6)}; M_D(w) = ζ(w) ζ(w − D/2 + 1), the L-function of the Eisenstein series of weight D/2 (rungM_eq_eisL); axes ½, D/4 = ${(D / 4).toFixed(4)}, (D − 1)/2 = ${rp.toFixed(4)}</b>
    <span>the reflection</span><b>w ↦ D/2 − w, two quarter turns w ↦ D/4 + i(w − D/4) about the centre; it exchanges the axes ½ and (D − 1)/2 (rungRefl_axes)</b>
    <span>Kerr</span><b>M = ${M.toFixed(4)}, a² = (D − 1)/4 = ${a2.toFixed(4)}: ${Math.abs(a2) < 1e-9 ? 'no spin (Schwarzschild)' : a2 > 0 ? 'real spin' : 'imaginary spin, the Wick-rotated spin (the green arc, 0 < D < 1)'}; horizons r = ½ and r = (D − 1)/2${D < 2 && D > 1 ? ' (below D = 2 the ½-horizon is the outer one)' : ''}${Math.abs(D - 2) < 1e-6 ? ': they meet, the hole is extremal' : ''}</b>
    <span>the clock</span><b>${D > 2 + 1e-9 ? `κ₋ = (D − 2)/D = ${km.toFixed(5)}, κ₊ = (D − 2)/(D(D − 1)) = ${kp.toFixed(5)}, κ₋/κ₊ = D − 1 = ${(D - 1).toFixed(4)} (foldKerr_kappa, foldKerr_ratio). In complex time t = iτ the boost is the rotation e^(iκτ), period 2π/κ (rotation_periodic): ${(2 * Math.PI / km).toFixed(3)} at the ½-side... ${(2 * Math.PI / kp).toFixed(3)} at the other` : Math.abs(D - 2) < 1e-6 ? 'κ = 0 at D = 2: the period 2π/κ is infinite, the clock stops at the swap point' : 'the record states κ for D > 2 (foldKerr_kappa); here the hole is below the extremal point'}</b>
    <span>the jitterbug</span><b>(D/2, ½) and (D/2, (D − 1)/2) have Eisenstein norm (D² − D + 1)/4 (to ${normErr.toExponential(1)}). Scaled by 2/√(D² − D + 1) = ${lam.toFixed(5)} they are the jitterbug at t = ${t.toFixed(4)}° (to ${errJ.toExponential(1)}) and its swap partner at 60° − t = ${tp.toFixed(4)}° (to ${errP.toExponential(1)}): vertex (0, D, 1)/√(D² − D + 1) and (0, D, D − 1)/√(D² − D + 1)</b>
    <span>the swap on the ladder</span><b>the jitterbug's swap y ↦ x − y is the rung's reflection; it takes rung D to rung D/(D − 1) = ${isFinite(Dsw) ? Dsw.toFixed(4) : '∞'} (fixed at D = 2 and 0; 1/φ ↔ −φ, the icosahedron to the great icosahedron)</b>
    <span>doubling</span><b>2D = ${(2 * D).toFixed(4)} at t = ${tOf(2 * D).toFixed(4)}°. The doubling w ↦ 2w carries the centre D/4 to (2D)/4 and the reflection of rung D to that of rung 2D (Doubling.lean: double_corner_point, rungRefl_double)</b>
    <span>triangles</span><b>8, sides √2; ${cross ? `${cross} pairs pass through each other` : 'none pass through each other'}</b>
    <span>nearest named rung</span><b>${esc(near.n)}${near.e < 0.01 ? ' (here)' : ''}</b>
    ${obj ? `<span>object of this rung</span><b>${obj}</b>` : ''}</div>`; }
LJ.draw = () => drawLadder(false);
const lSet = t => { LT = Math.max(T_MIN, Math.min(120, t)); $('lt').value = 120 - LT; drawLadder(true); };
const lStop = () => { if (LRUN){ cancelAnimationFrame(LRUN); LRUN = 0; } $('lplay').textContent = 'Play: D from 0 to 32'; };
$('lt').min = 0; $('lt').max = (120 - T_MIN).toFixed(4); $('lt').step = 0.001;
$('lt').addEventListener('input', e => { lStop(); lSet(120 - +e.target.value); });
$('lplay').addEventListener('click', () => { if (LRUN){ lStop(); return; } if (LT <= T_MIN + 1e-9) LT = 120; $('lplay').textContent = 'Pause'; let last = performance.now(), lastF = 0;
  const step = now => { LT = Math.max(T_MIN, LT - (now - last) / 1000 * 7); last = now; $('lt').value = 120 - LT; const full = now - lastF > 120; if (full) lastF = now; drawLadder(full);
    if (LT <= T_MIN){ lStop(); drawLadder(true); return; } LRUN = requestAnimationFrame(step); }; LRUN = requestAnimationFrame(step); });
const lGo = target => { lStop(); const from = LT, t0 = performance.now(), dur = 1600;
  const step = now => { const f = Math.min(1, (now - t0) / dur), e = f < 0.5 ? 2 * f * f : 1 - 2 * (1 - f) * (1 - f); LT = from + (target - from) * e; $('lt').value = 120 - LT; drawLadder(f >= 1 || ((now / 120) | 0) % 2 === 0);
    if (f < 1) LRUN = requestAnimationFrame(step); else { LRUN = 0; drawLadder(true); } }; LRUN = requestAnimationFrame(step); };
$('lx2').addEventListener('click', () => { const D = DOf(LT); lGo(Math.max(T_MIN, tOf(D <= 0.0001 ? 1 / 32 : 2 * D))); });
$('lh2').addEventListener('click', () => lGo(Math.min(120, tOf(DOf(LT) / 2))));
$('lswp').addEventListener('click', () => { const tp = 60 - LT; lGo(Math.max(T_MIN, Math.min(120, tp < 0 ? tp + 180 : tp))); });
$('lsw').addEventListener('click', () => { LSW = !LSW; $('lsw').classList.toggle('on', LSW); drawLadder(true); });
$('lstops').innerHTML = LSTOPS.map(([d, n]) => `<button class="btn" type="button" data-d="${d}">${esc(n)}</button>`).join('');
document.querySelectorAll('#lstops button').forEach(b => b.addEventListener('click', () => lGo(tOf(+b.dataset.d))));

// ================================================================ 4. the spheres
const EIS = [0, 1, 2, 3, 4, 5].map(k => [Math.cos(k * Math.PI / 3), Math.sin(k * Math.PI / 3), 0]);
const CUBO = []; for (const a of [1, -1]) for (const b of [1, -1]) CUBO.push([a, b, 0], [a, 0, b], [0, a, b]);
const I4 = [0, 1, 0, 0], hopf2 = q => qmul(qmul(q, I4), qconj(q)).slice(1).map(v => Math.round(v * 1e9) / 1e9);
const FIB3 = []; UNITS.forEach(q => { const h = hopf2(q).join(); let f = FIB3.find(x => x.key === h); if (!f) FIB3.push(f = {key: h, qs: []}); f.qs.push(q); });
const circlePts = q => Array.from({length: 97}, (_, i) => { const t = 2 * Math.PI * i / 96; return qmul(q, [Math.cos(t), Math.sin(t), 0, 0]); });
function frameOf(p){ const B = [p]; eye(4).forEach(e => { let v = e.slice(); B.forEach(b => { const d = dotN(v, b); v = v.map((x, i) => x - d * b[i]); }); const l = Math.hypot(...v); if (l > 1e-6 && B.length < 4) B.push(v.map(x => x / l)); }); return B; }
const stereo = (B, q) => { const d = 1 - dotN(q, B[0]); return [1, 2, 3].map(k => dotN(q, B[k]) / d); };
const POLE = (() => { let seed = 7, best = null; const rnd = () => (seed = (seed * 48271) % 2147483647) / 2147483647;
  for (let t = 0; t < 300; t++){ const p = qnorm([rnd() - 0.5, rnd() - 0.5, rnd() - 0.5, rnd() - 0.5]), B = frameOf(p), r = Math.max(...FIB3.flatMap(f => circlePts(f.qs[0]).map(q => v3.norm(stereo(B, q))))); if (!best || r < best.r) best = {B, r, p}; }
  return best; })();
const hopf4 = r => { const a = r.slice(0, 4), b = r.slice(4); return [qN(a) - qN(b)].concat(qmul(a, qconj(b)).map(v => 2 * v)).map(v => Math.round(v * 1e9) / 1e9).join(); };
const FIB7 = [], ROOTFIB = ROOTS.map(r => { const k = hopf4(r); let i = FIB7.indexOf(k); if (i < 0){ FIB7.push(k); i = FIB7.length - 1; } return i; });
const kiss = P => { let d0 = Infinity; P.forEach((p, i) => P.forEach((q, j) => { if (i < j) d0 = Math.min(d0, Math.hypot(...p.map((v, k) => v - q[k]))); }));
  return {d0, count: P.filter((q, j) => j > 0 && Math.abs(Math.hypot(...P[0].map((v, k) => v - q[k])) - d0) < 1e-9).length, r: Math.hypot(...P[0])}; };
const kt = (N, n) => `the closest pair is ${n.d0.toFixed(6)} apart, the radius ${n.r.toFixed(6)}, so ${N} balls of that radius touch a central one without overlapping; each touches ${n.count} of the others`;
let SSEL = '3', SFIB = true;
const SV = view3('s3d', 560, 420, 140, 0.5, 0.4);
function drawSph(){
  const V = SV, g = V.g, live = cssv('--live'), muted = cssv('--muted'); V.clear(); let facts = '';
  const wire = r => { g.strokeStyle = muted; g.lineWidth = 0.7; g.globalAlpha = 0.5; for (let k = 0; k < 6; k++){ const ph = k * Math.PI / 6; V.path(Array.from({length: 97}, (_, i) => { const t = 2 * Math.PI * i / 96; return V.pr([r * Math.cos(t) * Math.cos(ph), r * Math.sin(t), r * Math.cos(t) * Math.sin(ph)]); })); g.stroke(); } g.globalAlpha = 1; };
  if (SSEL === '1'){ g.strokeStyle = live; g.lineWidth = 1.5; V.path(Array.from({length: 97}, (_, i) => V.pr([Math.cos(2 * Math.PI * i / 96), Math.sin(2 * Math.PI * i / 96), 0])), true); g.stroke();
    const z2 = p => [p[0] * p[0] - p[1] * p[1], 2 * p[0] * p[1]].map(v => Math.round(v * 1e9) / 1e9).join(), base = [...new Set(EIS.map(z2))];
    EIS.forEach(p => V.dot(V.pr(p), 5, SFIB ? HUE10[base.indexOf(z2(p))] : live)); const n = kiss(EIS.map(p => p.slice(0, 2)));
    facts = `<span>S¹</span><b>the 6 Eisenstein units; ${kt(6, n)}</b><span>Hopf</span><b>z ↦ z²: ${base.length} base points (the cube roots of 1), fibres {z, −z}</b>`; }
  if (SSEL === '2'){ wire(Math.SQRT2); CUBO.forEach(p => V.dot(V.pr(p), 5, live)); const n = kiss(CUBO);
    facts = `<span>S²</span><b>the 12 cuboctahedron vertices, D₃'s minimal vectors (D3_min_eq_cuboct); ${kt(12, n)}</b><span>Hopf</span><b>none here: S² is the base of S¹ → S³ → S², not a total space</b>`; }
  if (SSEL === '3'){ const sc = 1.3 / POLE.r, pt = q => V.pr(stereo(POLE.B, q).map(v => v * sc));
    if (SFIB) FIB3.forEach((f, i) => { g.strokeStyle = HUE10[i]; g.lineWidth = 1.4; V.path(circlePts(f.qs[0]).map(pt), true); g.stroke(); });
    UNITS.forEach(q => V.dot(pt(q), 4, SFIB ? HUE10[FIB3.findIndex(f => f.qs.includes(q))] : live)); const n = kiss(UNITS);
    facts = `<span>S³</span><b>the 24 Hurwitz units, D₄'s minimal vectors; ${kt(24, n)}</b><span>Hopf</span><b>q ↦ q i q̄: ${FIB3.length} base points (the octahedron ±i, ±j, ±k), fibres of ${FIB3[0].qs.length}, each on a great circle (drawn whole)</b>
      <span>the picture</span><b>stereographic projection from p = (${POLE.p.map(v => v.toFixed(3)).join(', ')}), a pole off the 6 circles so the picture stays finite; it sends circles to circles</b>`; }
  if (SSEL === '7'){ const m = E8.radU[7], pts = ROOTS.map(r => { const a = E8.pr2(E8.P1, r), b = E8.pr2(E8.P7, r); return V.pr([a[0] / m * 1.4, b[0] / m * 1.4, a[1] / m * 1.4]); });
    pts.forEach((q, i) => V.dot(q, 2.6, SFIB ? HUE10[ROOTFIB[i]] : live)); const n = kiss(ROOTS);
    facts = `<span>S⁷</span><b>the 240 roots of E₈ as Hurwitz pairs; ${kt(240, n)}</b><span>Hopf</span><b>(a, b) ↦ (N(a) − N(b), 2ab̄): ${FIB7.length} base points, fibres of ${[...new Set(FIB7.map((_, k) => ROOTFIB.filter(x => x === k).length))].join()}</b>
      <span>the picture</span><b>an orthogonal projection of ℝ⁸ to 3D: the two axes of the Coxeter plane and the first axis of the plane of exponent 7 (panel 3)</b>`; }
  $('sfacts').innerHTML = `<div class="kv">${facts}</div>`; }
SV.draw = drawSph;
$('ssel').addEventListener('change', e => { SSEL = e.target.value; drawSph(); });
$('sfib').addEventListener('click', () => { SFIB = !SFIB; $('sfib').classList.toggle('on', SFIB); drawSph(); });

// ================================================================ 5. the units of C, H, O by doubling
function cdMul(x, y){ const n = x.length; if (n === 1) return [x[0] * y[0]]; const h = n / 2, a = x.slice(0, h), b = x.slice(h), c = y.slice(0, h), d = y.slice(h), conj = v => [v[0]].concat(v.slice(1).map(t => -t));
  const sub = (u, v) => u.map((p, i) => p - v[i]), add = (u, v) => u.map((p, i) => p + v[i]); return sub(cdMul(a, c), cdMul(conj(d), b)).concat(add(cdMul(d, a), cdMul(b, conj(c)))); }
function drawCD(m){
  const n = 1 << m, E = eye(n), prod = (a, b) => cdMul(E[a], E[b]), same = (u, v) => u.every((x, i) => x === v[i]);
  let ok = true; const cell = (a, b) => { const nz = prod(a, b).map((v, i) => [v, i]).filter(([v]) => v !== 0); ok = ok && nz.length === 1 && nz[0][1] === (a ^ b) && Math.abs(nz[0][0]) === 1; return nz.length === 1 ? `${nz[0][0] > 0 ? '+' : '−'}e${nz[0][1]}` : '?'; };
  const name = m === 1 ? 'C' : m === 2 ? 'H' : 'O', ks = [...Array(n).keys()];
  $('cdtab').innerHTML = `<h4>e_a · e_b in ${name} (row a, column b; e0 = 1)</h4><table class="cd"><tr><th></th>${ks.map(b => `<th>e${b}</th>`).join('')}</tr>${ks.map(a => `<tr><th>e${a}</th>${ks.map(b => `<td>${cell(a, b)}</td>`).join('')}</tr>`).join('')}</table>`;
  const lines = []; for (let a = 1; a < n; a++) for (let b = a + 1; b < n; b++){ const c = a ^ b; if (c > b) lines.push([a, b, c]); }
  const assoc = (x, y, z) => same(cdMul(prod(x, y), E[z]), cdMul(E[x], prod(y, z))), assocLine = l => { const T = [0, ...l]; return T.every(x => T.every(y => T.every(z => assoc(x, y, z)))); };
  let nonassoc = 0; for (let x = 1; x < n; x++) for (let y = 1; y < n; y++) for (let z = 1; z < n; z++) if (!assoc(x, y, z)) nonassoc++;
  // the drawing: a standard layout (corners e4, e2, e1; midpoints e6, e3, e5; centre e7); only the incidences are computed
  const PP = m === 3 ? {4: [150, 30], 2: [20, 255], 1: [280, 255], 6: [85, 142.5], 3: [150, 255], 5: [215, 142.5], 7: [150, 180]} : m === 2 ? {1: [40, 140], 2: [260, 140], 3: [150, 140]} : {1: [150, 140]};
  let svg = `<svg viewBox="0 0 320 290" style="max-width:380px">`;
  lines.forEach(l => { const pts = l.map(i => PP[i]);
    const collinear = Math.abs((pts[1][0] - pts[0][0]) * (pts[2][1] - pts[0][1]) - (pts[1][1] - pts[0][1]) * (pts[2][0] - pts[0][0])) < 1;
    if (collinear){ const o = pts.slice().sort((p, q) => p[0] - q[0] || p[1] - q[1]); svg += `<line x1="${o[0][0]}" y1="${o[0][1]}" x2="${o[2][0]}" y2="${o[2][1]}" stroke="var(--accent)" stroke-width="1.4"/>`; }
    else { const c = PP[7], r = pts.reduce((s, p) => s + Math.hypot(p[0] - c[0], p[1] - c[1]), 0) / 3; svg += `<circle cx="${c[0]}" cy="${c[1]}" r="${r.toFixed(1)}" fill="none" stroke="var(--accent)" stroke-width="1.4"/>`; } });
  Object.entries(PP).forEach(([k, p]) => { svg += `<circle cx="${p[0]}" cy="${p[1]}" r="6" fill="var(--live)"/><text x="${p[0] + 9}" y="${p[1] - 8}" font-size="12" fill="var(--ink)" font-family="ui-monospace,monospace">e${k} (${(+k).toString(2).padStart(m, '0')})</text>`; });
  $('fano').innerHTML = svg + '</svg>';
  $('cdfacts').innerHTML = `<div class="kv"><span>products</span><b>e_a e_b = ±e_(a⊕b) for every a, b: ${ok ? 'yes' : 'NO'}</b><span>imaginary units</span><b>${n - 1}, labelled by the nonzero vectors of F₂${m === 1 ? '' : m === 2 ? '²' : '³'}</b>
    <span>lines</span><b>${lines.length} triple${lines.length === 1 ? '' : 's'} {a, b, a ⊕ b}${lines.length ? `; each, with 1, spans an associative copy of H: ${lines.every(assocLine) ? 'yes' : 'NO'}` : ''}</b>
    <span>associative</span><b>${nonassoc === 0 ? 'yes' : `no: ${nonassoc} of ${(n - 1) ** 3} triples of imaginary units fail (xy)z = x(yz)`}</b>
    <span>the drawing</span><b>a standard layout; which units lie on which line is computed</b></div>`; }
$('cdm').addEventListener('change', e => drawCD(+e.target.value));

// ================================================================ 6. the Ricci flow on a Brandt level
function jacobiEig(A0){ const n = A0.length, A = A0.map(r => r.slice());
  for (let sweep = 0; sweep < 100; sweep++){ let off = 0; for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) off += A[i][j] ** 2; if (off < 1e-24) break;
    for (let p = 0; p < n; p++) for (let q = p + 1; q < n; q++){ if (Math.abs(A[p][q]) < 1e-16) continue;
      const th = (A[q][q] - A[p][p]) / (2 * A[p][q]), t = (th >= 0 ? 1 : -1) / (Math.abs(th) + Math.sqrt(th * th + 1)), c = 1 / Math.sqrt(t * t + 1), s = t * c;
      for (let k = 0; k < n; k++){ const akp = A[k][p], akq = A[k][q]; A[k][p] = c * akp - s * akq; A[k][q] = s * akp + c * akq; }
      for (let k = 0; k < n; k++){ const apk = A[p][k], aqk = A[q][k]; A[p][k] = c * apk - s * aqk; A[q][k] = s * apk + c * aqk; } } }
  return A.map((r, i) => r[i]).sort((a, b) => a - b); }
function drawFlow(q){
  const L = D.levels.find(l => l.q === q), n = L.n, w = L.m.map(m => 6 / m), H = L.B.map((row, i) => row.map((b, j) => ((i === j ? 3 : 0) - b) * w[j]));
  const sym = Math.max(...H.flatMap((row, i) => row.map((v, j) => Math.abs(v - H[j][i])))), ph = w.map(x => 1 / x), kern = Math.max(...mvec(H, ph).map(Math.abs));
  const ev = jacobiEig(H.map((r, i) => r.map((v, j) => (v + H[j][i]) / 2))), pos = ev.filter(x => x > 1e-9), lam1 = pos[0], lmax = ev[ev.length - 1];
  plot($('fspec'), {w: 420, h: 300, x: {min: 0, max: n + 1, label: 'eigenvalue number'}, y: {min: -0.5, max: Math.max(14, lmax + 0.5), label: 'eigenvalue of H'},
    hlines: [{y: GAP, label: '3 − 2√2', color: 'var(--live)'}], series: [{pts: ev.map((v, i) => [i + 1, v, v.toFixed(6)]), color: 'var(--accent)', r: 4}]});
  let seed = q; const rnd = () => (seed = (seed * 48271) % 2147483647) / 2147483647, x0 = Array.from({length: n}, () => rnd() * 2 - 1), x0n = Math.hypot(...x0), dt = 1 / 18, c = dotN(x0, ph) / dotN(ph, ph), pts = [], bnd = [];
  let x = x0.slice(); for (let N = 0; N <= 300; N++){ const d = Math.hypot(...x.map((v, i) => v - c * ph[i])); pts.push([N, Math.max(d, 1e-18)]); bnd.push([N, Math.pow(1 - dt * GAP, N) * x0n]); const Hx = mvec(H, x); x = x.map((v, i) => v - dt * Hx[i]); }
  plot($('fdist'), {w: 420, h: 300, x: {min: 0, max: 300, label: 'steps N (dt = 1/18)'}, y: {min: Math.pow(10, Math.floor(Math.log10(Math.min(...pts.map(p => p[1]))))), max: 10, log: true, label: 'distance'}, series: [{pts: bnd, line: true, r: 0, color: 'var(--live)', dash: true}, {pts, line: true, r: 0, color: 'var(--accent)'}]});
  $('ffacts').innerHTML = `<div class="kv"><span>level</span><b>q = ${q}, ${n} class${n === 1 ? '' : 'es'}, weights w = (${w.map(v => +v.toFixed(3)).join(', ')})</b><span>H = (3I − B)D</span><b>symmetric to ${sym.toExponential(1)}; H·(1/w) = 0 to ${kern.toExponential(1)}; ${ev.length - pos.length} zero eigenvalue${ev.length - pos.length === 1 ? '' : 's'}</b>
    <span>rate</span><b>${pos.length ? `smallest positive eigenvalue ${lam1.toFixed(6)} ${lam1 >= GAP ? '≥' : '<'} 3 − 2√2 = ${GAP.toFixed(6)}; largest ${lmax.toFixed(4)} ${lmax <= 18 ? '≤' : '>'} 18${L.lam1 !== null ? ` (the quick test ricci_levels.py: ${L.lam1})` : ''}` : 'one class: H = 0, no direction but the photon'}</b>
    <span>after 300 steps</span><b>distance ${pts[300][1].toExponential(2)} against the bound ${bnd[300][1].toExponential(2)}: ${pts[300][1] <= bnd[300][1] ? 'inside' : 'OUTSIDE'} (start drawn from a seed, not the quick test's)</b>
    <span>Lean</span><b>${q === 167 ? 'the rate is proved at this level (ricci_flow_gap_167)' : 'proved at 167 only; at this level it is computed, not a Lean statement'}</b></div>`; }
const flev = $('flev'); flev.innerHTML = D.levels.map(l => `<option value="${l.q}">${l.q} (${l.n} class${l.n === 1 ? '' : 'es'})${l.q === 167 ? ', Lean' : ''}</option>`).join(''); flev.value = 167;
flev.addEventListener('change', () => drawFlow(+flev.value));

// ================================================================ start
lSet(120); drawJit(); drawE8(); drawSph(); drawCD(3); drawFlow(167);
