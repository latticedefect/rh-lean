# fl_analyse.py -- P1/P2/E1/P3/P4/P5 tables from the zeros_*.json, weights_*.json, limit_E2.json, qinf_classes.json
import sys, json, math, os, numpy as np
sys.path.insert(0, '.')
from fl_rows import eta_row, i5_series
R = "/Users/tomblackburn/Developer/rh-lean/compute/receipts/2026-10-25_dual_remainder/"
J = lambda f: json.load(open(f))
W = lambda z: complex(z['w_re'], z['w_im'])
out = {}; md = []
def P(*a): md.append(" ".join(str(x) for x in a))
# ---------------- P1
rec = [W(z) for z in J(R + "farzeros_5003_5_20_1200.json")['zeros']]
z1 = [W(z) for z in J("zeros_P1_eta_5003.json")['zeros']]
z1b = [W(z) for z in J("zeros_P1_eta_5003_grid2.json")['zeros']]
z2 = [W(z) for z in J("zeros_P2_i5_5003.json")['zeros']]
mp = J("mpcheck_P1_eta_5003.json")
near = lambda w, L: min(L, key=lambda u: abs(u - w)) if L else None
rows = []; maxd1 = 0
P("## P1 / P2 at 5003, box [5, 20] x (0, 1200]\n")
P("| # | receipt zero w (s = 2 - w) | reproduced w (this run) | |Δ| | I5-only zero w | |Δw| I5 vs full | Re w ≥ 8 |")
P("|---|---|---|---|---|---|---|")
for i, w in enumerate(rec):
    a = near(w, z1); d1 = abs(a - w); maxd1 = max(maxd1, d1); b = near(a, z2); d2 = abs(b - a)
    rows.append(dict(receipt=[w.real, w.imag], full=[a.real, a.imag], d_full=d1, i5=[b.real, b.imag], d_i5=d2))
    P("| %d | %.6f %+.4fi | %.10f %+.8fi | %.1e | %.6f %+.4fi | %.4f | %s |" % (i + 1, w.real, w.imag, a.real, a.imag, d1, b.real, b.imag, d2, "yes" if a.real >= 8 else ""))
extra = [w for w in z1 if abs(near(w, rec) - w) > 1e-6]
grid2 = max(abs(near(w, z1b) - w) for w in z1)
P("\nP1: %d receipt zeros, %d located here (argument principle on the whole box: %d); max |Δ| receipt vs here %.1e; second grid (0.75 x 7.3, hcap 0.2) count %d, max |Δ| %.1e; mpmath dps 30 max |w_float − w_mp| %.1e; zeros the receipt missed: %d" % (
    len(rec), len(z1), J("zeros_P1_eta_5003.json")['stats']['total_winding'], maxd1, len(z1b), grid2, mp['max_diff'], len(extra)))
m8 = [r for r in rows if r['full'][0] >= 8]
P("P2: I5-only count %d vs full %d; Re w ≥ 8: %d zeros, max |Δw| %.4f (pass line 0.5); all zeros: max |Δw| %.4f" % (
    len(z2), len(z1), len(m8), max(r['d_i5'] for r in m8), max(r['d_i5'] for r in rows)))
# match quality vs Re w
P("\n| Re w bin | n | median |Δw| | max |Δw| | 2^{-Re w} (bin centre) |")
P("|---|---|---|---|---|")
bins = [(5, 6), (6, 7), (7, 8), (8, 10), (10, 13), (13, 16), (16, 20)]
qual = []
for lo, hi in bins:
    s = [r['d_i5'] for r in rows if lo <= r['full'][0] < hi]
    if s:
        P("| [%d, %d) | %d | %.2e | %.2e | %.1e |" % (lo, hi, len(s), np.median(s), max(s), 2 ** (-(lo + hi) / 2))); qual.append([lo, hi, len(s), float(np.median(s)), float(max(s))])
corr = np.corrcoef([r['full'][0] for r in rows], [math.log(r['d_i5']) for r in rows])[0, 1]
P("corr(Re w, log |Δw|) = %.3f" % corr)
out['P1'] = dict(rows=rows, max_d=maxd1, extra=[[w.real, w.imag] for w in extra], grid2_maxd=grid2, mp_max=mp['max_diff'])
out['P2'] = dict(count_i5=len(z2), count_full=len(z1), max_d_ge8=max(r['d_i5'] for r in m8), max_d_all=max(r['d_i5'] for r in rows), quality=qual, corr=corr)
# ---------------- two-term heuristic and Newton polygon, E1 polynomial roots
info, _ = i5_series(5003); N0 = info['N0']
cfull = {int(n): c for n, c in zip(info['n'], info['c'])}
K = max(cfull) - N0
ck = np.array([cfull.get(N0 + k, 0.0) for k in range(K + 1)])
two = sorted(set(round(N0 * math.log(ck[k + 1] / ck[k]), 6) for k in range(K) if ck[k] and ck[k + 1]))
P("\n## Two-term heuristic Re w ≈ N₀ log|D(n+1)/D(n)| at 5003 (I5 range, consecutive nonzero pairs)\n")
P("values (positive ones): %s" % [v for v in two if v > 0])
dist2 = [min(abs(w.real - v) for v in two if v > 0) for w in z1]
P("distance of the 23 full zeros' Re w to the nearest positive two-term value: median %.2f, max %.2f; zeros within 0.5: %d / 23" % (np.median(dist2), max(dist2), sum(d < 0.5 for d in dist2)))
# Newton polygon (upper hull of (k, log c_k))
pts = [(k, math.log(ck[k])) for k in range(K + 1) if ck[k] > 0]
hull = []
for pnt in pts:
    while len(hull) >= 2 and (hull[-1][1] - hull[-2][1]) * (pnt[0] - hull[-2][0]) <= (pnt[1] - hull[-2][1]) * (hull[-1][0] - hull[-2][0]): hull.pop()
    hull.append(pnt)
slopes = [-(hull[i + 1][1] - hull[i][1]) / (hull[i + 1][0] - hull[i][0]) for i in range(len(hull) - 1)]
P("Newton polygon of Q(z) = Σ c_k z^k (c_k = 2 r_K(73 + 108k)): vertices k = %s; segment values N₀·(−slope) = %s (Re w predicted for |root| = e^{slope})" % ([h[0] for h in hull], [round(N0 * s, 3) for s in slopes]))
roots = np.roots(ck[::-1])
wr = []
for z in roots:
    for l in range(0, 6):
        w = -N0 * np.log(z); w = complex(w.real, (w.imag % (2 * math.pi * N0)) + 2 * math.pi * N0 * (l - 1))
        if 5 <= w.real <= 20 and 0 < w.imag <= 1200: wr.append(w)
P("\n## E1: roots of the ideal-count polynomial Q, mapped w = −N₀ log z + 2πiN₀ℓ, in [5,20] x (0,1200] at 5003: %d points (I5 zeros 23, full 23)" % len(wr))
P("| E1 point | nearest I5 zero | |Δ| | nearest full zero | |Δ| |")
P("|---|---|---|---|---|")
e1 = []
for w in sorted(wr, key=lambda w: w.imag):
    a = near(w, z2); b = near(w, z1)
    e1.append([w.real, w.imag, abs(a - w), abs(b - w)])
    P("| %.3f %+.2fi | %.3f %+.2fi | %.3f | %.3f %+.2fi | %.3f |" % (w.real, w.imag, a.real, a.imag, abs(a - w), b.real, b.imag, abs(b - w)))
out['E1'] = dict(points=e1, two_term=two, newton_polygon=dict(vertices=[h[0] for h in hull], values=[N0 * s for s in slopes]))
# ---------------- P3 scaling
P("\n## P3 scaling\n")
lv = {5003: (47, 46), 20021: (186, 185), 50021: (464, 463)}
def stats(fn, Y1):
    Z = J(fn); zs = [W(z) for z in Z['zeros']]
    if not zs: return dict(count=0)
    re = np.array([z.real for z in zs]); im = np.sort([z.imag for z in zs])
    return dict(count=len(zs), median_re=float(np.median(re)), min_re=float(re.min()), max_re=float(re.max()), mean_spacing=Y1 / len(zs),
                mean_gap=float(np.mean(np.diff(im))) if len(im) > 1 else None, winding=Z['stats']['total_winding'], tail=Z.get('tail_bound_at_X0'))
tab = []
P("| p | N₀ | box | count (winding) | median Re w | median Re w / N₀ | max Re w | max Re w / N₀ | mean spacing Y1/count | spacing / 2πN₀ | tail bound at left edge |")
P("|---|---|---|---|---|---|---|---|---|---|---|")
for p, fn, box, Y1 in [(5003, "zeros_P1_eta_5003.json", "P3a [5,20]×(0,1200]", 1200), (20021, "zeros_P3a_eta_20021.json", "P3a [5,20]×(0,4749]", 4748.94),
                       (50021, "zeros_P3a_eta_50021_merged.json", "P3a [5,20]×(0,11847] (6 height chunks)", 11846.81),
                       (5003, "zeros_P3b_eta_5003.json", "P3b [5,32]×(0,1200]", 1200), (20021, "zeros_P3b_eta_20021.json", "P3b [19.8,126.6]×(0,4749]", 4748.94),
                       (50021, "zeros_P3b_eta_50021.json", "P3b [49.4,315.9]×(0,11847]", 11846.81), (50021, "zeros_P3gap_eta_50021.json", "gap [20,49.4]×(0,11847]", 11846.81)]:
    if not os.path.exists(fn): P("| %d | | %s | not run |" % (p, box)); continue
    N0 = lv[p][0]; s = stats(fn, Y1); s.update(p=p, N0=N0, box=box); tab.append(s)
    if s['count']:
        P("| %d | %d | %s | %d (%d) | %.2f | %.4f | %.2f | %.4f | %.1f | %.3f | %s |" % (p, N0, box, s['count'], s['winding'], s['median_re'], s['median_re'] / N0, s['max_re'], s['max_re'] / N0,
                                                                         s['mean_spacing'], s['mean_spacing'] / (2 * math.pi * N0), "%.1e" % s['tail'] if s['tail'] else "-"))
    else: P("| %d | %d | %s | 0 | | | | | | | |" % (p, N0, box))
out['P3'] = tab
# zero-free bound x_max of the full eta row
P("\nZero-free bound of the full row (Σ_{n>N₀} |D(n)/D(N₀)| (n/N₀)^{−x} = 1; the tail beyond NMAX is < 1e−20 there):")
xm = {}
for p in (5003, 20021, 50021):
    D, N0, ds = eta_row(p)
    f = lambda x: float(np.sum(np.abs(ds.a[1:]) * np.exp(-x * ds.lam[1:]))) - 1
    lo, hi = 5.0, 5000.0
    for _ in range(100):
        mid = (lo + hi) / 2
        if f(mid) > 0: lo = mid
        else: hi = mid
    xm[p] = hi; P("  p = %d: x_max = %.3f, x_max/N₀ = %.4f  (s ≥ %.2f)" % (p, hi, hi / N0, 2 - hi))
out['xmax'] = xm
# ---------------- P4 weights
P("\n## P4 single-zero weights on the cosine span (log10), L = log N; float64 where resolved, mpmath (dps 60) for the unresolved zeros ranked highest by the saddle proxy (fl_proxy.py)\n")
P("| p | N | located far zeros | float-resolved | mp-computed | dominant zero s | log10 weight | how | log10 e^{|β−½|L/2} of it | log10 e^{|β−½|L} of it | next two (s: log10 w) |")
P("|---|---|---|---|---|---|---|---|---|---|---|")
p4 = []
for p in (5003, 20021, 50021):
    fn = "weights_%d.json" % p
    if not os.path.exists(fn): continue
    Wt = J(fn); zz = Wt['zeros']
    cand = [dict(s_re=r['s_re'], w_im=r['w_im'], lw=r['log10_weight'], how='float', crude=r['log10_crude']) for r in zz if r['reliable']]
    mpf = fn.replace("weights_", "weights_mp_"); nmp = 0
    if os.path.exists(mpf):
        for r in J(mpf): cand.append(dict(s_re=r['s_re'], w_im=r['w_im'], lw=r['log10_weight_mp'], how='mpmath', crude=r['log10_crude'])); nmp += 1
    cand.sort(key=lambda r: -r['lw']); d = cand[0]
    P("| %d | %d | %d | %d | %d | %.2f %+.2fi | %.2f | %s | %.2f | %.2f | %s |" % (p, Wt['N'], len(zz), sum(r['reliable'] for r in zz), nmp, d['s_re'], d['w_im'], d['lw'], d['how'], d['crude'], 2 * d['crude'],
        "; ".join("%.2f%+.1fi: %.2f" % (c['s_re'], c['w_im'], c['lw']) for c in cand[1:3])))
    p4.append(dict(p=p, N=Wt['N'], n=len(zz), dominant=d, top=cand[:6]))
out['P4'] = p4
# ---------------- P5
Z5 = J("zeros_P5_photon_5003.json")
D0 = np.load("/Users/tomblackburn/Developer/new-physics/openai-math/research/sage_2026-10-24/brandt_rows/rows_5003.npz")["cusp"][0]
nn = np.arange(len(D0)); f = lambda x: float(np.sum(np.abs(D0[2:]) * nn[2:] ** (-x)) / abs(D0[1])) - 1
lo, hi = 0.5, 60
for _ in range(100):
    mid = (lo + hi) / 2
    if f(mid) > 0: lo = mid
    else: hi = mid
P("\n## P5 photon row at 5003: zeros of Σ S₀(n) n^{−w} on [5,20]×(0,1200]: %d (winding %d); zero-free for Re w > %.3f (Σ_{n≥2}|S₀(n)/S₀(1)| n^{−x} < 1)" % (len(Z5['zeros']), Z5['stats']['total_winding'], hi))
out['P5'] = dict(count=len(Z5['zeros']), xfree=hi)
# ---------------- E2
if os.path.exists("limit_E2.json"):
    E = J("limit_E2.json")
    P("\n## E2 limit p → ∞, m₀ fixed: zeros of P_D^{I5} in τ = w/N₀ ∈ [5/47, 32/47] × (0, 2π] vs Q_∞^{(m₀)}\n")
    P("| m₀ | Q_∞ zeros (τ) | p | N₀ | count | max |τ − τ_∞| | median |")
    P("|---|---|---|---|---|---|---|")
    for m0, rr in E.items():
        qs = "; ".join("%.4f%+.4fi" % tuple(t) for t in rr['qinf']) or "none"
        for l in rr['levels']:
            P("| %s | %s | %d | %d | %d | %s | %s |" % (m0, qs, l['p'], l['N0'], l['count'], "%.2e" % l['max_dist'] if l['dists'] else "-", "%.2e" % np.median(l['dists']) if l['dists'] else "-"))
            qs = ""
if os.path.exists("qinf_classes.json"):
    Q = J("qinf_classes.json")
    P("\n## E2b the limit object per class m₀ = 108N₀ − p (p prime ≡ 2 mod 3): zeros of Q_∞^{(m₀)} in τ ∈ [0.03, 2] × (0, 2π]\n")
    P("| m₀ | first k (c_k) | zeros | max Re τ (leftmost s ≈ 2 − N₀·this) | zero-free Re τ > |")
    P("|---|---|---|---|---|")
    for m0, q in Q.items():
        P("| %s | %s | %d | %s | %.4f |" % (m0, ", ".join("%d (%.3g)" % (k, c) for k, c in zip(q['first_k'][:4], q['first_coeffs'][:4])), q['count'], "%.4f" % q['max_re_tau'] if q['max_re_tau'] else "-", q['tau_free']))
json.dump(out, open("analysis.json", "w"), indent=1, default=float)
open("tables.md", "w").write("# exp_far_left — tables (generated by fl_analyse.py)\n\n" + "\n".join(md) + "\n")
print("\n".join(md))
