"""
32_ricci_scalar_is_mass_gap.sage
Post-processing of the saved raw cells in _out/raw_hecke/ (no recompute).
The discrete Lichnerowicz link: mean Ollivier-Ricci curvature <kappa> vs the
normalized spectral gap  g = 1 - lambda_2/(q+1),  across the framework cells.
Reports Pearson r and the median <kappa>/g, with robustness cuts (drop the q=p
Atkin-Lehner singular cells; drop the small-dim seed primes; per prime).
2026-06-30.
"""
import json, os, glob

RAW = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out", "raw_hecke")
FRAMEWORK = [23, 47, 67, 107, 167, 197, 263, 349]


def cells_for(p):
    out = {}
    for fn in glob.glob(os.path.join(RAW, "p%d_q*.json" % p)):
        c = json.load(open(fn)); out[c['q']] = c
    return out


rows = []  # (p, q, dim, <kappa>, normgap, is_qp)
for p in FRAMEWORK:
    cs = cells_for(p)
    for q in sorted(cs):
        c = cs[q]; n = int(c['dim'])
        ev = sorted(float(x) for x in c['eigenvalues'])[::-1]
        l2 = ev[1] if n > 1 else 0.0
        kap = [float(e[5]) for e in c['edges']]
        mk = (sum(kap) / len(kap)) if kap else 0.0
        ngap = 1.0 - l2 / (q + 1.0)
        rows.append((p, int(q), n, mk, ngap, q == p))


def pearson(xs, ys):
    xs = [float(x) for x in xs]; ys = [float(y) for y in ys]
    m = len(xs)
    if m < 2:
        return float('nan')
    mx = sum(xs) / m; my = sum(ys) / m
    cov = sum((a - mx) * (b - my) for a, b in zip(xs, ys))
    sx = sum((a - mx) ** 2 for a in xs) ** 0.5
    sy = sum((b - my) ** 2 for b in ys) ** 0.5
    return cov / (sx * sy) if sx * sy > 0 else float('nan')


def median(vals):
    v = sorted(float(x) for x in vals); m = len(v)
    if m == 0:
        return float('nan')
    return v[m // 2] if m % 2 else 0.5 * (v[m // 2 - 1] + v[m // 2])


def report(label, rs):
    r = pearson([a[3] for a in rs], [a[4] for a in rs])
    ratios = [a[3] / a[4] for a in rs if a[4] > 0.01]
    med = median(ratios) if ratios else float('nan')
    print("  %-42s n=%4d  r=%+.4f  median<k>/g=%.4f" % (label, len(rs), r, med))


print("=" * 78)
print(" <kappa>_Ollivier  vs  normalized spectral gap  1 - lambda_2/(q+1)")
print(" saved raw_hecke cache; the discrete Lichnerowicz link (curvature <-> gap)")
print("=" * 78)
report("all cells", rows)
report("drop q=p (Atkin-Lehner singular)", [r for r in rows if not r[5]])
report("drop small-dim seeds p in {23,47}", [r for r in rows if r[0] not in (23, 47)])
report("drop both", [r for r in rows if not r[5] and r[0] not in (23, 47)])
print("\n  per framework prime:")
for p in FRAMEWORK:
    report("  p=%d" % p, [r for r in rows if r[0] == p])
print("=" * 78)
