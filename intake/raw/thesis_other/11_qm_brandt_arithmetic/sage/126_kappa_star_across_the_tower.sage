# 126_kappa_star_across_the_tower.sage  (2026-09-05)
# Swing A: the Einstein constant kappa*(p) of the exact fixed point (receipts 123/123b) at every prime 5 <= p < 400, against
# p, H(p), log p, the spectral gap of B_2(p) (3 - lambda_2, cuspidal), the core size and the core's edge/vertex ratio.
# Fits: kappa* = a + b/sqrt(p), a + b/p, a + b/H, a + b*gap, a + b*log p; also kappa* vs core average degree.  Data only.
import json, os
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.join(HERE, "_out")
rows = {}
for src in ("123_exact_surgery_all_primes.jsonl", "123b_exact_surgery_unconverged_long.jsonl"):
    for l in open(os.path.join(OUT, src)):
        r = json.loads(l)["row"]; rows[int(r["p"])] = r
ps = sorted(p for p in rows if rows[p]["kappa_min"] is not None and rows[p]["dim"] >= 4)
X = []; print("%5s %3s %5s %10s %10s %8s %6s" % ("p", "H", "core", "kappa*", "spread", "gap", "deg"))
for p in ps:
    r = rows[p]; B = BrandtModule(p).hecke_matrix(2); ev = sorted([abs(x) for x in B.change_ring(RDF).eigenvalues()], reverse=True)
    gap = 3.0 - ev[1]
    k = 0.5*(r["kappa_min"] + r["kappa_max"]); spread = r["kappa_max"] - r["kappa_min"]
    X.append((p, r["dim"], r["core"], k, spread, gap))
    print("%5d %3d %5d %10.6f %10.1e %8.4f" % (p, r["dim"], r["core"], k, spread, gap))
P = np.array([x[0] for x in X], float); H = np.array([x[1] for x in X], float); K = np.array([x[3] for x in X]); G = np.array([x[5] for x in X]); C = np.array([x[2] for x in X], float)
ok = np.array([x[4] < 1e-3 for x in X])   # converged constant-curvature points only
print("\nfits on the %d converged points (spread < 1e-3):" % ok.sum())
def fit(name, f):
    A = np.vstack([np.ones(ok.sum()), f[ok]]).T; coef, res, *_ = np.linalg.lstsq(A, K[ok], rcond=None)
    pred = A @ coef; r2 = 1 - ((K[ok]-pred)**2).sum()/((K[ok]-K[ok].mean())**2).sum()
    print("  kappa* = %+.5f %+.5f * %-12s  R^2 = %.4f   limit (f -> 0) = %+.5f" % (coef[0], coef[1], name, r2, coef[0]))
    return coef, r2
res = {}
for name, f in (("1/sqrt(p)", 1/np.sqrt(P)), ("1/p", 1/P), ("1/H", 1/H), ("gap", G), ("log p", np.log(P)), ("1/core", 1/C), ("1/log p", 1/np.log(P))):
    res[name] = fit(name, f)
print("\nkappa* at the four levels:", {p: round(float(k), 6) for (p, h, c, k, s, g) in X if p in (167, 197, 263, 349)})
print("kappa* range over converged points: [%.4f, %.4f] ; largest primes: %s" % (K[ok].min(), K[ok].max(), [(int(p), round(float(k), 4)) for (p, h, c, k, s, g) in X[-6:]]))
json.dump(dict(points=[dict(p=int(a), H=int(b), core=int(c), kappa=float(d), spread=float(e), gap=float(f)) for (a, b, c, d, e, f) in X],
               fits={k: dict(intercept=float(v[0][0]), slope=float(v[0][1]), r2=float(v[1])) for k, v in res.items()}), open(os.path.join(OUT, "126_kappa_star_across_the_tower.json"), "w"), indent=1)
