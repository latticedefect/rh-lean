"""
283_brandt_ising_leeyang_zeros_vs_zeta.sage (2026-09-03) — Lee-Yang zeros of the Ising model coupled by
J_p = (B_p(2)+B_p(2)^T)/6 on the Brandt module (the kernel's J167 at p=167), Z(z) = sum_S z^|S| exp(-2 beta cut_J(S)),
at equal fugacity, along the small tower (class number n <= NMAX); angles on the circle vs zeta's ordinates.
Usage: sage -python 283_brandt_ising_leeyang_zeros_vs_zeta.sage [NMAX]
"""
import json, os, sys, time
import numpy as np
from mpmath import mp, zetazero
from sage.all import BrandtModule, matrix, RDF, primes
mp.dps = 20  # roots at 60 digits inside zeros_on_circle
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "_out", "283_brandt_ising_leeyang_zeros_vs_zeta")
NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 24
BETAS = [0.05, 0.1, 0.2, 0.3, 0.5, 0.7, 1.0, 1.3, 1.7, 2.2, 3.0, 4.0]
GAMMA = [float(zetazero(k).imag) for k in range(1, 9)]
t0 = time.time()
open(OUT + ".jsonl", "w").close()


def coupling(p):
    B = BrandtModule(p).hecke_matrix(2)
    A = np.array(matrix(RDF, B).numpy(), dtype=float)
    return (A + A.T) / 6.0


def cut_hist(J):
    """Integer histogram N[m][k] = #{S : |S| = m, 6*cut_J(S) = k}; cut(S) = sum_{i in S} d_i - sum_{i,j in S} J_ij, J in (1/6)Z."""
    n = J.shape[0]; N = 1 << n
    J6 = np.rint(6.0 * J).astype(np.int64)
    idx = np.arange(N, dtype=np.int64)
    bits = [((idx >> i) & 1).astype(np.int64) for i in range(n)]
    d6 = J6.sum(axis=1)
    cut6 = np.zeros(N, dtype=np.int64)
    for i in range(n):
        cut6 += bits[i] * d6[i]
    for i in range(n):
        for j in range(n):
            if J6[i, j] != 0:
                cut6 -= bits[i] * bits[j] * J6[i, j]
    size = np.zeros(N, dtype=np.int64)
    for i in range(n):
        size += bits[i]
    K = int(cut6.max())
    hist = np.bincount(size * (K + 1) + cut6, minlength=(n + 1) * (K + 1)).reshape(n + 1, K + 1)
    return hist, K


def zeros_on_circle(coef):
    """roots of sum_m coef[m] z^m, coef exact mpf at 60 digits."""
    from mpmath import polyroots, arg as marg, fabs as mfabs
    with mp.workdps(60):
        rts = polyroots(list(reversed(coef)), maxsteps=500, extraprec=300)
        r = np.array([complex(x) for x in rts])
        ang = np.sort(np.array([float(mfabs(marg(x))) for x in rts]))
    return r, ang


def analyse(p, J, hist, K):
    from mpmath import mpf, exp as mexp
    n = J.shape[0]; rows = []
    for beta in BETAS:
        with mp.workdps(60):
            q = mexp(-mpf(beta) / 3)          # exp(-2*beta*cut) = q^(6*cut)
            qpow = [q ** k for k in range(K + 1)]
            coef = [sum(mpf(int(hist[m, k])) * qpow[k] for k in range(K + 1) if hist[m, k]) for m in range(n + 1)]
        r, ang = zeros_on_circle(coef)
        offc = float(np.max(np.abs(np.abs(r) - 1.0)))
        pos = [float(a) for a in ang if 1e-9 < a < np.pi - 1e-9]
        pos = sorted(set(np.round(pos, 10)))
        k = min(len(pos), 5)
        if k >= 1:
            th = np.array(pos[:k]); g = np.array(GAMMA[:k])
            s = float((th @ g) / (g @ g))
            rel = [float(abs(th[m] / s - g[m]) / g[m]) for m in range(k)]
        else:
            s, rel = None, []
        ratio = float((pos[1] - pos[0]) / (pos[2] - pos[1])) if len(pos) >= 3 and pos[2] > pos[1] else None
        row = dict(p=int(p), n=int(n), beta=float(beta), n_roots=int(len(r)), max_off_circle=offc,
                   n_angles_open=int(len(pos)), angles=[float(a) for a in pos[:8]], s_fit=s,
                   rel_err_first=rel, max_rel_err_first3=(max(rel[:3]) if len(rel) >= 3 else None),
                   spacing_ratio_21_32=ratio, elapsed_s=float(time.time() - t0))
        rows.append(row)
        with open(OUT + ".jsonl", "a") as fh:
            fh.write(json.dumps(row) + "\n")
        print(f"p={p:4d} n={n:2d} beta={beta:4.2f} k_open={len(pos):2d} off={offc:.1e} s={s if s is None else round(s,5)} "
              f"maxrel3={row['max_rel_err_first3'] if row['max_rel_err_first3'] is None else round(row['max_rel_err_first3'],3)} "
              f"ratio={ratio if ratio is None else round(ratio,3)}   {time.time()-t0:.0f}s", flush=True)
    return rows


levels = []
for p in primes(20, 400):
    n = BrandtModule(p).dimension()
    if 3 <= n <= NMAX:
        levels.append((int(p), int(n)))
print("levels (p, n):", levels, flush=True)
print("zeta ordinates:", [round(g, 4) for g in GAMMA], " target spacing ratio (g2-g1)/(g3-g2) =",
      round((GAMMA[1] - GAMMA[0]) / (GAMMA[2] - GAMMA[1]), 4), flush=True)
allrows = []
for p, n in levels:
    if time.time() - t0 > 540:
        print(f"budget: stopping before p={p}", flush=True); break
    J = coupling(p)
    hist, K = cut_hist(J)
    allrows += analyse(p, J, hist, K)
summary = {}
for p, n in levels:
    rs = [r for r in allrows if r["p"] == p and r["max_rel_err_first3"] is not None]
    if rs:
        best = min(rs, key=lambda r: r["max_rel_err_first3"])
        summary[str(p)] = dict(n=n, best_beta=best["beta"], best_max_rel_err_first3=best["max_rel_err_first3"],
                               best_spacing_ratio=best["spacing_ratio_21_32"], s_fit=best["s_fit"],
                               ratios_over_beta=[(r["beta"], r["spacing_ratio_21_32"]) for r in rs])
json.dump(dict(meta=dict(nmax=NMAX, betas=BETAS, gamma=GAMMA, levels=levels, elapsed_s=time.time() - t0),
               summary=summary, rows=allrows), open(OUT + ".json", "w"), indent=1)
print("\n=== best beta per level (min over beta of max rel err of first 3 scaled zeros) ===")
for p in summary:
    s = summary[p]
    print(f"p={p:>4s} n={s['n']:2d} best_beta={s['best_beta']:4.2f} maxrel3={s['best_max_rel_err_first3']:.3f} ratio={s['best_spacing_ratio']}")
print(f"saved {OUT}.json  ({time.time()-t0:.0f}s)")
