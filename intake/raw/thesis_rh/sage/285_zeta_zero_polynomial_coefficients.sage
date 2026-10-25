"""
285_zeta_zero_polynomial_coefficients.sage (2026-09-03) — for n = 3..40 and scales s with s*gamma_n <= pi, the
coefficients of P_n(z) = prod_{j<=n} (z^2 - 2 cos(s gamma_j) z + 1); min/max coefficient ratio; largest n with a
nonnegative-coefficient scale. Usage: sage -python 285_zeta_zero_polynomial_coefficients.sage
"""
import json, os, time
from mpmath import mp, zetazero, mpf, cos, pi, polyroots
mp.dps = 30
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "_out", "285_zeta_zero_polynomial_coefficients")
t0 = time.time()
NMAX = 40
GAMMA = [zetazero(k).imag for k in range(1, NMAX + 1)]
open(OUT + ".jsonl", "w").close()


def poly_coeffs(angles):
    """coefficients of prod (z^2 - 2cos(a) z + 1), ascending powers, exact mpf arithmetic."""
    c = [mpf(1)]
    for a in angles:
        q = [mpf(1), -2 * cos(a), mpf(1)]
        new = [mpf(0)] * (len(c) + 2)
        for i, ci in enumerate(c):
            for j, qj in enumerate(q):
                new[i + j] += ci * qj
        c = new
    return c


rows = []
best_n = 0
for n in range(3, NMAX + 1):
    gam = GAMMA[:n]
    smax = pi / gam[-1]
    best = None
    for k in range(1, 201):
        s = smax * mpf(k) / 200
        c = poly_coeffs([s * g for g in gam])
        cmax = max(c)
        cmin = min(c)
        ratio = float(cmin / cmax)
        if best is None or ratio > best[1]:
            best = (float(s), ratio, float(s * gam[0]), float(s * gam[-1]))
    nonneg = best[1] >= 0
    if nonneg:
        best_n = n
    row = dict(n=int(n), gamma_n_over_gamma_1=float(gam[-1] / gam[0]), best_s=best[0], best_min_over_max=best[1],
               theta_1_at_best=best[2], theta_n_at_best=best[3], nonneg_scale_exists=bool(nonneg),
               elapsed_s=float(time.time() - t0))
    rows.append(row)
    with open(OUT + ".jsonl", "a") as fh:
        fh.write(json.dumps(row) + "\n")
    print(f"n={n:2d} g_n/g_1={row['gamma_n_over_gamma_1']:.3f} best_s={best[0]:.5f} theta1={best[2]:.3f} "
          f"theta_n={best[3]:.3f} min/max_coeff={best[1]:+.3e} nonneg={nonneg}   {time.time()-t0:.0f}s", flush=True)
json.dump(dict(meta=dict(nmax=NMAX, dps=30, s_grid=200, elapsed_s=float(time.time() - t0)),
               largest_n_with_nonneg_scale=int(best_n), rows=rows), open(OUT + ".json", "w"), indent=1)
print(f"largest n with a nonnegative-coefficient scale: {best_n}")
print(f"saved {OUT}.json ({time.time()-t0:.0f}s)")
