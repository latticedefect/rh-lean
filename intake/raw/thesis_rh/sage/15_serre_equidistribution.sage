"""
15_serre_equidistribution.sage
Serre vertical equidistribution: for each fixed Hecke frequency q, the normalised
cuspidal eigenvalues a_q(f)/sqrt(q) of B_q(p) converge to the Kesten-McKay measure
mu_q as the level p -> infinity (Serre 1997; McKay 1981; Kesten 1959).

Tested at the four force frequencies q = 2, 3, 5, 7 (EM, YM, weak, gravity).

2026-06-28; repaired + extended on 2026-06-30:
  - Kesten-McKay density: the change-of-variables Jacobian factor q (omitted in the
    earlier version, which pinned the L1 error at ~0.5) is restored.
  - The crash on Sage Rational formatting is removed (counts via int(np.sum(...))).
  - Extended from q=2 only to all four force frequencies q = 2,3,5,7.
"""

from sage.all import *
from sage.parallel.decorate import parallel
import numpy as np
import json

NCPUS = 7
Q_LIST = [2, 3, 5, 7]
PRIME_MAX = 2000
res = {}

print("=" * 72)
print(" SERRE EQUIDISTRIBUTION: CUSPIDAL SPECTRUM -> KESTEN-McKAY  (q = 2,3,5,7)")
print("=" * 72)


def km_density(x, q):
    """Kesten-McKay density in x = lam/sqrt(q) on [-2,2] (degree d = q+1).

    McKay's law in lambda is f(lam) = (q+1) sqrt(4q - lam^2) / (2 pi ((q+1)^2 - lam^2))
    on |lam| <= 2 sqrt(q), integrating to 1.  Pushing forward to x = lam/sqrt(q)
    carries a Jacobian sqrt(q), and sqrt(4q - q x^2) = sqrt(q) sqrt(4 - x^2), giving an
    overall extra factor q:
        rho_x(x) = q (q+1) sqrt(4 - x^2) / (2 pi ((q+1)^2 - q x^2)).
    """
    if abs(x) > 2:
        return 0.0
    return q * (q + 1) * np.sqrt(4 - x**2) / (2 * np.pi * ((q + 1)**2 - q * x**2))


# ── §1  Collect normalised cuspidal eigenvalues for all q in one pass ─────────
@parallel(ncpus=NCPUS)
def get_cusp_all_q(p):
    p = int(p)
    bm = BrandtModule(p)
    nn = bm.dimension()
    if nn < 3:
        return None
    out = {}
    for q in Q_LIST:
        bq = bm.hecke_matrix(q)
        b_np = np.array(matrix(ZZ, nn, nn, lambda i, j: bq[i, j]), dtype=float)
        evs = sorted(np.real(np.linalg.eigvals(b_np)), reverse=True)
        cusp = evs[1:]  # drop the Eisenstein eigenvalue (largest = sigma_1(q) = q+1)
        out[q] = [float(e / np.sqrt(q)) for e in cusp]
    return (p, nn, out)


all_p = [int(p) for p in primes(23, PRIME_MAX)]
results = [o for i, o in get_cusp_all_q(all_p) if o is not None]
results.sort(key=lambda x: x[0])
print(f"\n§1  primes: {len(results)} (p = 23 to {results[-1][0]}), H up to {max(r[1] for r in results)}")
print(f"    cuspidal eigenvalues per q: {sum(len(r[2][2]) for r in results)}")


# ── §2  KM density per q: normalisation check ────────────────────────────────
print(f"\n§2  KESTEN-McKAY DENSITY: rho_q(0) and total integral (should be ~1)")
print(f"    {'q':>3s} {'rho_q':>10s} {'integral':>10s}")
xs = np.linspace(-2, 2, 4001)
for q in Q_LIST:
    dens = np.array([km_density(x, q) for x in xs])
    integral = float(np.sum(dens) * (xs[1] - xs[0]))
    print(f"    {q:>3d} {km_density(0.0, q):>10.6f} {integral:>10.6f}")


# ── §3  Convergence: L1(histogram, KM) vs H_min, per q ───────────────────────
bins = np.linspace(-2.2, 2.2, 45)
bin_centers = (bins[:-1] + bins[1:]) / 2
bin_width = bins[1] - bins[0]

print(f"\n§3  L1 ERROR  (histogram vs Kesten-McKay)  per q, at increasing H_min")
h_thresholds = [10, 30, 60, 100, 150]
res['L1'] = {}
for q in Q_LIST:
    km_vals = np.array([km_density(x, q) for x in bin_centers])
    print(f"\n    q = {q}:")
    print(f"    {'H_min':>6s} {'primes':>8s} {'eigvals':>10s} {'L1 error':>10s}")
    res['L1'][q] = {}
    for h_min in h_thresholds:
        subset = [r for r in results if r[1] >= h_min]
        if len(subset) < 5:
            continue
        pooled = []
        for _, _, d in subset:
            pooled.extend(d[q])
        hist, _ = np.histogram(pooled, bins=bins, density=True)
        l1 = float(np.sum(np.abs(hist - km_vals)) * bin_width)
        res['L1'][q][h_min] = l1
        print(f"    {h_min:>6d} {len(subset):>8d} {len(pooled):>10d} {l1:>10.4f}")


# ── §4  Symmetry per q (KM measure is symmetric: mean ~ 0, skew ~ 0) ─────────
print(f"\n§4  SYMMETRY of the normalised cuspidal spectrum")
print(f"    {'q':>3s} {'count':>9s} {'mean':>11s} {'skewness':>11s} {'pos/neg':>8s}")
res['symmetry'] = {}
for q in Q_LIST:
    pooled = []
    for _, _, d in results:
        pooled.extend(d[q])
    pooled = np.array(pooled)
    mean = float(np.mean(pooled))
    skew = float(np.mean((pooled - mean) ** 3) / np.std(pooled) ** 3)
    npos = int(np.sum(pooled > 0))
    nneg = int(np.sum(pooled < 0))
    ratio = float(npos / nneg) if nneg else float('inf')
    res['symmetry'][q] = {'mean': mean, 'skew': skew, 'pos_neg': ratio, 'count': int(len(pooled))}
    print(f"    {q:>3d} {len(pooled):>9d} {mean:>+11.6f} {skew:>+11.6f} {ratio:>8.4f}")


# ── Summary ──────────────────────────────────────────────────────────────────
print(f"\n{'=' * 72}")
print(f" SUMMARY")
print(f"{'=' * 72}")
print(f"  Serre vertical equidistribution to Kesten-McKay, tested at q = 2,3,5,7:")
for q in Q_LIST:
    ls = res['L1'][q]
    if ls:
        hmins = sorted(ls)
        print(f"    q={q}: L1 = {ls[hmins[0]]:.4f} (H>={hmins[0]})  ->  {ls[hmins[-1]]:.4f} (H>={hmins[-1]})")

def _strkeys(d):
    if isinstance(d, dict):
        return {str(k): _strkeys(v) for k, v in d.items()}
    if isinstance(d, list):
        return [_strkeys(v) for v in d]
    return d

with open("_out/15_serre_equidistribution.json", "w") as f:
    json.dump(_strkeys(res), f, indent=2, default=str)
print(f"  saved _out/15_serre_equidistribution.json")
