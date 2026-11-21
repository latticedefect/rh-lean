"""Quick test (not a receipt): the challenge's DRH_for_comparator at chi = chi_{-4}, t = 0. Conrad (2005): if the partial
Euler products converge at s = 1/2 for a real non-principal chi, the limit is sqrt 2 * L(1/2, chi). L(1/2, chi_{-4}) is
Dirichlet's beta(1/2) = 0.667691457... (mpmath). Run: sage -python intake/raw/plans_2026-11-21/drh_challenge/scratch/drh_check.py"""
import numpy as np, mpmath
N = 10 ** 8
s = np.ones(N + 1, dtype=bool); s[:2] = False
for i in range(2, int(N ** 0.5) + 1):
    if s[i]: s[i * i::i] = False
p = np.nonzero(s)[0].astype(np.float64)
chi = np.where(p % 2 == 0, 0.0, np.where(p % 4 == 1, 1.0, -1.0))
logs = -np.log1p(-chi / np.sqrt(p))
cum = np.cumsum(logs)
beta = float(mpmath.nsum(lambda n: (-1) ** n / mpmath.sqrt(2 * n + 1), [0, mpmath.inf]))
print(f"L(1/2, chi_-4) = {beta:.9f}, sqrt 2 * L = {np.sqrt(2) * beta:.6f}")
for x in [10 ** 3, 10 ** 4, 10 ** 5, 10 ** 6, 10 ** 7, 10 ** 8]:
    k = np.searchsorted(p, x, side='right') - 1
    print(f"x = {x:>9}: partial product {np.exp(cum[k]):.6f}")
