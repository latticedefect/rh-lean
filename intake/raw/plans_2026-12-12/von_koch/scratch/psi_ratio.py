# Quick test: von Koch's ratio |psi(x) - x| / (sqrt(x) log^2 x) and the one-sided ratios (psi(x) - x)/sqrt(x),
# (x - psi(x))/sqrt(x), for x <= 10^7 (sup over each [N, N+1) taken at its two ends). Run: sage -python psi_ratio.py
import numpy as np
M = 10**7
lam = np.zeros(M + 1)
sieve = np.ones(M + 1, dtype=bool); sieve[:2] = False
for p in range(2, int(M ** 0.5) + 1):
    if sieve[p]:
        sieve[p * p::p] = False
for p in np.nonzero(sieve)[0]:
    lp = np.log(p); q = p
    while q <= M:
        lam[q] = lp; q *= p
psi = np.cumsum(lam)
N = np.arange(M + 1, dtype=float)
lo, hi = N[3:], N[3:] + 1          # on [N, N+1), psi = psi(N) and x runs over [N, N+1)
e_lo, e_hi = psi[3:] - lo, psi[3:] - hi
vk = np.maximum(np.abs(e_lo), np.abs(e_hi)) / (np.sqrt(lo) * np.log(lo) ** 2)
up = e_lo / np.sqrt(lo); dn = -e_hi / np.sqrt(hi)
for X in (10**3, 10**4, 10**5, 10**6, 10**7):
    k = X - 3
    i = int(np.argmax(vk[:k])); j = int(np.argmax(up[:k])); l = int(np.argmax(dn[:k]))
    print(f"x <= {X:>8}: max |psi-x|/(sqrt x log^2 x) = {vk[i]:.4f} at {i+3};"
          f" max (psi-x)/sqrt x = {up[j]:.4f} at {j+3}; max (x-psi)/sqrt x = {dn[l]:.4f} at {l+3}")
print("tail x in [10^6, 10^7]: max |psi-x|/(sqrt x log^2 x) =", f"{vk[10**6-3:].max():.5f}",
      " 1/(8 pi) =", f"{1/(8*np.pi):.5f}")
