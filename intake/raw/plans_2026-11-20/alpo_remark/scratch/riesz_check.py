# Quick test of remark.pdf item 5: E(X) = sum_{n<=X} Lambda(n) (X/n - 1) - X log X + (1+gamma) X.
# Explicit formula (multiplier 1/(s(s-1))): E(X) = log(2 pi) - sum_rho X^rho/(rho(rho-1)) - sum_k X^{-2k}/(2k(2k+1)),
# so under RH |E(X) - log(2 pi)| <= sqrt(X) * sum 1/|rho|^2 = sqrt(X) * (2 + gamma - log(4 pi)) ~ 0.0462 sqrt(X).
import numpy as np, math
N = 10**7
g = 0.5772156649015329
lam = np.zeros(N + 1)
sieve = np.ones(N + 1, dtype=bool); sieve[:2] = False
for p in range(2, int(N**0.5) + 1):
    if sieve[p]: sieve[p*p::p] = False
for p in np.nonzero(sieve)[0]:
    lp = math.log(p); q = int(p)
    while q <= N:
        lam[q] = lp; q *= p
n = np.arange(N + 1, dtype=float)
S1 = np.cumsum(np.where(n > 0, lam / np.maximum(n, 1), 0.0))   # sum Lambda(n)/n
psi = np.cumsum(lam)
bound = 2 + g - math.log(4 * math.pi)
print("sum 1/|rho|^2 =", round(bound, 6))
for frac in (0.0, 0.5, 0.999):
    m = np.arange(10, N, dtype=np.int64); X = m + frac
    E = X * S1[m] - psi[m] - X * np.log(X) + (1 + g) * X
    r = (E - math.log(2 * math.pi)) / np.sqrt(X)
    big = m >= 10**4
    print(f"X = m + {frac}: max |E - log 2pi|/sqrt X = {np.abs(r).max():.5f} (X >= 10^4: {np.abs(r[big]).max():.5f}), "
          f"min {r[big].min():+.5f}, max {r[big].max():+.5f}")
for X in (1e3, 1e4, 1e5, 1e6, 9.9e6):
    m = int(X); E = X * S1[m] - psi[m] - X * math.log(X) + (1 + g) * X
    print(f"E({X:.0e}) = {E:+.4f},  (E - log 2pi)/sqrt X = {(E - math.log(2*math.pi))/math.sqrt(X):+.5f}")
# control: drop the gamma (constant 1 instead of 1 + gamma) -> E/sqrt X should grow like gamma sqrt X
m = N - 1; X = float(m); Ebad = X * S1[m] - psi[m] - X * math.log(X) + X
print(f"control, constant 1 not 1+gamma: (E - log 2pi)/sqrt X at 1e7 = {(Ebad - math.log(2*math.pi))/math.sqrt(X):+.2f}")
