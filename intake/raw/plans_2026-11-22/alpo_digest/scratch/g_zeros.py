# Quick test (scratch, not a receipt): the digest's regularized prime sum G_1 for zeta against the zeros.
# Tom 2026-11-22: "read: paper/riemann_hypothesis.pdf". The digest's (2.3): the Mellin transform of
# G_1(y) = sum_{n<=y} Lambda(n)(y/n - 1) - y log y + (1 + gamma) y has residue -1/(rho(rho - 1)) at each zero and log(2 pi) at
# s = 0, so on the line G_1(y) = log(2 pi) + sqrt(y) sum_rho y^{i gamma}/|rho|^2 - (trivial zeros, O(1/y^2)).
# Checks: (a) G_1(y) from the primes against log(2 pi) + the zero sum over the first NZ zeros; (b) |G_1(y) - log 2pi|/sqrt(y)
# against sum 1/|rho|^2 = 2 + gamma - log(4 pi) = 0.0461...; (c) beside it, the deep RH quantity (psi(y) - y)/(sqrt(y) log y),
# whose zero sum has weights 1/|rho| (not absolutely convergent).
import math, numpy as np, mpmath
YMAX = 10 ** 7
sieve = np.ones(YMAX + 1, dtype=bool); sieve[:2] = False
for i in range(2, int(YMAX ** 0.5) + 1):
    if sieve[i]: sieve[i * i::i] = False
lam = np.zeros(YMAX + 1)
for p in np.nonzero(sieve)[0]:
    lp = math.log(p); q = p
    while q <= YMAX:
        lam[q] = lp; q *= p
n = np.arange(YMAX + 1, dtype=float); n[0] = 1
cL = np.cumsum(lam)            # psi(y)
cLn = np.cumsum(lam / n)       # sum Lambda(n)/n
g = float(mpmath.euler)
NZ = 300
gam = np.array([float(mpmath.zetazero(k).imag) for k in range(1, NZ + 1)])
w = 1 / (0.25 + gam ** 2)
print(f"sum 1/|rho|^2: closed form 2 + gamma - log 4pi = {2 + g - math.log(4 * math.pi):.6f}; first {NZ} zeros (both signs) {2 * w.sum():.6f}")
print(f"{'y':>10} {'G1(y)':>14} {'log2pi+zeros':>14} {'diff':>9} {'(G1-log2pi)/sqrt y':>19} {'(psi-y)/(sqrt y log y)':>23}")
for e in [3, 4, 5, 6, 7]:
    for c in [1.0, 3.7]:
        y = c * 10 ** e
        if y > YMAX: continue
        m = int(y)
        G1 = y * cLn[m] - cL[m] - y * math.log(y) + (1 + g) * y
        Z = math.log(2 * math.pi) + math.sqrt(y) * 2 * np.sum(np.cos(gam * math.log(y)) * w)
        print(f"{y:10.0f} {G1:14.4f} {Z:14.4f} {G1 - Z:9.4f} {(G1 - math.log(2 * math.pi)) / math.sqrt(y):19.5f} "
              f"{(cL[m] - y) / (math.sqrt(y) * math.log(y)):23.5f}")
