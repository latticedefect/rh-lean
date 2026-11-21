"""Quick test (not a receipt): the levels' pencils summed over the level index with the Riesz weight, against the
Guinand-Weil sum Gz(x) of the record's level door. RH.LevelPencil.gz_le_of_pencils gives 7 Gz(x) <= R(x); the door
riemannHypothesis_of_levelRiesz needs a one-sided bound C x^(1/2+eps). Here: Gz(x), R(x)/7, the trivial (Mertens-type)
size of Gz, and the level sum of the pencils itself, at x = 10^2 .. 10^7.
Run (repository root): sage -python intake/raw/plans_2026-11-21/level_pencil/scratch/level_pencil.py"""
import numpy as np
N = 10 ** 7
sieve = np.ones(N + 1, dtype=bool); sieve[:2] = False
for i in range(2, int(N ** 0.5) + 1):
    if sieve[i]:
        sieve[i * i::i] = False
primes = np.nonzero(sieve)[0]
lam = np.zeros(N + 1)
for p in primes:
    pk = p
    lp = np.log(p)
    while pk <= N:
        lam[pk] = lp
        pk *= p
n = np.arange(N + 1, dtype=float)
def chi(m, res_pos, res_zero):
    def f(k):
        r = k % m
        out = np.where(np.isin(r, res_pos), 1.0, -1.0)
        return np.where(np.isin(r, res_zero), 0.0, out)
    return f
chi4 = lambda k: np.where(k % 2 == 0, 0.0, np.where(k % 4 == 1, 1.0, -1.0))
chi3 = lambda k: np.where(k % 3 == 0, 0.0, np.where(k % 3 == 1, 1.0, -1.0))
chi7 = lambda k: np.where(k % 7 == 0, 0.0, np.where(np.isin(k % 7, [1, 2, 4]), 1.0, -1.0))
chi15 = lambda k: np.where((k % 3 == 0) | (k % 5 == 0), 0.0, np.where(np.isin(k % 15, [1, 2, 4, 8]), 1.0, -1.0))
pf = primes.astype(float)
pen = 5 * (pf - 1) + 12 + 9 * (1 - chi4(primes)) + 8 * (1 - chi3(primes)) - 24 * (1 - chi15(primes)) - 12 * (1 - chi7(primes))
print(f"pencil count at primes 2..1e7: min {pen.min():.0f} (at p = {primes[np.argmin(pen)]}), zeros at p = {primes[pen == 0].tolist()}; "
      f"min of pen - (5p - 65): {np.min(pen - (5 * pf - 65)):.0f}")
gamma = 0.5772156649015329
print(f"{'x':>9} {'Gz(x)':>12} {'Gz/sqrt x':>10} {'bound R/7':>12} {'(R/7)/x^2':>10} {'x log x':>12} {'levelSum pencil':>16} {'5 S(p-1)':>12}")
for x in [1e2, 1e3, 1e4, 1e5, 1e6, 1e7]:
    m = n[1:int(x) + 1]
    Sz = np.sum(lam[1:int(x) + 1] * (x / m - 1))
    Gz = Sz - x * np.log(x) + (1 + gamma) * x
    sel = pf <= x; p = pf[sel]; pi = primes[sel]
    w = np.log(p) * (x / p - 1)
    S_pm1 = np.sum(w * (p - 1))
    tw = -9 * np.sum(w * chi4(pi)) - 8 * np.sum(w * chi3(pi)) + 24 * np.sum(w * chi15(pi)) + 12 * np.sum(w * chi7(pi))
    nonprime = np.ones(int(x) + 1, dtype=bool); nonprime[pi] = False; nonprime[0] = False
    k = np.nonzero(nonprime)[0].astype(float)
    powers = np.sum(lam[:int(x) + 1][nonprime] * (x / k - 1))
    R = 5 * S_pm1 + tw + 7 * powers - 7 * x * np.log(x) + 7 * (1 + gamma) * x
    LP = np.sum(w * pen[sel])
    print(f"{x:9.0e} {Gz:12.4g} {Gz / np.sqrt(x):10.4g} {R / 7:12.4g} {R / 7 / x ** 2:10.4g} {x * np.log(x):12.4g} {LP:16.6g} {5 * S_pm1:12.6g}")
    assert abs(7 * Gz - R + LP) < 1e-6 * max(1, abs(R)), "identity levelSum_pencil_gz fails"
print("identity levelSum_pencil_gz checked at every x (7 Gz = R - levelSum pencil)")

# Any Hecke combination Z = sum_m c_m B(m), m odd <= M: the mass part of Tr_cusp(Z (8 - B(2)^2) Z) at level p is
# (p - 1)/12 * 5 * c^T A c, A[m, n] = sum over d | (m, n) with m n / d^2 a square of d (B(m)B(n) = sum_d d B(mn/d^2),
# B(2)^2 = B(4) + 2, Tr B(k) has the mass (p - 1)/12 exactly when k is a square). If A is positive definite the level
# sum of every such pencil has the same leading term c^T A c * 5 * sum w (p - 1) / 12 * 12 > 0, of size x^2.
for M in (15, 45, 105):
    ms = [m for m in range(1, M + 1, 2)]
    A = np.zeros((len(ms), len(ms)))
    for i, a in enumerate(ms):
        for j, b in enumerate(ms):
            A[i, j] = sum(d for d in range(1, min(a, b) + 1) if a % d == 0 and b % d == 0
                          and int(round(np.sqrt(a * b // (d * d)))) ** 2 == a * b // (d * d))
    ev = np.linalg.eigvalsh(A)
    print(f"odd m <= {M} ({len(ms)} operators): mass form A, eigenvalues min {ev.min():.4g}, max {ev.max():.4g}")
