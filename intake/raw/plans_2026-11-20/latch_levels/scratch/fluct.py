"""Quick test (not a receipt): the fluctuation of the level-summed cusp traces against sqrt(x).
F_m(x) = sum_{p <= x, p not dividing 2m} log p (x/p - 1) (Tr B_p(m) - sigma_1(m)), the cusp traces of the Brandt modules of prime
level p summed over the levels with the Riesz weight. By Eichler's trace formula (trace_coins.py: exact against Sage's Brandt
modules at six levels) Tr B_p(m) = sum_d c_m(d) (1 - chi_d(p))/2 for m not a square, so the traces at levels up to 10^7 are
computed from the coins chi_d (Kronecker symbols), not from Brandt modules. Then
  F_m(x) = -(lambda(m)/2) S1(x) - (1/2) sum_d c_m(d) V_d(x),   V_d(x) = sum_p log p (x/p - 1) chi_d(p),   S1 = the same with chi = 1.
The linear term of V_d is a_d x with a_d = sum_p log p chi_d(p)/p = -L'/L(1, chi_d) - sum_p sum_{k >= 2} log p chi_d(p)^k / p^k
(PARI's lfun for L'/L(1); the prime-power sum over p <= 10^7 with the tail 1/P of its k = 2 term), the primes dividing 2m removed.
Printed: fluct_m(x) = F_m(x) + (lambda(m)/2) S1(x) - (linear term), and fluct_m(x)/sqrt(x).
If the coins' L-functions have no zero off the line, V_d(x) - a_d x = 2 sqrt(x) + sqrt(x) sum_gamma x^{i gamma}/(1/4 + gamma^2):
the 2 sqrt(x) is the squares (a coin's even windings are heads), so fluct_m/sqrt(x) should stay near -(2 sigma_1(m) - lambda(m)).
Control: sum_p log p (x/p - 1) Tr B_p(m) at x = 800 against trace_coins.out (computed there from Sage's Brandt modules).
Run (repository root): sage -python intake/raw/plans_2026-11-20/latch_levels/scratch/fluct.py
"""
import numpy as np
from sage.all import kronecker_symbol, pari, fundamental_discriminant, QQ

P = 10 ** 7
sieve = np.ones(P + 1, dtype=bool); sieve[:2] = False
for i in range(2, int(P ** 0.5) + 1):
    if sieve[i]:
        sieve[i * i::i] = False
primes = np.nonzero(sieve)[0].astype(np.int64)
logp = np.log(primes.astype(np.float64))
pf = primes.astype(np.float64)


def orders(N):
    out = []; f = 1
    while f * f <= N:
        if N % (f * f) == 0 and (-N // (f * f)) % 4 in (0, 1):
            out.append(-N // (f * f))
        f += 1
    return out


def u(d):
    return 3 if d == -3 else (2 if d == -4 else 1)


def coins(m):
    c = {}; s = 0
    while s * s < 4 * m:
        for d in orders(4 * m - s * s):
            c[d] = c.get(d, 0) + (1 if s == 0 else 2) * QQ(int(pari(d).qfbclassno())) / u(d)
        s += 1
    return c


def chi_vec(d):
    tab = np.array([int(kronecker_symbol(d, r)) for r in range(abs(d))], dtype=np.float64)
    return tab[primes % abs(d)]


def a_lin(d, excl):
    """sum over primes p not in excl of log p chi_d(p)/p, from L'/L(1) and the prime powers"""
    d0 = int(fundamental_discriminant(d))
    ld = float(pari(f"lfun({d0},1,1)/lfun({d0},1)"))
    ch = chi_vec(d0)
    pw = 0.0
    for k in range(2, 60):
        t = np.sum(logp * ch ** k / pf ** k)
        pw += t
        if abs(t) < 1e-18:
            break
    pw += 1.0 / P                      # tail of the k = 2 term (chi^2 = 1 off the ramified primes)
    a = -ld - pw
    for q in excl:
        a -= np.log(q) * int(kronecker_symbol(d0, q)) / q
    return a


def run(m, xs):
    c = coins(m)
    excl = sorted(set([2] + [q for q in range(2, m + 1) if m % q == 0 and all(q % r for r in range(2, q))]))
    keep = np.ones(len(primes), dtype=bool)
    for q in excl:
        keep &= primes != q
    sig = sum(dd for dd in range(1, m + 1) if m % dd == 0)
    lam = sum(min(dd, m // dd) for dd in range(1, m + 1) if m % dd == 0)
    tot = float(sum(c.values()))
    assert abs(tot - (2 * sig - lam)) < 1e-12
    C1 = {}; C0 = {}; A = {}
    for d in c:
        ch = chi_vec(d) * keep
        C1[d] = np.cumsum(logp * ch / pf); C0[d] = np.cumsum(logp * ch); A[d] = a_lin(d, excl)
    K1 = np.cumsum(logp * keep / pf); K0 = np.cumsum(logp * keep)
    print(f"m = {m}: coins {sorted(((int(d), float(cc)) for d, cc in c.items()), reverse=True)}, sigma_1 = {sig}, lambda = {lam}, "
          f"2 sigma_1 - lambda = {2 * sig - lam}; excluded letters {excl}")
    rows = []
    for x in xs:
        i = np.searchsorted(primes, x, side='right') - 1
        S1 = x * K1[i] - K0[i]
        V = {d: x * C1[d][i] - C0[d][i] for d in c}
        F = -(lam / 2) * S1 - 0.5 * sum(float(c[d]) * V[d] for d in c)
        lin = -0.5 * sum(float(c[d]) * A[d] for d in c) * x
        fl = F + (lam / 2) * S1 - lin
        rows.append((x, F, fl, fl / np.sqrt(x)))
        if x == 800:
            trsum = sum(float(c[d]) * (S1 - V[d]) / 2 for d in c)
            print(f"   control x = 800: sum over levels of traces = {trsum:.4f}")
    for x, F, fl, r in rows:
        print(f"   x = {x:>9d}   F_m = {F:16.2f}   fluct = {fl:11.2f}   fluct/sqrt(x) = {r:8.3f}")
    rs = np.array([r for (xx, _f, _g, r) in rows if xx >= 10 ** 4])
    print(f"   fluct/sqrt(x) over x >= 10^4: min {rs.min():.3f}, max {rs.max():.3f}, mean {rs.mean():.3f}; -(2 sigma_1 - lambda) = {-(2 * sig - lam)}")


if __name__ == '__main__':
    xs = [800] + [int(round(10 ** e)) for e in np.arange(3.0, 7.01, 0.25)]
    for m in [2, 3, 5, 6]:
        run(m, xs)
