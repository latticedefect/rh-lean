"""Quick test (not a receipt): the CM-point integers as Stepanov auxiliaries, against the factorial.
J(d1, d2)^2 = prod over pairs of CM points of (j(tau1) - j(tau2))^2 = Res(H_d1, H_d2)^2 for fundamental d1, d2 < -4 coprime.
Gross-Zagier (On singular moduli, Thm 1.3): J^2 = prod_{x^2 < D, x = D mod 2} F((D - x^2)/4), D = d1 d2,
F(m) = prod_{n n' = m} n^{eps(n')}, eps(l) = (d1/l) if l does not divide d1, else (d2/l), extended multiplicatively.
Only primes that are tails (or ramified) for both coins divide it.
Control: the formula against Sage's resultant of the Hilbert class polynomials on small pairs.
Test: N = J^2 as an auxiliary for the Riesz count over the primes l that are tails for both coins,
  T(X) = sum_{l} log l sum_{k: l^k <= X} (X/l^k - 1).
X_eff = the largest X at which N's l-adic valuations dominate the count prime by prime; excess = log N - T(X_eff).
Benchmark: the factorial restricted to the same primes, prod l^{v_l(X!)}, whose excess is the rounding sum_{l^k <= X} log l (1 - {X/l^k}).
Second part: the rounding forced on ANY integer that dominates the full count prime by prime: for sqrt(x) < p <= x the exponent
must be an integer >= x/p - 1, so >= floor(x/p); R(x) = sum_{sqrt x < p <= x} log p (1 - {x/p}); printed R(x)/x against gamma.
Run (repository root): sage -python intake/raw/plans_2026-11-20/gz_auxiliary/scratch/cm_integers.py
"""
import math
import numpy as np
from sage.all import kronecker_symbol, factor, hilbert_class_polynomial, ZZ, prime_range, fundamental_discriminant, gcd, euler_gamma


def eps_fn(d1, d2):
    def eps_prime(l):
        return kronecker_symbol(d1, l) if d1 % l != 0 else kronecker_symbol(d2, l)
    return eps_prime


def valuations(d1, d2):
    """l-adic valuations of J(d1,d2)^2 by the Gross-Zagier formula"""
    D = d1 * d2
    ep = eps_fn(d1, d2)
    v = {}
    r = math.isqrt(D)
    if r * r == D:
        r -= 1
    for x in range(-r, r + 1):
        if (x - D) % 2:
            continue
        m = (D - x * x) // 4
        if m <= 0:
            continue
        fm = list(factor(ZZ(m)))
        # v_l(F(m)) = sum_{n | m} eps(m/n) v_l(n); with m = prod l_i^{a_i}: sum over exponent tuples
        # eps(m/n) = prod eps(l_i)^(a_i - b_i); sum over b of [prod_i eps_i^(a_i - b_i)] * b_j
        es = [int(ep(l)) for l, a in fm]
        S = [sum(e ** (a - b) for b in range(a + 1)) for (l, a), e in zip(fm, es)]
        W = [sum(e ** (a - b) * b for b in range(a + 1)) for (l, a), e in zip(fm, es)]
        for j, (l, a) in enumerate(fm):
            c = W[j]
            for i in range(len(fm)):
                if i != j:
                    c *= S[i]
            if c:
                v[int(l)] = v.get(int(l), 0) + c
    return {l: c for l, c in v.items() if c}


def run(d1, d2, control):
    assert fundamental_discriminant(d1) == d1 and fundamental_discriminant(d2) == d2 and gcd(d1, d2) == 1
    D = d1 * d2
    v = valuations(d1, d2)
    assert all(c > 0 for c in v.values())
    logN = sum(c * math.log(l) for l, c in v.items())
    ok = ''
    if control:
        R = hilbert_class_polynomial(d1).resultant(hilbert_class_polynomial(d2))
        N = 1
        for l, c in v.items():
            N *= ZZ(l) ** c
        ok = f"  control: formula = resultant^2: {N == R * R}"
    tt = lambda l: kronecker_symbol(d1, l) != 1 and kronecker_symbol(d2, l) != 1
    assert all(tt(l) for l in v)

    def dominates(X):
        for l in prime_range(2, int(X) + 1):
            if not tt(l):
                continue
            need = 0.0; q = l
            while q <= X:
                need += X / q - 1; q *= l
            if v.get(int(l), 0) < need - 1e-12:
                return False
        return True

    lo, hi = 1.0, float(D)
    for _ in range(60):
        mid = (lo + hi) / 2
        if dominates(mid):
            lo = mid
        else:
            hi = mid
    X = lo
    T = 0.0; Ff = 0.0
    for l in prime_range(2, int(X) + 1):
        if not tt(l):
            continue
        q = l
        while q <= X:
            T += math.log(l) * (X / q - 1); Ff += math.log(l) * math.floor(X / q); q *= l
    used = sum(c * math.log(l) for l, c in v.items() if l <= X)
    print(f"d1 {d1:7d} d2 {d2:7d}  sqrt(D) {math.sqrt(D):9.1f}  primes dividing: {len(v):5d} (largest {max(v)})  log N {logN:12.2f}{ok}")
    print(f"      X_eff {X:9.2f}   T(X_eff) {T:10.2f}   excess log N - T = {logN - T:11.2f}   excess/X = {(logN - T) / X:8.3f}"
          f"   restricted factorial: excess/X = {(Ff - T) / X:6.3f}   share of log N on primes <= X_eff: {used / logN:5.3f}")


if __name__ == '__main__':
    for d1, d2, c in [(-7, -8, True), (-7, -11, True), (-11, -19, True), (-23, -31, True), (-47, -59, True),
                      (-103, -107, False), (-1019, -1031, False), (-10007, -10039, False)]:
        run(d1, d2, c)
    # the rounding forced prime by prime
    g = float(euler_gamma)
    for x in [10 ** 5, 10 ** 6, 10 ** 7]:
        P = x
        sieve = np.ones(P + 1, dtype=bool); sieve[:2] = False
        for i in range(2, int(P ** 0.5) + 1):
            if sieve[i]:
                sieve[i * i::i] = False
        pr = np.nonzero(sieve)[0].astype(np.float64)
        big = pr[pr > math.sqrt(x)]
        fr = x / big - np.floor(x / big)
        R = float(np.sum(np.log(big) * (1 - fr)))
        print(f"x {x:9d}: forced rounding over sqrt(x) < p <= x: R(x)/x = {R / x:.5f}   gamma = {g:.5f}   (gamma x - R)/sqrt(x) = {(g * x - R) / math.sqrt(x):8.3f}")
