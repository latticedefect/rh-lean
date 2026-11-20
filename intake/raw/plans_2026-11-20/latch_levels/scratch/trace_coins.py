"""Quick test (not a receipt): the Brandt trace at level p as a count of coins for which the letter p is tails.
Eichler's trace formula (Gross, Heights and the special values of L-series, Prop. 1.9), weight 2, prime level p:
  Tr B_p(m) = sum_{s in Z, s^2 <= 4m} H_p(4m - s^2),   H_p(0) = (p - 1)/24,
  H_p(N) = sum over orders O of discriminant d = -N/f^2 (f^2 | N, d = 0, 1 mod 4) of (1/2)(1 - {O/p}) h(d)/u(d),
with {O/p} = 1 if p divides the conductor of O, else the Kronecker symbol (d/p): the coin chi_d at the letter p
(heads = p splits = no embedding of O in the quaternion algebra at p; tails = inert = embeddings), u(-3) = 3, u(-4) = 2, else 1.
Checked against Sage's BrandtModule(p).hecke_matrix(m).trace().
Second part: summed over the levels p <= x with the Riesz weight log p (x/p - 1), the traces are the tails counts of the coins
chi_d with the class numbers as multiplicities: sum_p log p (x/p - 1) Tr B_p(m) = sum_d c_m(d) T_d(x) + (identity term),
T_d(x) = sum_{p <= x} log p (x/p - 1) (1 - {d/p})/2.
Run (repository root): sage -python intake/raw/plans_2026-11-20/latch_levels/scratch/trace_coins.py
"""
from sage.all import BrandtModule, kronecker_symbol, pari, prime_range, QQ, is_square, fundamental_discriminant, isqrt, log, RR


def orders(N):
    """discriminants d = -N/f^2 of the orders containing the order of discriminant -N"""
    out = []
    f = 1
    while f * f <= N:
        if N % (f * f) == 0:
            d = -N // (f * f)
            if d % 4 in (0, 1):
                out.append(d)
        f += 1
    return out


def u(d):
    return 3 if d == -3 else (2 if d == -4 else 1)


def coin(d, p):
    d0 = fundamental_discriminant(d)
    cond = isqrt(d // d0)
    return 1 if cond % p == 0 else kronecker_symbol(d, p)


def Hp(N, p):
    if N == 0:
        return QQ(p - 1) / 24
    return sum(QQ(1) / 2 * (1 - coin(d, p)) * QQ(int(pari(d).qfbclassno())) / u(d) for d in orders(N))


def trace_formula(p, m):
    s = 0
    tot = 0
    while s * s <= 4 * m:
        tot += (1 if s == 0 else 2) * Hp(4 * m - s * s, p)
        s += 1
    return tot


if __name__ == '__main__':
    bad = 0; n = 0
    for p in [11, 23, 37, 59, 101, 167]:
        M = BrandtModule(p)
        row = []
        for m in range(1, 13):
            if m % p == 0:
                continue
            a = M.hecke_matrix(m).trace(); b = trace_formula(p, m)
            n += 1; bad += (a != b)
            row.append(f"{a}")
        print(f"p {p:4d} dim {M.dimension():3d}  Tr B_p(m), m = 1..12: {' '.join(row)}")
    print(f"trace formula against Sage: {n - bad} of {n} agree")
    # levels summed: the tails counts of the coins
    for m in [2, 3, 5, 6]:
        for x in [200, 800]:
            lhs = 0; rhs = 0; ident = 0
            coeff = {}
            s = 0
            while s * s < 4 * m:
                for d in orders(4 * m - s * s):
                    coeff[d] = coeff.get(d, 0) + (1 if s == 0 else 2) * QQ(int(pari(d).qfbclassno())) / u(d)
                s += 1
            for p in prime_range(2, x + 1):
                if m % p == 0 or p == 2:
                    continue
                w = RR(log(p)) * (RR(x) / p - 1)
                lhs += w * RR(BrandtModule(p).hecke_matrix(m).trace())
                rhs += w * sum(RR(c) * (1 - coin(d, p)) / 2 for d, c in coeff.items())
            sig = sum(dd for dd in range(1, m + 1) if m % dd == 0)
            print(f"m {m} x {x:4d}: sum over levels of traces {lhs:14.4f}   sum over coins of class number x tails count {rhs:14.4f}"
                  f"   coins: {sorted(coeff.items(), reverse=True)}  sigma_1(m) = {sig}")
