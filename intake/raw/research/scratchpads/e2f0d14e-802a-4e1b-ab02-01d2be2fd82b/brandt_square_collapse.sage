# Does the S_2(Gamma_0(p)) family average (cusp part of the Brandt module at prime p) keep
# squarefree indices with Moebius-like values, or only squares?
#   E_p[a(n)] = Tr T_n / dim  on the cuspidal subspace, a(n) unnormalized (weight 2).
#   Prediction (Eichler-Selberg identity term): E_p[a(n)] -> 1 if n is a square, 0 otherwise.
# Twisted probes, eta = Kronecker symbol (-4/.):
#   Moebius-on-squares:  sum_{m<=M} mu(m) eta(m) m^{-s} * E_p[a(m^2)]/m   (family does nothing)
#   Hecke-Moebius:       sum_{n<=X} eta(n) E_p[mu_f(n)] n^{-1/2-w},  main term L(2w,eta^2)/L(4w,eta^4)
#   Squarefree survival: correlation of E_p[a(c)] with mu(c) over squarefree c.
import sys
NMAX = 60
eta = lambda n: kronecker_symbol(-4, n)

def family(p):
    S = ModularSymbols(Gamma0(p), 2, sign=1).cuspidal_subspace()
    d = S.dimension()
    E = {n: QQ(S.hecke_matrix(n).trace()) / d for n in map(ZZ, range(1, NMAX + 1)) if n % p != 0}
    return d, E

def mu_f_avg(n, E):
    # E[mu_f(n)] from traces: mu_f(n) = prod_{p||n}(-a(p)) * prod_{p^2||n} p, zero if p^3 | n
    c, m = 1, 1
    for q, e in factor(n):
        if e >= 3: return 0
        if e == 1: c *= q
        else: m *= q
    return (-1) ** len(prime_divisors(c)) * m * E[c]

for p in [167, 503, 1009]:
    d, E = family(p)
    sq = [n for n in E if is_square(n) and n > 1]
    sf = [n for n in E if n > 1 and n.is_squarefree()]
    print(f"\n=== p = {p}, dim S_2 = {d}")
    print("  squares   E[a(n)] :", ", ".join(f"{n}:{float(E[n]):+.3f}" for n in sq))
    print("  squarefree E[a(c)]:", ", ".join(f"{c}:{float(E[c]):+.3f}" for c in sf[:14]))
    rms_sf = sqrt(sum(float(E[c]) ** 2 for c in sf) / len(sf))
    corr = sum(float(E[c]) * moebius(c) for c in sf) / len(sf)
    print(f"  squarefree: rms E[a(c)] = {rms_sf:.3f}   mean of E[a(c)]*mu(c) = {corr:+.4f}   (Moebius survival would give ~ +1)")
    # Hecke-Moebius average vs prediction 1_{n=m^2, m sf} * m
    dev = float(max(abs(float(mu_f_avg(n, E)) - (sqrt(n) if (is_square(n) and ZZ(isqrt(n)).is_squarefree()) else 0)) / sqrt(n)
              for n in E if gcd(n, p) == 1))
    print(f"  Hecke-Moebius: max |E[mu_f(n)] - prediction|/sqrt(n) over n<={NMAX}: {dev:.3f}")
    # Moebius-on-squares probe at s = 0.8 vs the plain Moebius partial sum
    s = 0.8
    M = int(sqrt(NMAX))
    fam = sum(moebius(m) * eta(m) * m ** (-s) * float(E[m * m]) for m in range(1, M + 1) if (m * m) in E)
    plain = sum(moebius(m) * eta(m) * m ** (-s) for m in range(1, M + 1) if (m * m) in E)
    print(f"  Moebius-on-squares probe (s=0.8, m<={M}): family {fam:+.4f}  vs plain Moebius sum {plain:+.4f}")
sys.stdout.flush()
