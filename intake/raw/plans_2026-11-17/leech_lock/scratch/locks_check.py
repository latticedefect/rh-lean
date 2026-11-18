# Quick test (CLAUDE.md "Try it first"): the Leech (691) and Barnes-Wall (3617) locks at the first zeros of zeta.
# Run: sage -python intake/raw/plans_2026-11-17/leech_lock/scratch/locks_check.py
# Not a receipt. Integers exact in Python; analysis in mpmath at 40 digits.
#
# Weight k cusp form f (Delta at k = 12, E4*Delta at k = 16), lattice theta Theta = E_k - c f with
# c = -2k/B_k (65520/691, 16320/3617), coefficients r(n) = c (sigma_{k-1}(n) - a_f(n)) (#{v : |v|^2 = 2n}),
# Z(s) = sum r(n) n^-s, the lock zeta(s) zeta(s-k+1) = L(s,f) + Z(s)/c.
# Continuations by the standard incomplete-gamma split at t = 1 (level one, Lambda(k - s) = Lambda(s)):
#   Lambda_f(s) = (2 pi)^-s Gamma(s) L(s,f) = sum a_n [x^-s Gamma(s,x) + x^(s-k) Gamma(k-s,x)], x = 2 pi n
#   Lambda_Z(s) = same with r(n), minus 1/s + 1/(k-s) (the constant term 1 of Theta).
from mpmath import mp, mpf, mpc, gammainc, gamma, zeta, zetazero, pi, bernoulli, fabs
import sys

mp.dps = 40
NC = 160

def delta_coeffs(N):
    # q * prod_{m>=1} (1 - q^m)^24, coefficients 0..N, exact integers
    P = [0] * (N + 1)
    P[0] = 1
    for m in range(1, N + 1):
        for _ in range(24):
            for i in range(N, m - 1, -1):
                P[i] -= P[i - m]
    a = [0] * (N + 1)
    for i in range(1, N + 1):
        a[i] = P[i - 1]
    return a

def sigma(n, k):
    return sum(d ** k for d in range(1, n + 1) if n % d == 0)

def series_mul(A, B, N):
    C = [0] * (N + 1)
    for i, x in enumerate(A[: N + 1]):
        if x:
            for j in range(0, N + 1 - i):
                C[i + j] += x * B[j]
    return C

tau = delta_coeffs(NC)
E4 = [1] + [240 * sigma(n, 3) for n in range(1, NC + 1)]
f16 = series_mul(E4, tau, NC)

from fractions import Fraction

# exact Bernoulli numbers (B12 = -691/2730, B16 = -3617/510)
B = {12: Fraction(-691, 2730), 16: Fraction(-3617, 510)}
def setup(k, a):
    c = Fraction(-2 * k) / B[k]
    r = [0] + [c * (sigma(n, k - 1) - a[n]) for n in range(1, NC + 1)]
    ok_int = all(x.denominator == 1 and x >= 0 for x in r[1:])
    return c, [int(x) for x in r], ok_int

def completed(s, coeffs, k):
    s = mpc(s)
    tot = mpc(0)
    for n in range(1, NC + 1):
        if coeffs[n] == 0:
            continue
        x = 2 * pi * n
        tot += coeffs[n] * (x ** (-s) * gammainc(s, x) + x ** (s - k) * gammainc(k - s, x))
    return tot

def Lf(s, a, k):
    s = mpc(s)
    return completed(s, a, k) / ((2 * pi) ** (-s) * gamma(s))

def Zl(s, r, k):
    s = mpc(s)
    lam = completed(s, r, k) - 1 / s - 1 / (k - s)
    return lam / ((2 * pi) ** (-s) * gamma(s))

def run(k, a, name, thermo=None):
    c, r, ok = setup(k, a)
    print(f"=== weight {k}: {name}; c = -2k/B_k = {c} = {float(c):.10f}")
    print(f"  r(n) integer and >= 0 for n = 1..{NC}: {ok};  r(1) = {r[1]}, r(2) = {r[2]}, r(3) = {r[3]}, r(4) = {r[4]}")
    if thermo:
        print(f"  Thermo47 shells (r_1..r_4 = {thermo}): match = {r[1:5] == thermo}")
    cf = mpf(c.numerator) / mpf(c.denominator)
    # validation in the absolutely convergent region s0 = k + 2
    s0 = mpf(k + 2)
    Ld = sum(mpf(a[n]) / mpf(n) ** s0 for n in range(1, NC + 1))
    print(f"  validate L({k+2}): continued {mp.nstr(Lf(s0, a, k).real, 15)}  direct {mp.nstr(Ld, 15)}")
    lk = Lf(s0, a, k) + Zl(s0, r, k) / cf
    zz = zeta(s0) * zeta(s0 - (k - 1))
    print(f"  validate lock at {k+2}: L + Z/c = {mp.nstr(lk.real, 20)}, zeta zeta = {mp.nstr(zz, 20)}, diff {mp.nstr(fabs(lk - zz), 3)}")
    # functional-equation consistency of the continuation is built in; check the identity off the zeros
    for s in [mpc("0.3", "7.1"), mpc("0.8", "40.2"), mpc("2.5", "3.3")]:
        lk = Lf(s, a, k) + Zl(s, r, k) / cf
        zz = zeta(s) * zeta(s - (k - 1))
        print(f"  identity at s = {mp.nstr(s, 4)}: |L + Z/c - zeta zeta| / |zeta zeta| = {mp.nstr(fabs(lk - zz) / fabs(zz), 3)}")
    print(f"  the lock at zeros (F = Z/L, target -c = {mp.nstr(-cf, 12)}):")
    worst = mpf(0)
    for j in range(1, 11):
        rho = zetazero(j)
        L = Lf(rho, a, k); Z = Zl(rho, r, k)
        lock = L + Z / cf
        F = Z / L
        rel = fabs(lock) / fabs(L)
        worst = max(worst, rel)
        z2 = fabs(zeta(rho - (k - 1)))
        print(f"    rho_{j:2d} = 1/2 + {mp.nstr(rho.imag, 10):>12} i  |L| = {mp.nstr(fabs(L), 5):>10}  |lock|/|L| = {mp.nstr(rel, 3):>9}"
              f"  |F + c| = {mp.nstr(fabs(F + cf), 3):>9}  |zeta(rho-{k-1})| = {mp.nstr(z2, 4)}")
    print(f"  worst |lock|/|L| over rho_1..rho_10: {mp.nstr(worst, 3)}")
    # off-line control: Re s = 0.7 at the heights of the first three zeros
    for j in range(1, 4):
        s = mpc(mpf("0.7"), zetazero(j).imag)
        L = Lf(s, a, k); Z = Zl(s, r, k)
        print(f"  control Re = 0.7, t = gamma_{j}: |F + c| / c = {mp.nstr(fabs(Z / L + cf) / cf, 4)}  (nonzero: no lock)")
    # Lemma A numerically: |L(s, f)| on a grid of the strip 0 < Re s < 1, 0 <= t <= 60
    m = None
    for i in range(1, 10):
        sig = mpf(i) / 10
        for tt in range(0, 61):
            v = fabs(Lf(mpc(sig, tt), a, k))
            if m is None or v < m[0]:
                m = (v, sig, tt)
    print(f"  Lemma A on the grid Re = 0.1..0.9, t = 0..60 step 1: min |L(s, f)| = {mp.nstr(m[0], 4)} at s = {m[1]} + {m[2]} i")
    # the reflected point: |L(12 - s)| at the minimiser (Re 11..12 side, Euler-product region)
    s = mpc(m[1], m[2])
    print(f"  at the reflected point w = {k} - s: |L(w, f)| = {mp.nstr(fabs(Lf(k - s, a, k)), 6)}"
          f", |L(w) - 1| = {mp.nstr(fabs(Lf(k - s, a, k) - 1), 4)}")
    print()

run(12, tau, "Leech, Theta = E12 - (65520/691) Delta", thermo=[0, 196560, 16773120, 398034000])
run(16, f16, "BW32, Theta = E16 - (16320/3617) E4 Delta")
# Sum_{n>=2} |a_n| n^-(k-1): if < 1 then |L(w) - 1| < 1 on Re w >= k - 1 (an Euler-product-free Lemma A for Re w >= k-1)
for k, a in [(12, tau), (16, f16)]:
    S = sum(mpf(abs(a[n])) / mpf(n) ** (k - 1) for n in range(2, NC + 1))
    print(f"weight {k}: sum_(2<=n<={NC}) |a_n| n^-({k-1}) = {mp.nstr(S, 8)}")
