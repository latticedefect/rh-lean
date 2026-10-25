#!/usr/bin/env sage
"""
009_ccm_mu_lambda_descent.sage

Characterize the smallest eigenvalue mu of the CCM Weil quadratic form QW_lambda
(arXiv:2511.22755) at lambda^2 = 13, as a function of the truncation N.

CCM Cor 3.8: if lim_{lambda->oo} mu_lambda = 0 then RH; their Fig. 4 shows
mu_lambda decreasing toward 0. Receipt 008 reproduces the zeta zeros (fixed by
the eigenVECTOR direction) but returns an O(1) smallest eigenVALUE. This script
isolates three quantities to characterize that eigenvalue:
  (a) mu vs N,
  (b) parity of the minimal eigenvector under n -> -n  (even: gamma xi = xi),
  (c) mu with and without the additive constant c(L)+w(L) of W_R (eq. 4.14),
      which enters every diagonal entry and hence shifts the whole spectrum.

Construction identical to 008_ccm_at_framework_lambda.sage.
Reference: Refs/_inbox/2511.22755v1.pdf
"""
from mpmath import (mp, mpf, sqrt, log, exp, sin, cos, sinh, pi, atan, quad,
                    eigsy, matrix as mpmatrix, euler, nstr, fabs)

mp.dps = 40

LAMBDA_SQ = 13
N_LIST = [8, 12, 16, 20, 24, 28]


def build_QW(lam_sq, N, include_cw=True):
    lam = sqrt(mpf(lam_sq))
    L = 2 * log(lam)
    PI = pi
    idx = list(range(-N, N + 1))
    dim = len(idx)

    def W02(n, m):                                                  # CCM eq. 4.2
        n = mpf(n); m = mpf(m)
        num = 32 * L * sinh(L / 4)**2 * (L**2 - 16 * PI**2 * n * m)
        den = (L**2 + 16 * PI**2 * n**2) * (L**2 + 16 * PI**2 * m**2)
        return num / den

    def qnm(n, m, y):                                          # CCM eq. 2.9/2.10
        if n == m:
            return 2 * (L - y) * cos(2 * PI * n * y / L) / L
        return (sin(2 * PI * m * y / L) - sin(2 * PI * n * y / L)) / (PI * (n - m))

    def Wp(n, m):                                                   # CCM eq. 4.3
        s = mpf(0)
        for p in [pp for pp in (2, 3, 5, 7, 11, 13) if pp <= lam_sq]:
            lp = log(mpf(p)); k = 1
            while True:
                y = k * lp
                if y > L:
                    break
                s += lp * mpf(p**k)**(mpf(-1) / 2) * qnm(n, m, y)
                k += 1
        return s

    rho = lambda x: exp(x / 2) / (exp(x) - exp(-x))
    eL2 = exp(L / 2)
    cw = (mpf(1) / 2 * log((eL2 - 1) / (eL2 + 1)) + atan(eL2)
          - PI / 4 + euler / 2 + mpf(1) / 2 * log(8 * PI))          # CCM p.15
    cw_used = cw if include_cw else mpf(0)
    aL = {}; bL = {}; gL = {}                                # CCM eq. 4.12-4.14
    for n in range(0, N + 1):
        aL[n] = quad(lambda x: sin(2 * PI * n * x / L) * rho(x), [0, L]) / PI
        bL[n] = quad(lambda x: x * cos(2 * PI * n * x / L) * rho(x), [0, L]) / L
        gL[n] = quad(lambda x: (cos(2 * PI * n * x / L) - exp(-x / 2)) * rho(x),
                     [0, L]) + cw_used
    A = lambda n: (aL[n] if n >= 0 else -aL[-n])
    Bb = lambda n: bL[abs(n)]
    G = lambda n: gL[abs(n)]

    def WR(n, m):                                                  # CCM Prop. 4.3
        if n == m:
            return 2 * G(n) - 2 * Bb(n)
        return (A(m) - A(n)) / (n - m)

    QW = mpmatrix(dim, dim)
    for i, n in enumerate(idx):
        for j, m in enumerate(idx):
            QW[i, j] = W02(n, m) - Wp(n, m) - WR(n, m)
    for i in range(dim):
        for j in range(i + 1, dim):
            v = (QW[i, j] + QW[j, i]) / 2
            QW[i, j] = v; QW[j, i] = v
    return QW, L, idx, cw


def smallest(QW):
    Eval, Q = eigsy(QW)
    kmin = min(range(QW.rows), key=lambda k: Eval[k])
    return Eval[kmin], [Q[i, kmin] for i in range(QW.rows)]


def parity(xi, idx):
    """max|xi_n - xi_{-n}| (even defect) and max|xi_n + xi_{-n}| (odd defect)."""
    pos = {idx[i]: xi[i] for i in range(len(idx))}
    even_defect = max(fabs(pos[n] - pos[-n]) for n in idx)
    odd_defect = max(fabs(pos[n] + pos[-n]) for n in idx)
    return even_defect, odd_defect


print("CCM 2025 Weil quadratic form: smallest-eigenvalue characterization")
print(f"lambda^2 = {LAMBDA_SQ},  precision = {mp.dps} digits")
print()

print("(a) smallest eigenvalue mu vs truncation N (constant c(L)+w(L) included):")
print(f"    {'N':>4}  {'dim':>5}  {'mu':>16}  {'even defect':>14}  {'odd defect':>14}")
for N in N_LIST:
    QW, L, idx, cw = build_QW(LAMBDA_SQ, N, include_cw=True)
    mu, xi = smallest(QW)
    ev, od = parity(xi, idx)
    print(f"    {N:>4}  {QW.rows:>5}  {nstr(mu, 10):>16}  "
          f"{nstr(ev, 3):>14}  {nstr(od, 3):>14}")

print()
print("(c) effect of the additive constant c(L)+w(L) on mu (N = 20):")
QW_with, L, idx, cw = build_QW(LAMBDA_SQ, 20, include_cw=True)
QW_without, _, _, _ = build_QW(LAMBDA_SQ, 20, include_cw=False)
mu_with, _ = smallest(QW_with)
mu_without, _ = smallest(QW_without)
print(f"    c(L)+w(L)                 = {nstr(cw, 10)}")
print(f"    mu (constant included)    = {nstr(mu_with, 10)}")
print(f"    mu (constant omitted)     = {nstr(mu_without, 10)}")
print(f"    difference                = {nstr(mu_without - mu_with, 10)}")
print(f"    2*(c(L)+w(L))             = {nstr(2 * cw, 10)}")
