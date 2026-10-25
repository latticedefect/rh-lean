#!/usr/bin/env sage
"""
013_strip_lightcone_lambda_norm.sage

CCM (arXiv:2511.22755) Theorem 5.10 forms the self-adjoint operator on the
QUOTIENT E_N / C.xi with the inner product QW_lambda - eps_N<.,.>; the quotient
direction is delta_N = (1/sqrt L) sum_n V_n, i.e. the CONSTANT vector in the V_n
basis -- the photon / Eisenstein direction (the "light cone" mode, Ch13 13.1.14b).

Receipts 008-011 read the smallest eigenvalue of the FULL form (which includes
that photon direction) and got an O(1) negative value. This script instead
"strips the light cone": projects the photon (constant) direction out and reports
the spectrum of QW on its orthogonal complement c^perp, across a range of lambda.

For each lambda^2 it prints:
  - full smallest eigenvalue (baseline, with photon),
  - smallest eigenvalue of the photon-stripped form on c^perp,
  - whether the stripped form is positive-semidefinite on c^perp,
to test whether stripping the photon yields the positivity CCM's criterion needs
and how the stripped smallest eigenvalue scales with lambda (the lambda normalization).

Reference: Refs/_inbox/2511.22755v1.pdf
"""
from mpmath import (mp, mpf, sqrt, log, exp, sin, cos, sinh, pi, atan, quad,
                    eigsy, matrix as mpmatrix, euler, nstr)


def build_QW(lam_sq, N, dps):
    mp.dps = dps
    lam = sqrt(mpf(lam_sq)); L = 2 * log(lam); PI = pi
    idx = list(range(-N, N + 1)); dim = len(idx)

    def W02(n, m):
        n = mpf(n); m = mpf(m)
        return (32 * L * sinh(L / 4)**2 * (L**2 - 16 * PI**2 * n * m)
                / ((L**2 + 16 * PI**2 * n**2) * (L**2 + 16 * PI**2 * m**2)))

    def qnm(n, m, y):
        if n == m:
            return 2 * (L - y) * cos(2 * PI * n * y / L) / L
        return (sin(2 * PI * m * y / L) - sin(2 * PI * n * y / L)) / (PI * (n - m))

    def Wp(n, m):
        s = mpf(0)
        for p in [pp for pp in (2, 3, 5, 7, 11, 13, 17, 19, 23) if pp <= lam_sq]:
            lp = log(mpf(p)); k = 1
            while True:
                y = k * lp
                if y > L:
                    break
                s += lp * mpf(p**k)**(mpf(-1) / 2) * qnm(n, m, y); k += 1
        return s

    rho = lambda x: exp(x / 2) / (exp(x) - exp(-x)); eL2 = exp(L / 2)
    cw = (mpf(1) / 2 * log((eL2 - 1) / (eL2 + 1)) + atan(eL2)
          - PI / 4 + euler / 2 + mpf(1) / 2 * log(8 * PI))
    aL = {}; bL = {}; gL = {}
    for n in range(0, N + 1):
        aL[n] = quad(lambda x: sin(2 * PI * n * x / L) * rho(x), [0, L]) / PI
        bL[n] = quad(lambda x: x * cos(2 * PI * n * x / L) * rho(x), [0, L]) / L
        gL[n] = quad(lambda x: (cos(2 * PI * n * x / L) - exp(-x / 2)) * rho(x),
                     [0, L]) + cw
    A = lambda n: (aL[n] if n >= 0 else -aL[-n]); Bb = lambda n: bL[abs(n)]
    G = lambda n: gL[abs(n)]

    def WR(n, m):
        if n == m:
            return 2 * G(n) - 2 * Bb(n)
        return (A(m) - A(n)) / (n - m)

    QW = mpmatrix(dim, dim)
    for i, n in enumerate(idx):
        for j, m in enumerate(idx):
            QW[i, j] = W02(n, m) - Wp(n, m) - WR(n, m)
    for i in range(dim):
        for j in range(i + 1, dim):
            v = (QW[i, j] + QW[j, i]) / 2; QW[i, j] = v; QW[j, i] = v
    return QW


def strip_photon(QW):
    """Project out the constant (photon / delta_N) direction: M = P QW P with
    P = I - c c^T, c = (1,...,1)/sqrt(dim). Returns the spectrum of M (the
    direction along c gives a 0 eigenvalue; the rest is the c^perp spectrum)."""
    dim = int(QW.rows)
    cval = mpf(1) / sqrt(mpf(dim))
    c = [cval] * dim
    # P = I - c c^T
    P = mpmatrix(dim, dim)
    for i in range(dim):
        for j in range(dim):
            P[i, j] = (mpf(1) if i == j else mpf(0)) - c[i] * c[j]
    M = P * QW * P
    for i in range(dim):
        for j in range(i + 1, dim):
            v = (M[i, j] + M[j, i]) / 2; M[i, j] = v; M[j, i] = v
    return list(eigsy(M, eigvals_only=True))


print("Strip-the-photon test: spectrum of QW on c^perp (photon direction removed)")
print(f"  {'lam^2':>6}  {'full min eig':>14}  {'stripped min (c^perp)':>22}  {'PSD on c^perp?':>14}")
for lam_sq in [2, 3, 4, 6, 8, 12, 16, 20, 25]:
    QW = build_QW(lam_sq, 22, 40)
    full_min = min(eigsy(QW, eigvals_only=True))
    spec = sorted(strip_photon(QW))
    # the eigenvalue closest to 0 is the stripped photon direction; drop it
    tol = mpf(10) ** (-20)
    nonzero = [e for e in spec if abs(e) > tol]
    stripped_min = min(nonzero) if nonzero else mpf(0)
    psd = all(e > -tol for e in nonzero)
    print(f"  {lam_sq:>6}  {nstr(full_min, 6):>14}  {nstr(stripped_min, 6):>22}  {str(psd):>14}")
