#!/usr/bin/env sage
"""
011_archimedean_sign_check.sage

Test which sign convention of the archimedean term W_R in the CCM Weil quadratic
form QW_lambda = W_{0,2} - W_p + s*W_R (CCM eq. 3.10 has s = -1) yields the
near-positive-semidefinite spectrum that CCM report (their Fig. 4: smallest
eigenvalue epsilon_lambda tiny and positive).

Result of receipt 010: the smallest eigenvalue of QW with s = -1 is O(1) negative
and decreasing with lambda, with no near-zero eigenvalue anywhere in the spectrum.
This script checks whether the opposite sign s = +1 recovers a near-PSD spectrum.

Reference: Refs/_inbox/2511.22755v1.pdf
"""
from mpmath import (mp, mpf, sqrt, log, exp, sin, cos, sinh, pi, atan, quad,
                    eigsy, matrix as mpmatrix, euler, nstr)


def build(lam_sq, N, dps, wr_sign):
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
        for p in [pp for pp in (2, 3, 5, 7, 11, 13) if pp <= lam_sq]:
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
            QW[i, j] = W02(n, m) - Wp(n, m) + wr_sign * WR(n, m)
    for i in range(dim):
        for j in range(i + 1, dim):
            v = (QW[i, j] + QW[j, i]) / 2; QW[i, j] = v; QW[j, i] = v
    return QW


print("Archimedean sign test: smallest eigenvalue of QW = W02 - Wp + s*WR")
print(f"  {'lambda^2':>8}  {'s=-1 (CCM eq.3.10)':>20}  {'s=+1':>14}")
for ls in [2, 4, 8]:
    em = min(eigsy(build(ls, 14, 50, mpf(-1)), eigvals_only=True))
    ep = min(eigsy(build(ls, 14, 50, mpf(+1)), eigvals_only=True))
    print(f"  {ls:>8}  {nstr(em, 6):>20}  {nstr(ep, 6):>14}")
