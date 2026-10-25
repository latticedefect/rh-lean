#!/usr/bin/env sage
"""
016_lambda_normalization_constant.sage

Identify the lambda-normalization constant c(lambda) of the CCM Weil quadratic
form (arXiv:2511.22755).

Empirical fact (receipts 008-010): the minimal eigenvector xi of the raw form QW
reproduces the zeta zeros (zeros of xi_hat to 1e-16), but the minimal eigenVALUE
is O(1) negative and N-stable (009), while CCM's epsilon_lambda (Fig 4) is
exponentially tiny. Same eigenvector + different eigenvalue => the two forms differ
by a uniform shift:  QW_mine = QW_CCM - c(lambda) I,  so c(lambda) = -eps_min.

This script computes c(lambda) = -eps_min(lambda) at high precision over a range of
lambda and compares it to candidate closed forms:
  log(lambda) = L/2,   (gamma + log 4pi)/2,   the archimedean theta scale.
Goal: identify c(lambda) and test whether eps_min + c(lambda) collapses toward the
exponentially small prolate defect ~ exp(-4 pi lambda^2) (CCM Lemma 7.2).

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
        for pp in (2, 3, 5, 7, 11, 13):
            if pp > lam_sq:
                continue
            lp = log(mpf(pp)); k = 1
            while True:
                y = k * lp
                if y > L:
                    break
                s += lp * mpf(pp**k)**(mpf(-1) / 2) * qnm(n, m, y); k += 1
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
    return QW, L


mp.dps = 50
print("lambda-normalization constant c(lambda) = -eps_min")
print(f"  {'lam^2':>6}  {'c=-eps_min':>13}  {'log(lambda)':>12}  {'c-log(lam)':>12}  "
      f"{'c/log(lam)':>11}")
data = []
for lam_sq in [2, 3, 4, 5, 6, 8, 10, 13, 16]:
    QW, L = build_QW(lam_sq, 20, 50)
    eps = min(eigsy(QW, eigvals_only=True))
    c = -eps
    loglam = L / 2
    data.append((lam_sq, c, loglam))
    print(f"  {lam_sq:>6}  {nstr(c,8):>13}  {nstr(loglam,8):>12}  "
          f"{nstr(c-loglam,6):>12}  {nstr(c/loglam,6):>11}")

print()
print("candidate constants at lambda^2 = 13:")
QW, L = build_QW(13, 20, 50)
eps = min(eigsy(QW, eigvals_only=True))
c = -eps
half_g_log4pi = (euler + log(4 * pi)) / 2
print(f"  c = -eps_min            = {nstr(c, 8)}")
print(f"  log(lambda) = L/2       = {nstr(L/2, 8)}")
print(f"  (gamma + log 4pi)/2     = {nstr(half_g_log4pi, 8)}")
print(f"  (1/4) log(lam^2/(2pi))  = {nstr(log(mpf(13)/(2*pi))/4, 8)}")
print(f"  c - log(lambda)         = {nstr(c - L/2, 8)}")
