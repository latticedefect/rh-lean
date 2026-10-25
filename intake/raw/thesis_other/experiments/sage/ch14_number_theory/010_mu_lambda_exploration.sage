#!/usr/bin/env sage
"""
010_mu_lambda_exploration.sage

Exploratory: characterize the spectrum of the CCM Weil quadratic form QW_lambda
(arXiv:2511.22755) across a range of lambda, to locate the eigenvalue that plays
the role of CCM's epsilon_lambda (their Cor 3.8 / Fig 4, the quantity whose
limit -> 0 gives RH).

Two probes:
  (A) full spectrum at small lambda^2 in {2, 3, 4}, high precision (dps=60),
      to see whether a near-zero eigenvalue exists (CCM Fig 4 shows
      epsilon_lambda ~ 1e-50 at lambda^2 = 2) or whether all eigenvalues are O(1).
  (B) smallest eigenvalue mu vs lambda^2 over a wide range, to read the trend
      (CCM eq 3.27: mu monotone decreasing in lambda; Cor 3.8: mu -> 0 => RH).

No interpretation is asserted; the script reports numbers.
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
        num = 32 * L * sinh(L / 4)**2 * (L**2 - 16 * PI**2 * n * m)
        den = (L**2 + 16 * PI**2 * n**2) * (L**2 + 16 * PI**2 * m**2)
        return num / den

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
                s += lp * mpf(p**k)**(mpf(-1) / 2) * qnm(n, m, y)
                k += 1
        return s

    rho = lambda x: exp(x / 2) / (exp(x) - exp(-x))
    eL2 = exp(L / 2)
    cw = (mpf(1) / 2 * log((eL2 - 1) / (eL2 + 1)) + atan(eL2)
          - PI / 4 + euler / 2 + mpf(1) / 2 * log(8 * PI))
    aL = {}; bL = {}; gL = {}
    for n in range(0, N + 1):
        aL[n] = quad(lambda x: sin(2 * PI * n * x / L) * rho(x), [0, L]) / PI
        bL[n] = quad(lambda x: x * cos(2 * PI * n * x / L) * rho(x), [0, L]) / L
        gL[n] = quad(lambda x: (cos(2 * PI * n * x / L) - exp(-x / 2)) * rho(x),
                     [0, L]) + cw
    A = lambda n: (aL[n] if n >= 0 else -aL[-n])
    Bb = lambda n: bL[abs(n)]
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
            v = (QW[i, j] + QW[j, i]) / 2
            QW[i, j] = v; QW[j, i] = v
    return QW


print("=" * 70)
print("(A) full spectrum at small lambda^2 (dps=60, N=14):")
print("    looking for a near-zero eigenvalue (CCM epsilon_lambda)")
print("=" * 70)
for lam_sq in [2, 3, 4]:
    QW = build_QW(lam_sq, 14, 60)
    E = sorted(list(eigsy(QW, eigvals_only=True)), key=lambda z: abs(z))
    print(f"\nlambda^2 = {lam_sq}: eigenvalues ordered by |.|, smallest 6 in magnitude:")
    for e in E[:6]:
        print(f"    {nstr(e, 8)}")
    print(f"    (most negative eigenvalue: {nstr(min(E), 8)})")

print()
print("=" * 70)
print("(B) smallest eigenvalue mu vs lambda^2 (dps=40, N=24):")
print("    CCM eq 3.27: mu decreasing in lambda;  Cor 3.8: mu -> 0 => RH")
print("=" * 70)
print(f"    {'lambda^2':>9}  {'lambda':>10}  {'mu (smallest)':>16}  {'mu closest to 0':>16}")
for lam_sq in [2, 3, 4, 6, 8, 12, 16, 20, 25]:
    QW = build_QW(lam_sq, 24, 40)
    E = list(eigsy(QW, eigvals_only=True))
    mu_min = min(E)
    mu_near0 = min(E, key=lambda z: abs(z))
    print(f"    {lam_sq:>9}  {nstr(sqrt(mpf(lam_sq)),7):>10}  "
          f"{nstr(mu_min, 9):>16}  {nstr(mu_near0, 9):>16}")
