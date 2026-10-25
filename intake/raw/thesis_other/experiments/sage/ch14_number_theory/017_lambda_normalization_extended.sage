#!/usr/bin/env sage
"""
017_lambda_normalization_extended.sage

Extend receipt 016: confirm the lambda-normalized smallest eigenvalue
  mu_norm(lambda) = eps_min(lambda) + log(lambda) = delta(lambda)
heads to 0 at larger lambda, and read its structure.

Part A: eps_min, c = -eps_min, log(lambda), delta = c - log(lambda), c/log(lambda),
        and the number of primes p <= lambda^2 in the Euler sum -- to see whether
        the residual delta tracks primes entering the sum (W_p) or the archimedean
        scale.
Part B: N-convergence of eps_min at lambda^2 = 25 (N = 16,20,24,28), to confirm the
        smallest eigenvalue is converged and delta is not a truncation artifact.

Reference: Refs/_inbox/2511.22755v1.pdf
"""
from mpmath import (mp, mpf, sqrt, log, exp, sin, cos, sinh, pi, atan, quad,
                    eigsy, matrix as mpmatrix, euler, nstr)

PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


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
        for pp in PRIMES:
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


def smallest_two(QW):
    ev = sorted(eigsy(QW, eigvals_only=True))
    return ev[0], ev[1]


mp.dps = 60
print("Part A: delta(lambda) = eps_min + log(lambda) at larger lambda (N=24, dps=60)")
print(f"  {'lam^2':>6}  {'#p<=lam^2':>9}  {'eps_min':>13}  {'log(lam)':>11}  "
      f"{'delta':>12}  {'c/log(lam)':>11}  {'gap to 2nd':>11}")
for lam_sq in [13, 16, 18, 20, 25, 30, 36]:
    QW, L = build_QW(lam_sq, 24, 60)
    e0, e1 = smallest_two(QW)
    c = -e0
    loglam = L / 2
    delta = e0 + loglam
    npr = len([p for p in PRIMES if p <= lam_sq])
    print(f"  {lam_sq:>6}  {npr:>9}  {nstr(e0,8):>13}  {nstr(loglam,7):>11}  "
          f"{nstr(delta,5):>12}  {nstr(c/loglam,6):>11}  {nstr(e1-e0,4):>11}")

print()
print("Part B: N-convergence of eps_min at lambda^2 = 25 (dps=60)")
print(f"  {'N':>4}  {'dim':>5}  {'eps_min':>14}  {'delta = eps+log(lam)':>22}")
for N in [12, 16, 20, 24, 28]:
    QW, L = build_QW(25, N, 60)
    e0 = min(eigsy(QW, eigvals_only=True))
    print(f"  {N:>4}  {2*N+1:>5}  {nstr(e0,10):>14}  {nstr(e0 + L/2,8):>22}")
