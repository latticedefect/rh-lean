#!/usr/bin/env sage
"""
008_ccm_at_framework_lambda.sage

Compute the Connes-Consani-Moscovici (2025) Weil quadratic form QW_lambda and
the real zeros of its associated entire function xi_hat(z), for lambda^2 in
{12, 13, 14} (the values used in CCM Section 6).

Construction (CCM, arXiv:2511.22755):
    QW_lambda = W_{0,2} - W_R - sum_p W_p                          (eq. 3.10/3.13)
      W_{0,2}(V_n, V_m)                                            (eq. 4.2)
      W_p(V_n, V_m): sum over prime powers p^k <= lambda^2         (eq. 4.3)
      W_R(V_n, V_m) via alpha_L, beta_L, gamma_L                   (Prop. 4.3, 4.12-4.14)
    basis V_n = kappa(U_n), |n| <= N                               (eq. 3.21)
    xi = eigenvector of QW_lambda for the smallest eigenvalue
    xi_hat(z) = 2 L^{-1/2} sin(zL/2) * sum_j xi_j / (z - 2*pi*j/L) (eq. 5.25)

The real zeros of xi_hat(z) are the spectrum of the self-adjoint operator
D_log^{(lambda,N)} (CCM Thm 5.10). This script compares them with the first ten
nontrivial zeros of zeta(1/2 + i t).

Reference: Refs/_inbox/2511.22755v1.pdf
Output: experiments/sage/ch14_number_theory/_out/008_ccm_at_framework_lambda.txt
"""
from mpmath import (mp, mpf, sqrt, log, exp, sin, cos, sinh, pi, atan, quad,
                    eigsy, matrix as mpmatrix, euler, nstr)

mp.dps = 40

# First ten nontrivial zeros of zeta(1/2 + i t) (Odlyzko tables).
ZETA = [mpf(z) for z in [
    '14.134725141734693', '21.022039638771555', '25.010857580145688',
    '30.424876125859513', '32.935061587739189', '37.586178158825671',
    '40.918719012147495', '43.327073280914999', '48.005150881167159',
    '49.773832477672302']]

N = 26                       # truncation: basis V_n for |n| <= N
LAMBDA_SQ = [12, 13, 14]     # CCM Section 6 parameter values


def build_QW(lam_sq, N):
    """Return (QW, L, idx): the (2N+1)x(2N+1) Weil-quadratic-form matrix in the
    basis V_n (|n| <= N), the period L = 2 log(lambda), and the index list."""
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
    aL = {}; bL = {}; gL = {}                                # CCM eq. 4.12-4.14
    for n in range(0, N + 1):
        aL[n] = quad(lambda x: sin(2 * PI * n * x / L) * rho(x), [0, L]) / PI
        bL[n] = quad(lambda x: x * cos(2 * PI * n * x / L) * rho(x), [0, L]) / L
        gL[n] = quad(lambda x: (cos(2 * PI * n * x / L) - exp(-x / 2)) * rho(x),
                     [0, L]) + cw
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
    for i in range(dim):                                  # enforce exact symmetry
        for j in range(i + 1, dim):
            v = (QW[i, j] + QW[j, i]) / 2
            QW[i, j] = v; QW[j, i] = v
    return QW, L, idx


def xi_hat_zeros(xi, idx, L, zlo=8, zhi=55, step='0.04'):
    """Real zeros of xi_hat(z) on [zlo, zhi] by sign change + bisection."""
    PI = pi

    def xh(z):
        z = mpf(z)
        return (2 / sqrt(L) * sin(z * L / 2)
                * sum(xi[i] / (z - 2 * PI * idx[i] / L) for i in range(len(idx))))

    zeros = []; z = mpf(zlo); step = mpf(step); prev = xh(z)
    while z < zhi:
        z2 = z + step; cur = xh(z2)
        if prev * cur < 0:
            a, b = z, z2
            for _ in range(90):
                mid = (a + b) / 2
                if xh(a) * xh(mid) < 0:
                    b = mid
                else:
                    a = mid
            zeros.append((a + b) / 2)
        prev = cur; z = z2
    return zeros


print("CCM 2025 Weil quadratic form QW_lambda  (arXiv:2511.22755)")
print(f"truncation N = {N},  working precision = {mp.dps} digits")
print()

for lam_sq in LAMBDA_SQ:
    primes = [p for p in (2, 3, 5, 7, 11, 13) if p <= lam_sq]
    QW, L, idx = build_QW(lam_sq, N)
    Eval, Q = eigsy(QW)
    kmin = min(range(QW.rows), key=lambda k: Eval[k])
    mu = Eval[kmin]
    xi = [Q[i, kmin] for i in range(QW.rows)]
    zeros = xi_hat_zeros(xi, idx, L)

    print(f"lambda^2 = {lam_sq}   lambda = {nstr(sqrt(mpf(lam_sq)), 8)}   "
          f"L = 2 log(lambda) = {nstr(L, 8)}")
    print(f"  Euler-product primes (p <= lambda^2): {primes}")
    print(f"  smallest eigenvalue of QW_lambda: {nstr(mu, 8)}")
    print(f"  real zeros of xi_hat(z) vs zeros of zeta(1/2 + i t):")
    print(f"    {'k':>2}  {'xi_hat zero':>18}  {'zeta zero':>18}  {'|difference|':>13}")
    for k in range(min(len(zeros), len(ZETA))):
        d = abs(zeros[k] - ZETA[k])
        print(f"    {k+1:>2}  {nstr(zeros[k], 13):>18}  "
              f"{nstr(ZETA[k], 13):>18}  {nstr(d, 3):>13}")
    print()
