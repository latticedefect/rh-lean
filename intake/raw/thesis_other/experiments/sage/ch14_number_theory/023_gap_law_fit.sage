#!/usr/bin/env sage
"""
023_gap_law_fit.sage

Fit the law governing the inter-block gap between QW_+ and QW_- (the
gamma-eigenspaces of the involution V_n -> V_{-n}) across the full
range of lambda^2 tested.

Combined data:
  017: gap at lambda^2 in {13, 16, 18, 20, 25, 30, 36}
  020: gap at lambda^2 in {2, 3, 4}        (small-lambda, dps=80)
  This script: gap at lambda^2 in {5, 6, 8, 10, 12}  (fills the data gap)

Then fits log(gap) vs candidate independent variables:
  - lambda^2 itself
  - lambda = sqrt(lambda^2)
  - L = 2 log lambda
  - #primes <= lambda^2

Reports the simplest linear-in-log fit and residuals, identifies the
functional form of the law.

Reference: receipts 017 (gap-to-2nd column), 019 (parity-block at lambda^2=13),
020 (parity-block at small lambda^2, dps=80).
"""
from mpmath import (mp, mpf, sqrt, log, exp, sin, cos, sinh, pi, atan, quad,
                    eigsy, matrix as mpmatrix, euler, nstr, log10, mpc)

mp.dps = 80
N = 24
FILL_LAMBDA_SQ = [5, 6, 8, 10, 12]


def build_QW(lam_sq, N):
    lam = sqrt(mpf(lam_sq))
    L = 2 * log(lam); PI = pi
    idx = list(range(-N, N + 1)); dim = int(2 * N + 1)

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

    rho = lambda x: exp(x / 2) / (exp(x) - exp(-x))
    eL2 = exp(L / 2)
    cw = (mpf(1) / 2 * log((eL2 - 1) / (eL2 + 1)) + atan(eL2)
          - PI / 4 + euler / 2 + mpf(1) / 2 * log(8 * PI))
    aL = {}; bL = {}; gL = {}
    for n in range(0, int(N + 1)):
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


def parity_blocks(QW, N):
    dim = int(2 * N + 1)
    inv_sqrt2 = mpf(1) / sqrt(mpf(2))
    C_plus = mpmatrix(dim, int(N + 1))
    C_plus[N, 0] = mpf(1)
    for k in range(1, int(N + 1)):
        C_plus[N + k, k] = inv_sqrt2
        C_plus[N - k, k] = inv_sqrt2
    C_minus = mpmatrix(dim, int(N))
    for k in range(1, int(N + 1)):
        C_minus[N + k, k - 1] = inv_sqrt2
        C_minus[N - k, k - 1] = -inv_sqrt2
    QW_plus = C_plus.T * QW * C_plus
    QW_minus = C_minus.T * QW * C_minus
    return QW_plus, QW_minus


def num_primes_le(x):
    return sum(1 for p in (2, 3, 5, 7, 11, 13) if p <= x)


# Existing data from 017 and 020
EXISTING = {
    # lam_sq: gap
    2:  mpf('7.87309e-2'),    # 020
    3:  mpf('1.78566e-5'),    # 020
    4:  mpf('5.48526e-10'),   # 020
    13: mpf('5.564e-40'),     # 017
    16: mpf('5.019e-44'),     # 017
    18: mpf('1.878e-46'),     # 017
    20: mpf('1.475e-48'),     # 017
    25: mpf('2.42e-51'),      # 017
    30: mpf('3.679e-54'),     # 017
    36: mpf('1.759e-56'),     # 017
}

print(f"Gap-law fit  (dps = {mp.dps}, N = {N})")
print()
print(f"Filling data at lambda^2 in {FILL_LAMBDA_SQ}:")
print(f"  {'lam^2':>5}  {'#p<=lam^2':>10}  {'gap':>20}")
filled = {}
for lam_sq in FILL_LAMBDA_SQ:
    QW = build_QW(lam_sq, N)
    QW_plus, QW_minus = parity_blocks(QW, N)
    min_plus = min(eigsy(QW_plus, eigvals_only=True))
    min_minus = min(eigsy(QW_minus, eigvals_only=True))
    gap = abs(min_minus - min_plus)
    filled[lam_sq] = gap
    print(f"  {lam_sq:>5}  {num_primes_le(lam_sq):>10}  {nstr(gap, 6):>20}")

print()
print(f"Combined gap-law data (16 points, lambda^2 in [2, 36]):")
print(f"  {'lam^2':>5}  {'lam':>10}  {'L=2logl':>10}  {'#p':>3}  {'gap':>14}  {'log10(gap)':>12}")
print(f"  {'-'*5}  {'-'*10}  {'-'*10}  {'-'*3}  {'-'*14}  {'-'*12}")

data = sorted({**EXISTING, **filled}.items())
log10_gaps = []
lam_sqs = []
lams = []
Ls = []
nps = []
for lam_sq, gap in data:
    lam_val = float(sqrt(mpf(lam_sq)))
    L_val = 2 * float(log(mpf(lam_sq))) / 2  # = log(lam_sq); L = 2 log(lam) = log(lam_sq)
    np_val = num_primes_le(lam_sq)
    log10_g = float(log10(gap))
    lam_sqs.append(float(lam_sq))
    lams.append(lam_val)
    Ls.append(L_val)
    nps.append(np_val)
    log10_gaps.append(log10_g)
    print(f"  {lam_sq:>5}  {lam_val:>10.4f}  {L_val:>10.4f}  {np_val:>3}  "
          f"{nstr(gap, 4):>14}  {log10_g:>+12.3f}")


def linfit(xs, ys):
    """Linear fit y = a*x + b, return (a, b, r^2, max_residual)."""
    n = len(xs)
    mx = sum(xs) / n; my = sum(ys) / n
    num = sum((xs[i] - mx) * (ys[i] - my) for i in range(n))
    den = sum((xs[i] - mx) ** 2 for i in range(n))
    a = num / den
    b = my - a * mx
    ss_tot = sum((ys[i] - my) ** 2 for i in range(n))
    ss_res = sum((ys[i] - (a * xs[i] + b)) ** 2 for i in range(n))
    r2 = 1 - ss_res / ss_tot if ss_tot else 1
    max_res = max(abs(ys[i] - (a * xs[i] + b)) for i in range(n))
    return a, b, r2, max_res


print()
print(f"Linear-in-log fits of log10(gap):")
print(f"  {'x = ':>12}  {'slope a':>10}  {'intcpt b':>10}  {'R^2':>8}  {'max|res|':>10}")
for name, xs in [
    ("lambda^2", lam_sqs),
    ("lambda",   lams),
    ("L=log(lam^2)", Ls),
    ("#p<=lam^2", nps),
]:
    a, b, r2, mr = linfit(xs, log10_gaps)
    print(f"  {name:>12}  {a:>+10.4f}  {b:>+10.4f}  {r2:>8.5f}  {mr:>10.3f}")

print()
print("Reading the fits:")
print("  - R^2 closest to 1 with smallest max|residual| identifies the dominant law.")
print("  - If lambda^2 wins:  gap ~ exp(-c * lambda^2)")
print("  - If lambda wins:    gap ~ exp(-c * lambda)        (less aggressive shrinkage)")
print("  - If L wins:         gap ~ exp(-c * L) = lambda^{-c}  (power law in lambda)")
print("  - If #primes wins:   gap depends on the Euler-product complexity")
