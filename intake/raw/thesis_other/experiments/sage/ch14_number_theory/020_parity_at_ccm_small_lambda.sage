#!/usr/bin/env sage
"""
020_parity_at_ccm_small_lambda.sage

Test whether the double degeneracy of the smallest eigenvalue of QW_lambda
(found at lambda^2 = 13 by receipt 019, and verified across lambda^2 in
[13, 36] by receipt 017's gap-to-2nd column) also holds at the SMALL lambda
where CCM Fig 4 reports an exponentially-small epsilon_lambda (~10^{-100}
at lambda^2 ~ 2).

Two possibilities motivate this receipt:
  (a) Small-lambda regime ALSO shows degeneracy: CCM's "assumed simple"
      hypothesis (Thm 1.1) is wrong everywhere, just below their reported
      numerical precision at lambda^2 in {2, 3, 4}.
  (b) Small-lambda regime shows a RESOLVABLE gap: degeneracy onset is
      somewhere between lambda^2 = 4 and lambda^2 = 13, and CCM's published
      numerics live in the simple regime while framework values live in
      the degenerate regime.

Method (matches 019):
  - Build QW at lambda^2 in {2, 3, 4} at N = 24, dps = 80 (high precision so
    the floor of detectable gaps is well below CCM Fig 4's 10^{-100}).
  - Decompose QW = QW_+ (+) QW_- in the gamma-eigenspaces of n -> -n.
  - Compute smallest eigenvalues of QW_+ and QW_- separately.
  - Report the inter-block gap min(QW_-) - min(QW_+) and the full eigsolve's
    gap to 2nd eigenvalue.
  - Project the full-QW minimal eigenvector onto E_+ and E_- (parity content).

Outcome:
  - Inter-block gap << dps^-1 floor across all small lambda  =>  possibility
    (a): degeneracy is generic, CCM's hypothesis fails throughout.
  - Inter-block gap >> precision floor at small lambda but tiny at lambda >= 13
    =>  possibility (b): degeneracy onset is between lambda^2 = 4 and 13,
    requires structural explanation (an emergent symmetry at large lambda).

Reference: Refs/_inbox/2511.22755v1.pdf (CCM 2025 Theorem 1.1 + Fig 4).
Companion receipts: 019 (parity at lambda^2 = 13), 017 (gap-to-2nd vs lambda).
"""
from mpmath import (mp, mpf, sqrt, log, exp, sin, cos, sinh, pi, atan, quad,
                    eigsy, matrix as mpmatrix, euler, nstr)

mp.dps = 80     # well below CCM Fig 4's reported epsilon ~ 10^{-100}

LAMBDA_SQ_LIST = [2, 3, 4]
N = 24


def build_QW(lam_sq, N):
    """Build CCM Weil quadratic form QW_lambda^N (matches 008/009/019)."""
    lam = sqrt(mpf(lam_sq))
    L = 2 * log(lam)
    PI = pi
    idx = list(range(-N, N + 1))
    dim = int(2 * N + 1)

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
    """Decompose QW into gamma-eigenspaces (matches 019)."""
    dim = int(2 * N + 1)
    inv_sqrt2 = mpf(1) / sqrt(mpf(2))
    dim_plus = int(N + 1)
    dim_minus = int(N)

    C_plus = mpmatrix(dim, dim_plus)
    C_plus[N, 0] = mpf(1)
    for k in range(1, int(N + 1)):
        C_plus[N + k, k] = inv_sqrt2
        C_plus[N - k, k] = inv_sqrt2

    C_minus = mpmatrix(dim, dim_minus)
    for k in range(1, int(N + 1)):
        C_minus[N + k, k - 1] = inv_sqrt2
        C_minus[N - k, k - 1] = -inv_sqrt2

    QW_plus = C_plus.T * QW * C_plus
    QW_minus = C_minus.T * QW * C_minus
    return QW_plus, QW_minus


def project_onto_parity(xi, dim):
    """||proj_+ xi|| and ||proj_- xi||."""
    xi_plus = [(xi[i] + xi[dim - 1 - i]) / 2 for i in range(dim)]
    xi_minus = [(xi[i] - xi[dim - 1 - i]) / 2 for i in range(dim)]
    nplus = sqrt(sum(x * x for x in xi_plus))
    nminus = sqrt(sum(x * x for x in xi_minus))
    return nplus, nminus


print(f"Small-lambda parity-block test  (dps = {mp.dps}, N = {N})")
print(f"  Tests whether the doubly-degenerate minimum (found by 019 at lambda^2=13")
print(f"  and uniformly across [13, 36] by 017's gap column) also holds at the")
print(f"  small lambda where CCM Fig 4 reports exponentially-small epsilon_lambda.")
print()
print(f"  {'lam^2':>5}  {'eps_min':>22}  {'gap = -__-_+':>18}  {'gap to 2nd':>14}  {'||xi_+||':>11}  {'||xi_-||':>11}")
print(f"  {'-'*5}  {'-'*22}  {'-'*18}  {'-'*14}  {'-'*11}  {'-'*11}")

for lam_sq in LAMBDA_SQ_LIST:
    QW = build_QW(lam_sq, N)
    QW_plus, QW_minus = parity_blocks(QW, N)

    eigs_plus = sorted(list(eigsy(QW_plus, eigvals_only=True)))
    eigs_minus = sorted(list(eigsy(QW_minus, eigvals_only=True)))
    min_plus = eigs_plus[0]
    min_minus = eigs_minus[0]
    inter_block_gap = min_minus - min_plus

    # Full eigsolve for the 2nd-smallest gap
    full_eigs = sorted(list(eigsy(QW, eigvals_only=True)))
    eps_min = full_eigs[0]
    gap_to_2nd = full_eigs[1] - full_eigs[0]

    # Parity projection of the minimal eigenvector
    Eval, Q = eigsy(QW)
    kmin = min(range(QW.rows), key=lambda k: Eval[k])
    xi = [Q[i, kmin] for i in range(QW.rows)]
    nplus, nminus = project_onto_parity(xi, int(2 * N + 1))

    print(f"  {lam_sq:>5}  {nstr(eps_min, 14):>22}  {nstr(inter_block_gap, 6):>18}  "
          f"{nstr(gap_to_2nd, 6):>14}  {nstr(nplus, 6):>11}  {nstr(nminus, 6):>11}")

print()
print("Reading the table:")
print("  - eps_min: smallest eigenvalue of full QW at this lambda.")
print("  - gap = min(QW_-) - min(QW_+): the inter-block gap.")
print("    If << precision floor at dps=80 (i.e. << 10^{-78}), the minimum is")
print("    degenerate to within precision (matches 019 at lambda^2=13).")
print("    If >> precision floor, the minimum is genuinely simple at this lambda.")
print("  - gap to 2nd: independent check of degeneracy via full eigsolve.")
print("  - ||xi_+|| / ||xi_-||: parity content of the eigsolve's eigenvector.")
print("    Pure even at small lambda + simple minimum  =>  CCM's hypothesis holds")
print("    in the small-lambda regime; degeneracy onset is somewhere in (4, 13).")
