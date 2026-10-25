#!/usr/bin/env sage
"""
019_parity_block_at_lambda13.sage

Test the candidate diagnosis from receipt 009 / chapter §14.10.1:
the minimal eigenvector of QW_lambda at lambda^2 = 13 loses its pure-even
character at large N because additional near-degenerate eigenvalues enter
the spectrum bottom (the odd block has eigenvalues close to the even
block's minimum), and the eigsolve mixes them.

Method:
  1. Build QW at lambda^2 = 13, N in {8, 12, 16, 20, 24, 28}.
  2. Change basis to the gamma : V_n -> V_{-n} eigenspaces:
       E_+ : v_n = v_{-n}   (even, dim N+1)
       E_- : v_n = -v_{-n}  (odd, dim N)
     gamma commutes with QW (verified in receipt 005), so QW preserves
     the splitting: QW = QW_+ (+) QW_- in this basis.
  3. Restrict QW to QW_+ and QW_-, find min eigenvalue of each.
  4. If min(QW_+) is stable at the value 009 reports (-1.307376561),
     the even-block minimum is N-converged and is the framework mu.
  5. Compute gap = min(QW_-) - min(QW_+). Small gap at large N would
     explain the eigsolve mixing in 009.
  6. Project the full-QW minimal eigenvector onto E_+ and E_-:
     report ||proj_+ xi|| and ||proj_- xi||. At small N the full eigsolve
     should give a near-pure even (||xi_+|| ~ 1, ||xi_-|| ~ 0); at large N
     a mixture (||xi_-|| > 0) iff the gap is small.

Outcome:
  - Verifies the diagnosis if min(QW_+) is stable AND the gap shrinks
    AND the full eigsolve's eigenvector loses purity in tandem.
  - Rules out the diagnosis (and indicates a different mechanism) if
    min(QW_+) varies, or the gap stays large but eigsolve still mixes.

Reference: Refs/_inbox/2511.22755v1.pdf (CCM 2025 Theorem 1.1).
"""
from mpmath import (mp, mpf, sqrt, log, exp, sin, cos, sinh, pi, atan, quad,
                    eigsy, matrix as mpmatrix, euler, nstr, norm)

mp.dps = 40

LAMBDA_SQ = 13
N_LIST = [8, 12, 16, 20, 24, 28]


def build_QW(lam_sq, N):
    """Build CCM Weil quadratic form QW_lambda^N (matches 008/009 build_QW)."""
    lam = sqrt(mpf(lam_sq))
    L = 2 * log(lam)
    PI = pi
    idx = list(range(-N, N + 1))
    dim = len(idx)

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


def parity_blocks(QW, N):
    """
    Restrict QW to the even and odd gamma-eigenspaces.
    Standard indexing: position N+k corresponds to index k in [-N, N].
    gamma sends position i to position dim-1-i.

    Orthonormal basis for E_+ (dim N+1):
      e_0^+ = V_0 (position N)
      e_k^+ = (V_k + V_{-k}) / sqrt(2)  for k = 1..N
    Orthonormal basis for E_- (dim N):
      e_k^- = (V_k - V_{-k}) / sqrt(2)  for k = 1..N
    """
    dim = int(2 * N + 1)
    inv_sqrt2 = mpf(1) / sqrt(mpf(2))

    # Build column matrix for the even basis (dim x (N+1))
    dim_plus = int(N + 1)
    C_plus = mpmatrix(dim, dim_plus)
    C_plus[N, 0] = mpf(1)  # e_0^+ = V_0
    for k in range(1, int(N + 1)):
        C_plus[N + k, k] = inv_sqrt2
        C_plus[N - k, k] = inv_sqrt2

    # Build column matrix for the odd basis (dim x N)
    dim_minus = int(N)
    C_minus = mpmatrix(dim, dim_minus)
    for k in range(1, int(N + 1)):
        C_minus[N + k, k - 1] = inv_sqrt2
        C_minus[N - k, k - 1] = -inv_sqrt2

    # Restrict QW: QW_+ = C_+^T QW C_+, QW_- = C_-^T QW C_-
    QW_plus = C_plus.T * QW * C_plus
    QW_minus = C_minus.T * QW * C_minus

    return QW_plus, QW_minus


def project_onto_parity(xi, dim):
    """
    Project xi (in the standard basis) onto E_+ and E_-.
    proj_+ xi = (xi + gamma xi) / 2;  gamma sends position i -> dim-1-i.
    proj_- xi = (xi - gamma xi) / 2.
    Return (||proj_+ xi||, ||proj_- xi||).
    """
    xi_plus = [(xi[i] + xi[dim - 1 - i]) / 2 for i in range(dim)]
    xi_minus = [(xi[i] - xi[dim - 1 - i]) / 2 for i in range(dim)]
    norm_plus = sqrt(sum(x * x for x in xi_plus))
    norm_minus = sqrt(sum(x * x for x in xi_minus))
    return norm_plus, norm_minus


print(f"Parity-block test for QW_lambda at lambda^2 = {LAMBDA_SQ}, dps = {mp.dps}")
print(f"  Splits QW into its gamma-eigenspaces: E_+ (dim N+1) and E_- (dim N).")
print(f"  Reports min eigenvalue of each block separately, gap, and parity")
print(f"  of the full eigsolve's minimal eigenvector.")
print()
print(f"  {'N':>3}  {'dim':>4}  {'min(QW_+)':>16}  {'min(QW_-)':>16}  "
      f"{'gap = -__-_+':>13}  {'||xi_+||':>10}  {'||xi_-||':>10}")
print(f"  {'-'*3}  {'-'*4}  {'-'*16}  {'-'*16}  {'-'*13}  {'-'*10}  {'-'*10}")

for N in N_LIST:
    QW = build_QW(LAMBDA_SQ, N)
    QW_plus, QW_minus = parity_blocks(QW, N)

    # min eigenvalues of each block
    eigs_plus = list(eigsy(QW_plus, eigvals_only=True))
    eigs_minus = list(eigsy(QW_minus, eigvals_only=True))
    min_plus = min(eigs_plus)
    min_minus = min(eigs_minus)
    gap = min_minus - min_plus

    # Full eigsolve, project minimal eigenvector onto E_+ and E_-
    Eval, Q = eigsy(QW)
    kmin = min(range(QW.rows), key=lambda k: Eval[k])
    xi = [Q[i, kmin] for i in range(QW.rows)]
    np, nm = project_onto_parity(xi, 2 * N + 1)

    print(f"  {N:>3}  {2*N+1:>4}  {nstr(min_plus, 11):>16}  {nstr(min_minus, 11):>16}  "
          f"{nstr(gap, 7):>13}  {nstr(np, 6):>10}  {nstr(nm, 6):>10}")

print()
print("Reading the table:")
print("  - If min(QW_+) is stable at the value 009 reports, the even-block minimum")
print("    is the converged framework mu_lambda.")
print("  - If gap shrinks with N, the odd-block minimum is closing on the even-block")
print("    minimum and the full eigsolve will mix them at large N.")
print("  - If ||xi_-|| grows with N in tandem with the gap shrinking, the diagnosis")
print("    is verified: the eigsolve at large N returns a mixture of near-degenerate")
print("    even and odd modes, not the pure even minimum.")
