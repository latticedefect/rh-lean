#!/usr/bin/env python3.12
"""
22_prolate_jacobi_operator.py   --  DATA ONLY (no conclusions in this file)

Phase A: build the Connes-Consani-Moscovici prolate operator as its EXACT Jacobi
(tridiagonal) matrix and report the positive(IR) / negative(Sonin) spectral split.

Prolate operator (CCM 2024, Definition 2.2):   W_lambda = -S^2 + lambda^2 N
  S = scaling operator (Jacobi: zero diag, off-diag sqrt((n+1/2)(n+1)), Prop 3.3)
  N = number/grading operator (diagonal).

Restricted to the even/odd Hermite subspaces H^+, H^-, W_lambda is the Jacobi
matrix of Prop 3.5 (Eq 27-28), EXACT (this is the correct self-adjoint extension;
a naive whole-line finite-difference discretization fails -- it produces a
grid-scale sea of spurious negative eigenvalues, confirming CCM's "delicate
self-adjoint extension" remark):

  W_lambda^+ :  a_n = (1/4) sqrt((4n+1)(4n+2)(4n+3)(4n+4))
                b_n = -8n^2 - 2n - 3/4 + 2 pi lambda^2 (8n+1)
  W_lambda^- :  a_n = (1/4) sqrt((4n+3)(4n+4)(4n+5)(4n+6))
                b_n = -8n^2 - 10n - 15/4 + 2 pi lambda^2 (8n+5)

The diagonal -> -inf like -8n^2, so W_lambda has FINITELY many positive
eigenvalues (the IR sector; their E-images give the low-lying zeta zeros, CCM
[11], reproduced in Phase B) and a negative tail (the Sonin space = UV / squares
of zeros, Connes-Moscovici PNAS 2022).

Run:  python3.12 22_prolate_jacobi_operator.py
"""

import numpy as np
from scipy.linalg import eigh_tridiagonal

np.set_printoptions(suppress=True, linewidth=120)
PI = np.pi


# ----------------------------------------------------------------------
# scaling operator S (exact Jacobi) and the perfect square S^2
# ----------------------------------------------------------------------
def scaling_offdiag(N):
    n = np.arange(N - 1, dtype=float)
    return np.sqrt((n + 0.5) * (n + 1.0))            # a_n = sqrt((n+1/2)(n+1))


def report_scaling(N):
    off = scaling_offdiag(N)
    ev = eigh_tridiagonal(np.zeros(N), off, eigvals_only=True)
    S = np.diag(off, 1) + np.diag(off, -1)
    s2 = np.linalg.eigvalsh(S @ S)
    print(f"  scaling S (N={N}): off a_0..a_4 = {off[:5]}")
    print(f"    Spec(S) symmetric about 0 (dilation generator): "
          f"range [{ev.min():.3f},{ev.max():.3f}], max|lam+lam_rev|={np.max(np.abs(ev+ev[::-1])):.1e}")
    print(f"    Spec(S^2) >= 0 (perfect square): min={s2.min():.4e}, max={s2.max():.1f}")


# ----------------------------------------------------------------------
# prolate operator W_lambda^+/- as exact Jacobi matrices (Prop 3.5)
# ----------------------------------------------------------------------
def prolate_jacobi(lam, N, parity="+"):
    n = np.arange(N, dtype=float)
    if parity == "+":
        b = -8 * n**2 - 2 * n - 0.75 + 2 * PI * lam**2 * (8 * n + 1)
        k = np.arange(N - 1, dtype=float)
        a = 0.25 * np.sqrt((4*k+1) * (4*k+2) * (4*k+3) * (4*k+4))
    else:
        b = -8 * n**2 - 10 * n - 15/4 + 2 * PI * lam**2 * (8 * n + 5)
        k = np.arange(N - 1, dtype=float)
        a = 0.25 * np.sqrt((4*k+3) * (4*k+4) * (4*k+5) * (4*k+6))
    return b, a


def stable_spectrum(lam, parity="+", N1=700, N2=1100, tol=1e-3, window=400.0):
    """N-stable eigenvalues near 0: those matching between truncations N1 and N2.
    Unmatched eigenvalues are truncation artifacts of the -8n^2 diagonal tail."""
    b1, a1 = prolate_jacobi(lam, N1, parity); e1 = eigh_tridiagonal(b1, a1, eigvals_only=True)
    b2, a2 = prolate_jacobi(lam, N2, parity); e2 = eigh_tridiagonal(b2, a2, eigvals_only=True)
    e1 = e1[np.abs(e1) < window]; e2 = e2[np.abs(e2) < window]
    stable = []
    for x in e2:
        d = np.min(np.abs(e1 - x))
        if d < tol * max(1.0, abs(x)):
            stable.append(x)
    return np.sort(np.array(stable))


def report_prolate(lam, parity="+"):
    st = stable_spectrum(lam, parity)
    pos = st[st > 0]; neg = st[st < 0]
    print(f"  W_lambda^{parity}  lambda={lam:.4f}  (2 pi lambda^2 = {2*PI*lam**2:.3f})  "
          f"[N-stable eigenvalues in |E|<400]")
    print(f"    # stable positive (IR) = {len(pos)},  # stable negative (Sonin) = {len(neg)}")
    print(f"    stable positive (IR), smallest first:  {pos[:8]}")
    print(f"    stable negative (Sonin), closest to 0:  {neg[::-1][:8]}")
    return len(pos), len(neg)


# ----------------------------------------------------------------------
# run + print DATA
# ----------------------------------------------------------------------
print("=" * 74)
print(" PHASE A: PROLATE OPERATOR (EXACT JACOBI) — IR(positive)/Sonin(negative) split")
print("=" * 74)

print("\n[1] Scaling operator S and the perfect square S^2")
print("-" * 70)
report_scaling(120)

print("\n[2] Prolate W_lambda^+ (even) — N-stable spectrum, several lambda")
print("-" * 70)
for lam in (1.0, np.sqrt(2.0), 2.0, 3.0):
    report_prolate(lam, parity="+")

print("\n[3] Prolate W_lambda^- (odd) at lambda = sqrt 2")
print("-" * 70)
report_prolate(np.sqrt(2.0), parity="-")

print("\n[4] stable IR / Sonin counts vs lambda  (even subspace W^+)")
print("-" * 70)
print(f"  {'lambda':>8s} {'2pi lam^2':>10s} {'4 lam^2':>8s} {'#IR(pos)':>9s} {'#Sonin(neg)':>12s}")
for lam in (1.0, np.sqrt(2.0), 2.0, 3.0, 4.0):
    st = stable_spectrum(lam, "+")
    print(f"  {lam:>8.4f} {2*PI*lam**2:>10.3f} {4*lam**2:>8.2f} "
          f"{int(np.sum(st>0)):>9d} {int(np.sum(st<0)):>12d}")

print("\n[ref] framework B_2(167) symmetrized signature (for Phase C):  (n_+, n_-) = (8, 7)")
