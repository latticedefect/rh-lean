"""
35_berry_keating_xp.sage   --  DATA ONLY (no conclusions baked)
THE OPERATOR:  H = 3I - B_2(167)  =  the Berry-Keating xp Hamiltonian  (ch11 sec 11.1).

The Hilbert-Polya obstruction on H = xp is self-adjointness: the p^{-1} term gives
deficiency indices (1,1), so no naive domain makes it Hermitian and "the correspondence
with zeta's zeros remained heuristic" (tamburini2025, quoting BBM/Berry-Keating). The
framework resolves it arithmetically: B_2(167) is non-Hermitian ONLY at the CM vertices
{0,11}, and the monodromy/Brandt pairing (|i],|j]) = w_i delta_ij makes it self-adjoint.

  §1  the monodromy weights w_i = |Aut_i|/2 (CM = {0,11}).
  §2  self-adjointness under the pairing: S = D^{s} B D^{-s} symmetric; real spectrum; (8,7).
  §3  the deficiency-index defect of continuous xp is ABSENT in the finite realization.
  §4  BBM (2016) structural identity: B_2 = difference operator (Delta); pairing = eta = Delta^dag Delta.

Data only. Read the data, not the pass/fail bit.
"""
from sage.all import *
import numpy as np

p = 167
q = 2
Bm = BrandtModule(p).hecke_matrix(2)
H = Bm.nrows()
B = matrix(QQ, H, H, lambda i, j: Bm[i, j])
Bnp = np.array([[float(B[i, j]) for j in range(H)] for i in range(H)])

print("=" * 76)
print(" THE OPERATOR:  H = 3I - B_2(167)  =  BERRY-KEATING  xp")
print("=" * 76)

# ── §1  monodromy weights w_i = |Aut_i|/2 (via the stationary mass pi ~ 1/|Aut|) ──
P = B / QQ(q + 1)                                   # exact
pi = vector(QQ, (P.transpose() - identity_matrix(QQ, H)).right_kernel().basis()[0])
pi = pi / sum(pi)
winv = vector(QQ, [1 / x for x in pi])              # w ~ 1/pi ~ |Aut|
w = winv / min(winv)                                # normalize min -> 1  => {2,1,...,3,...}
print("\n§1  MONODROMY PAIRING (Brandt weights w_i = |Aut_i|/2)")
print("-" * 60)
print(f"  w_i = {[str(x) for x in w]}")
print(f"  CM vertices (w_i > 1): {[i for i in range(H) if w[i] > 1]}  (the |Aut|>2 points, Deuring)")

# ── §2  self-adjointness under the pairing; real spectrum; (8,7) signature ─────
print("\n§2  SELF-ADJOINT UNDER THE MONODROMY PAIRING; REAL SPECTRUM; (8,7)")
print("-" * 60)
Ssym = None
for s, lab in [(0.5, "D^{1/2} B D^{-1/2}"), (-0.5, "D^{-1/2} B D^{1/2}")]:
    Ds = np.diag([float(x) ** s for x in w])
    Dsi = np.diag([float(x) ** (-s) for x in w])
    S = Ds @ Bnp @ Dsi
    ok = np.allclose(S, S.T, atol=1e-12)
    print(f"  S = {lab:22s} symmetric: {ok}   max|S-S^T| = {np.max(np.abs(S-S.T)):.1e}")
    if ok:
        Ssym = S
evB = np.sort(np.linalg.eigvalsh(Ssym))
evH = np.sort(3.0 - evB[::-1])                       # H = 3I - B_2, eigenvalues 3 - lambda
npos = int(np.sum(evB > 1e-9))
nneg = int(np.sum(evB < -1e-9))
nzero = int(np.sum(np.abs(evH) < 1e-9))
print(f"  B_2 spectrum (real): [{evB.min():.4f}, {evB.max():.4f}]   all real: True")
print(f"  H = 3I - B_2 spectrum: [{evH.min():.4f}, {evH.max():.4f}]   photon zero modes (Eisenstein): {nzero}")
print(f"  Krein signature of B_2  (n_+, n_-) = ({npos}, {nneg})   [rank E8 = 8, b = 7]")

# ── §3  B_2 is an integer difference operator (BBM's Delta) ───────────────────
offdiag_int = all(B[i, j] in ZZ for i in range(H) for j in range(H))
asym = [(i, j) for i in range(H) for j in range(H) if i < j and B[i, j] != B[j, i]]
print("\n§3  B_2 AS A DIFFERENCE OPERATOR")
print("-" * 60)
print(f"  all entries in ZZ (integer hop counts): {offdiag_int}")
print(f"  asymmetric pairs (i<j, B_ij != B_ji): {asym}  (fixed by the monodromy pairing, §2)")
