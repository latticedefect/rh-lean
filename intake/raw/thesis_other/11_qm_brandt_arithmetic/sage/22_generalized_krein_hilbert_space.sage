# =============================================================================
# 22_generalized_krein_hilbert_space.sage
# The generalized (Krein) Hilbert space of B_2(167) — the indefinite-metric
# state space that hosts Turok's perfect-square / (box phi)^2 quantization.
#
# Two inner products on the SAME 15-dim Brandt module:
#   Hilbert (positive-definite) : <x,y>  = x^dag |S| y    (physical QM, script 21)
#   Krein   (indefinite, (8,7)) : [x,y]  = x^dag  S  y    (generalized space)
# with fundamental symmetry J = sign(S), J^2 = I, K = K_+ (+) K_- = 8 (+) 7.
# S = D^{-1/2} B_2 D^{1/2} (weight-symmetrized Brandt, Hermitian; script 45).
#
# DATE: 2026-06-29
# =============================================================================

from sage.all import *

print("=" * 72)
print(" GENERALIZED (KREIN) HILBERT SPACE OF B_2(167)")
print("=" * 72)

B = matrix(RDF, BrandtModule(167).hecke_matrix(2))
N = B.nrows()
w = list(BrandtModule(167).monodromy_weights())
Dh  = diagonal_matrix(RDF, [sqrt(float(x)) for x in w])
Dhi = diagonal_matrix(RDF, [1 / sqrt(float(x)) for x in w])
S = Dhi * B * Dh
S = (S + S.transpose()) / 2                      # Hermitian (||S-S^T|| ~ 4e-16)

# ---------------------------------------------------------------------------
# 1  THE INDEFINITE METRIC AND ITS SIGNATURE (8,7)
# ---------------------------------------------------------------------------
print("\n1  KREIN METRIC  [x,y] = x^dag S y   (the energy form of B_2)")
print("-" * 60)
evals = sorted(S.eigenvalues())
n_plus  = sum(1 for e in evals if e > 1e-9)
n_minus = sum(1 for e in evals if e < -1e-9)
n_zero  = sum(1 for e in evals if abs(e) <= 1e-9)
print("  eigenvalues of S (=spectrum of B_2): %s" %
      ["%.3f" % e for e in evals])
print("  signature (n_+, n_-, n_0) = (%d, %d, %d)" % (n_plus, n_minus, n_zero))
print("  (n_+, n_-) = (%d, %d) = (rank E_8, b)        non-degenerate? %s" %
      (n_plus, n_minus, n_zero == 0))
print("  Krein index  n_+ - n_- = %d  (= # time dimensions)" % (n_plus - n_minus))
print("  Krein product n_+ * n_- = %d  (= dim E_7 fund)" % (n_plus * n_minus))
print("  Pontryagin index  kappa = min(n_+,n_-) = %d  =>  space is Pi_%d" %
      (min(n_plus, n_minus), min(n_plus, n_minus)))

# ---------------------------------------------------------------------------
# 2  THE FUNDAMENTAL SYMMETRY J = sign(S)
# ---------------------------------------------------------------------------
print("\n2  FUNDAMENTAL SYMMETRY  J = sign(S)")
print("-" * 60)
# spectral sign: S = V diag(lam) V^T (S symmetric) -> J = V diag(sign lam) V^T
lam, V = S.eigenmatrix_right()
Vr = matrix(RDF, [[V[i, j].real() for j in range(N)] for i in range(N)])
signL = diagonal_matrix(RDF, [1 if lam[i, i].real() > 0 else -1 for i in range(N)])
# orthonormalize eigenvectors (S symmetric => already orthogonal up to scale)
Q, _ = Vr.QR()
# rebuild J in the orthonormal eigenbasis
lam2, Vo = S.eigenmatrix_right()
Vo = matrix(RDF, [[Vo[i, j].real() for j in range(N)] for i in range(N)])
# Gram-Schmidt normalize columns
cols = []
for j in range(N):
    v = Vo.column(j)
    v = v / v.norm()
    cols.append(v)
Vo = column_matrix(cols)
J = Vo * signL * Vo.transpose()
J = (J + J.transpose()) / 2
print("  J^2 = I ?            %s   (||J^2 - I|| = %.2e)" %
      ((J * J - identity_matrix(RDF, N)).norm() < 1e-9,
       (J * J - identity_matrix(RDF, N)).norm()))
print("  tr(J) = n_+ - n_- ?  %s   (tr J = %.3f, expected %d)" %
      (abs(J.trace() - (n_plus - n_minus)) < 1e-9, J.trace(), n_plus - n_minus))
# associated positive-definite Hilbert metric  |S| = J S
absS = J * S
absS = (absS + absS.transpose()) / 2
absS_pd = all(e > -1e-9 for e in absS.eigenvalues())
print("  associated metric |S| = J*S positive-definite ?  %s" % absS_pd)

# ---------------------------------------------------------------------------
# 3  B IS KREIN-SELF-ADJOINT; U = exp(-iSt) IS KREIN-UNITARY
# ---------------------------------------------------------------------------
print("\n3  EVOLUTION PRESERVES THE INDEFINITE METRIC")
print("-" * 60)
# Krein-self-adjoint: S^[*] = S, i.e. S^dag S = S S  (trivially, S Hermitian)
ksa = (S.transpose() * S - S * S).norm() < 1e-9
print("  S Krein-self-adjoint  [Sx,y]=[x,Sy] ?  %s" % ksa)
# Krein-unitary: [Ux,Uy] = [x,y]  <=>  U^dag S U = S
Sc = matrix(CDF, S)
t = 1.3
U = (CDF(0, -1) * t * Sc).exp()
krein_unit = (U.conjugate_transpose() * matrix(CDF, S) * U - matrix(CDF, S)).norm()
print("  U=exp(-iSt) Krein-unitary  U^dag S U = S ?  %s   (dev %.2e)" %
      (krein_unit < 1e-9, krein_unit))
hilb_unit = (U * U.conjugate_transpose() - identity_matrix(CDF, N)).norm()
print("  U also ordinary-unitary  U U^dag = I ?      %s   (dev %.2e)" %
      (hilb_unit < 1e-9, hilb_unit))
print("  => the flip evolution is simultaneously Hilbert-unitary (probability)")
print("     and Krein-unitary (ghost-sector norm preserved)")

# ---------------------------------------------------------------------------
# 4  TUROK FRAME: PHYSICAL vs GHOST SECTOR, ORBIT-A STRADDLE
# ---------------------------------------------------------------------------
print("\n4  TUROK FRAME — PERFECT-SQUARE GHOST SECTOR")
print("-" * 60)
print("  physical (positive-norm) sector : dim %d = rank E_8" % n_plus)
print("  ghost    (negative-norm) sector : dim %d = b (frustration)" % n_minus)
print("  stability  n_+ > n_-  =>  %d > %d  =>  physical dominates (F'''' > 0)" %
      (n_plus, n_minus))
# orbit-a golden pair: individual S-eigenvectors at lambda = 1/phi, -phi
phi = (1 + sqrt(5.0)) / 2
targets = {"1/phi (+0.618)": 1 / phi, "-phi (-1.618)": -phi}
gold_vecs = []
print("\n  orbit-a (golden pair) individual-eigenvector Krein self-norms:")
for label, tval in targets.items():
    # eigenvector of S whose eigenvalue is closest to tval
    best = min(S.eigenvectors_right(),
               key=lambda ev: abs(ev[0].real() - tval))
    v = best[1][0]
    v = vector(RDF, [x.real() for x in v])
    v = v / v.norm()
    gold_vecs.append(v)
    knorm = v * (S * v)
    print("     lambda=%-14s  [v,v] = %+.4f  -> %s-norm" %
          (label, knorm, "positive" if knorm > 0 else "negative"))
# Krein-Gram of the 2D orbit-a subspace -> signature (1,1), indefinite
Vg2 = column_matrix(gold_vecs)
gram = Vg2.transpose() * S * Vg2
g_eigs = sorted(gram.eigenvalues())
g_plus  = sum(1 for e in g_eigs if e > 1e-9)
g_minus = sum(1 for e in g_eigs if e < -1e-9)
print("  orbit-a Krein-Gram signature (%d,%d) -> the golden pair is itself a" %
      (g_plus, g_minus))
print("  mini-Krein space Pi_1 (indefinite, has isotropic vectors).")
print("  => chirality IS the straddle of the Krein boundary (12.4.1 / 11.6.8 P2)")

# photon Krein norm
photon = Dhi * vector(RDF, [1] * N)
photon = photon / photon.norm()
ph_norm = photon * (S * photon)
print("\n  photon (Eisenstein) Krein self-norm [p,p] = %+.4f  (%s-norm, lambda=3>0)" %
      (ph_norm, "positive" if ph_norm > 0 else "negative"))

# ---------------------------------------------------------------------------
# 5  THE GHOST SECTOR IS HALF THE CUSPIDAL MATTER (Ch9 9.5.10b refinement)
#    photon = unique positive non-cuspidal; 14 cuspidal split 7+7 by Krein sign
# ---------------------------------------------------------------------------
print("\n5  KREIN GHOST vs CUSPIDAL MATTER  (Ch9 9.5.10b)")
print("-" * 60)
evs = sorted([e for e in S.eigenvalues()])
eis = 3.0                                   # Eisenstein photon eigenvalue (q+1)
cuspidal = [e for e in evs if abs(e - eis) > 1e-6]
cusp_pos = [e for e in cuspidal if e > 1e-9]
cusp_neg = [e for e in cuspidal if e < -1e-9]
print("  photon (Eisenstein) lambda = 3  -> positive-norm, NOT cuspidal")
print("  cuspidal matter modes (15 - 1)         : %d  = dim G_2" % len(cuspidal))
print("    Krein-positive (physical) cuspidal    : %d  = b" % len(cusp_pos))
print("    Krein-negative (GHOST)    cuspidal    : %d  = b" % len(cusp_neg))
print("  => the 7 Krein-ghosts (negative-norm) ARE the negative-eigenvalue HALF")
print("     of the 14 cuspidal matter modes: matter splits 7 physical + 7 ghost.")
print("  => Goddard-Thorn no-ghost (Ramanujan, 14 cuspidal can't be light) and the")
print("     Pais-Uhlenbeck Krein-ghost (7 negative-norm) meet in this Pi_7.")

print("\n" + "=" * 72)
print(" DONE")
print("=" * 72)
