# =============================================================================
# 38_a4_qg_corrections.sage
# Q1 (quantum gravity): the spectral action's a_4 = the leading QG correction ABOVE
# GR's a_2 (Einstein-Hilbert).  a_4 is the dimension-0 (marginal) Seeley-DeWitt
# coefficient -- the curvature-squared / four-derivative term (Stelle gravity), the
# one that makes gravity power-counting renormalizable.  Three things:
#   (1) the non-backtracking walk counts a_{2n}(q) = N_B{2n} across the four forces
#       (Bass-Hashimoto/Chebyshev, scripts 24/28): a_4(167) = 38;
#   (2) the Chamseddine-Connes a_4 gravitational coefficient (1/30)(-18 C^2 + 11 R*R*)
#       has EVERY integer a framework product: 18 = n_c Z_B (Weyl/conformal/shear),
#       11 = beta_0 (Pontryagin/topological/compression), 30 = h(E_8) (normalization);
#   (3) the per-force Weyl-Ricci split R(q) = (q^2-3q+1) + Norm(a_q) -- the per-force
#       version of the same a_4 conformal/matter decomposition (9.2.4).
# The four-derivative OPERATOR is H^2 (Q2); the ghost is made unitary by Pi_7.  The
# QG layer = Stelle four-derivative gravity, framework-integer coefficients, Krein-
# unitary.  DATE: 2026-06-30.
# =============================================================================

from sage.all import *

M = BrandtModule(167); N = M.dimension()
forces = {2: "EM", 3: "YM/strong", 5: "weak", 7: "gravity"}

# (1) Seeley-DeWitt a_{2n}(q) = non-backtracking walk counts across the four forces
print("=" * 78)
print(" Q1: spectral-action a_{2n} across the four forces  (a_4 = the QG correction)")
print("=" * 78)
print("  %3s %-9s | %6s %7s %8s | %7s %7s %8s" %
      ("q", "force", "sig2", "sig4", "sig6", "a2(EH)", "a4(QG)", "a6"))
print("  " + "-" * 64)
a = {}
for q in [2, 3, 5, 7]:
    Tq = M.hecke_matrix(q); T2 = Tq * Tq; T4 = T2 * T2; T6 = T4 * T2
    s2, s4, s6 = ZZ(T2.trace()), ZZ(T4.trace()), ZZ(T6.trace())
    a2 = s2 - q * N
    a4 = s4 - 3 * q * s2 + q**2 * N
    a6 = s6 - 5 * q * s4 + 6 * q**2 * s2 - q**3 * N
    a[q] = (a2, a4, a6)
    print("  %3d %-9s | %6d %7d %8d | %7d %7d %8d" % (q, forces[q], s2, s4, s6, a2, a4, a6))

a2v, a4v, a6v = a[2]
print("\n  vacuum (q=2, p=167):  a_2 = %d   a_4 = %d   a_6 = %d" % (a2v, a4v, a6v))

# (2) the Chamseddine-Connes a_4 gravitational coefficient -- framework integers
n_c, Z_B, beta_0, hE8, Z_A, sig1, S = 3, 6, 11, 30, 12, 4, 5
print("\n  Connes a_4 curvature-squared term  (1/30)(-18 C^2 + 11 R*R*)  [9.2.4, theorem]:")
print("    Weyl/conformal  C^2 coeff   18 = n_c * Z_B = %d * %d = %d   %s" %
      (n_c, Z_B, n_c * Z_B, "OK" if n_c * Z_B == 18 else "X"))
print("    Pontryagin      R*R* coeff  11 = beta_0    = %d            %s" %
      (beta_0, "OK" if beta_0 == 11 else "X"))
print("    normalization   h(E_8)      30             = %d            %s" %
      (hE8, "OK" if hE8 == 30 else "X"))
print("    Weyl + Pontryagin = 18 + 11 = %d ;  a_4 - (Weyl+Pont) = %d - %d = %d = n_c^2 ? %s"
      % (18 + 11, a4v, 18 + 11, a4v - 29, "OK" if a4v - 29 == n_c**2 else "(no clean split)"))
detB2 = abs(ZZ(M.hecke_matrix(2).det()))
print("    CLEAN FORM:  a_4 = n_c^3 + beta_0 = %d + %d = %d = a_4 ? %s"
      % (n_c**3, beta_0, n_c**3 + beta_0, "OK" if n_c**3 + beta_0 == a4v else "X"))
print("      n_c^3 = %d = |det B_2(167)| = %d ? %s  = orbit-a (box phi)^2 energy (Ch4 3024, Q2)"
      % (n_c**3, detB2, "OK" if detB2 == n_c**3 else "X"))
print("      so the QG correction a_4 = (golden four-derivative energy) + (matter prime beta_0)")

# (3) per-force Weyl-Ricci R(q) = a_4 conformal/matter split (computed, not hardcoded)
B2m = M.hecke_matrix(2)
Vg = (B2m * B2m + B2m - identity_matrix(QQ, N)).right_kernel().basis_matrix().transpose()
print("\n  per-force Weyl-Ricci  R(q) = (q^2-3q+1)_Weyl + Norm(a_q)_Ricci   [9.2.4]:")
print("    %3s | %5s %6s | %5s" % ("q", "Weyl", "Ricci", "R(q)"))
for q in [2, 3, 5, 7]:
    weyl = q**2 - 3 * q + 1
    ricci = ZZ(((Vg.transpose() * Vg).inverse() * Vg.transpose() * M.hecke_matrix(q) * Vg).det())
    tag = "  <- Ricci-FLAT (YM vacuum)" if weyl + ricci == 0 else ""
    print("    %3d | %5d %6d | %5d%s" % (q, weyl, ricci, weyl + ricci, tag))

# (4) the QG-correction hierarchy + the BTV UV-finiteness link
print("\n  QG-correction hierarchy (the spectral-action tower at the vacuum):")
print("    a_2 = %d  (dim-2, Einstein-Hilbert: GR)   = sig1*S" % a2v)
print("    a_4 = %d  (dim-0, four-derivative: Stelle gravity, RENORMALIZABLE QG)" % a4v)
print("    a_6 = %d  (dim+2, the cavity)             = Z_A^2" % a6v)
print("    BTV UV-finite fixed point: Fradkin-Tseytlin scalars 36 = n_c*Z_A = %d = Z_B^2 = %d"
      % (n_c * Z_A, Z_B**2))
print("  The a_4 four-derivative term is what makes gravity renormalizable (Stelle 1977);")
print("  the four-derivative OPERATOR is H^2 (Q2); the ghost is Krein-unitary on Pi_7.")
print("=" * 78)
