# =============================================================================
# 47_four_force_perfect_square.sage
# Chase (2026-06-29): the perfect-square / dim-0 sector energies across the four
# forces q in {2,3,5,7} (EM/YM/weak/gravity), extending the q=2 result that the
# golden (orbit-a) 4-derivative energy Sum((q+1)-lambda)^2 = n_c^3 = |det B_2|.
#
# H_q = (q+1)I - B_q ;  2-derivative energy Sum((q+1)-lambda),
#                       4-derivative (perfect-square) energy Sum((q+1)-lambda)^2,
# split by orbit (photon / orbit-a / orbit-b).  orbit-a is the shared golden
# eigenspace (kernel of B_2^2 + B_2 - I), invariant under every Hecke T_q.
#
# DATE: 2026-06-29
# =============================================================================

from sage.all import *

print("=" * 72)
print(" FOUR-FORCE PERFECT-SQUARE SECTOR ENERGIES  H_q = (q+1)I - B_q")
print("=" * 72)

B2 = BrandtModule(167).hecke_matrix(2)
N = B2.nrows()
I15 = identity_matrix(ZZ, N)

# shared golden (orbit-a) eigenspace, common to all Hecke operators
gold = (B2 * B2 + B2 - I15).right_kernel()
V = gold.basis_matrix().transpose()      # 15 x 2, columns span orbit-a
print("\n  dim(shared golden eigenspace) = %d" % gold.dimension())

def restrict(M):
    # 2x2 matrix of M acting on the orbit-a column space
    return (V.transpose() * V).inverse() * V.transpose() * M * V

# ═══════════════════════════════════════════════════════════════════════
# §1  SECTOR ENERGIES PER FORCE
# ═══════════════════════════════════════════════════════════════════════
print("\n§1  2-DERIVATIVE  Sum((q+1) - lambda)  AND  4-DERIVATIVE  Sum((q+1)-lambda)^2")
print("-" * 72)
print("  %-3s %-7s | oa_2d  oa_4d  | ob_2d  ob_4d | Tr H_q  Tr H_q^2 | |det B_q|" %
      ("q", "force"))
print("  " + "-" * 68)

forces = {2: "EM", 3: "YM", 5: "weak", 7: "gravity"}
rows = {}
for q in [2, 3, 5, 7]:
    Bq = BrandtModule(167).hecke_matrix(q)
    P = q + 1
    M = restrict(Bq)                       # orbit-a 2x2
    trM, detM = M.trace(), M.det()         # = Tr(a_q), Norm(a_q)
    # orbit-a sector energies (exact rationals)
    oa_2d = 2*P - trM
    oa_4d = 2*P**2 - 2*P*trM + (trM**2 - 2*detM)
    # totals
    s1, s2 = Bq.trace(), (Bq*Bq).trace()
    TrH  = P*N - s1
    TrH2 = N*P**2 - 2*P*s1 + s2
    # orbit-b = total - photon(0) - orbit-a
    ob_2d = TrH  - oa_2d
    ob_4d = TrH2 - oa_4d
    detB = abs(Bq.det())
    rows[q] = (oa_2d, oa_4d, ob_2d, ob_4d, TrH, TrH2, detB, trM, detM)
    print("  %-3d %-7s | %-5s  %-5s  | %-5s  %-5s | %-6s  %-7s  | %d" %
          (q, forces[q], oa_2d, oa_4d, ob_2d, ob_4d, TrH, TrH2, detB))

# ═══════════════════════════════════════════════════════════════════════
# §2  FRAMEWORK-CONSTANT READINGS
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§2  FRAMEWORK-CONSTANT READINGS")
print("-" * 72)

oa2 = [rows[q][0] for q in [2, 3, 5, 7]]
oa4 = [rows[q][1] for q in [2, 3, 5, 7]]
trH = [rows[q][4] for q in [2, 3, 5, 7]]
trH2 = [rows[q][5] for q in [2, 3, 5, 7]]

print("  orbit-a 2-derivative energies {q=2,3,5,7}: %s" % oa2)
print("      = {b, n_c^2, dim G_2, n_c*b} = {7, 9, 14, 21} ?  %s" %
      (oa2 == [7, 9, 14, 21]))
print("      (b=7, n_c^2=9=hvee(F4), dim G_2=14=2b, n_c*b=21=3b)")
print()
print("  orbit-a 4-derivative (perfect-square) energies: %s" % oa4)
print("      q=2: %s = n_c^3 = |det B_2| = 27 ?  %s" % (oa4[0], oa4[0] == 27))
print("      q=5: %s = 2*b^2 = 98 ?  %s" % (oa4[2], oa4[2] == 98))
for q, val in zip([2, 3, 5, 7], oa4):
    print("      q=%d: %s   factor: %s" % (q, val, factor(ZZ(val))))
print()
print("  Tr(H_q)   {q=2,3,5,7}: %s" % trH)
print("      = {sigma_1^2+S^2, Q_b'(1), 2(sigma_1^2+S^2), 2*53} = {41, 54, 82, 106} ?  %s" %
      (trH == [41, 54, 82, 106]))
print("      (41 = sigma_1^2+S^2 the ss prime; 54 = Q_b'(1) the proton backbone factor)")
print()
print("  Tr(H_q^2) {q=2,3,5,7}: %s" % trH2)
for q, val in zip([2, 3, 5, 7], trH2):
    print("      q=%d: %s   factor: %s" % (q, val, factor(ZZ(val))))
print("      (q=2: 161 = b*H(263); q=3: 264 = rank(E8)*n_c*beta_0)")

# ═══════════════════════════════════════════════════════════════════════
# §3  orbit-a Tr and Norm (the Weyl-Ricci inputs) for cross-check
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§3  orbit-a Tr(a_q) and Norm(a_q)  (cross-check vs Ch4 4.5.2c Weyl-Ricci)")
print("-" * 72)
print("  %-3s | Tr(a_q)  Norm(a_q) | Weyl q^2-3q+1 | Weyl+Ricci" % "q")
print("  " + "-" * 52)
for q in [2, 3, 5, 7]:
    trM, detM = rows[q][7], rows[q][8]
    weyl = q**2 - 3*q + 1
    print("  %-3d | %-7s  %-8s | %-12s  | %s" %
          (q, trM, detM, weyl, weyl + detM))
print("  (Ricci = Norm(a_q) = {-1,-1,1,5}; Weyl+Ricci = {-2,0,12,34} = {-q,0,Z_A,sigma_3})")

print("\n" + "=" * 72)
print(" DONE")
print("=" * 72)
