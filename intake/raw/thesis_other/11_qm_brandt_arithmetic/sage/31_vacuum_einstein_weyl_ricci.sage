# =============================================================================
# 31_vacuum_einstein_weyl_ricci.sage
# Computes R(q) = (q^2 - 3q + 1) + Norm_{Q(sqrt5)/Q}(a_q) for q in {2,3,5,7}.
#   first term:  polynomial in q (the orbit-a polynomial T^2+T-1 at T=q-2)
#   second term: Norm of the orbit-a (golden) Hecke eigenvalue a_q of B_q,
#                computed as the determinant of the 2x2 block on ker(B^2+B-1)
# DATE: 2026-06-30
# =============================================================================

from sage.all import *

print("=" * 72)
print(" R(q) = (q^2-3q+1) + Norm(a_q)  on B_2(167),  q in {2,3,5,7}")
print("=" * 72)

B = BrandtModule(167).hecke_matrix(2)
N = B.nrows()
I = identity_matrix(ZZ, N)
gold = (B*B + B - I).right_kernel()              # orbit-a golden eigenspace, ker(T^2+T-1)
V = gold.basis_matrix().transpose()
print("\n  orbit-a (golden) eigenspace dim = %d   (ker(B^2+B-I), the matter carrier)" %
      gold.dimension())

forces = {2: "EM", 3: "YM/strong", 5: "weak", 7: "gravity"}
print("\n  %3s %-9s | %-12s %-16s | %-8s | %s" %
      ("q", "force", "q^2-3q+1", "Norm(a_q)", "R(q)", "R(q)==0"))
print("  " + "-" * 76)
R = {}
for q in [2, 3, 5, 7]:
    Tq = BrandtModule(167).hecke_matrix(q)
    M = (V.transpose()*V).inverse() * V.transpose() * Tq * V   # a_q on orbit-a (2x2)
    norm = M.det()                                              # Norm_{Q(sqrt5)/Q}(a_q)
    weyl = q**2 - 3*q + 1
    R[q] = weyl + norm
    print("  %3d %-9s | %-12d %-16d | %-8d | %s" %
          (q, forces[q], weyl, norm, R[q], R[q] == 0))

print("\n  R(q) = %s" % [R[q] for q in [2, 3, 5, 7]])
print("  Sum Norm(a_q) = %d   (= sigma_1)" %
      sum(((V.transpose()*V).inverse()*V.transpose()*BrandtModule(167).hecke_matrix(q)*V).det()
          for q in [2, 3, 5, 7]))
print("=" * 72)
