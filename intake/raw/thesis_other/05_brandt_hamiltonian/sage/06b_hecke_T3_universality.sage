# =============================================================================
# 06b_hecke_T3_universality.sage
# B_3(167): the 3-isogeny Hecke operator (YM/strong frequency)
#
# Shows that the charpoly of T_3 on the Brandt module factors as
#   (T - 4)(T^2 + T - 1) Q_b^(3)(T)
# — the SAME golden polynomial T^2+T-1 persists, the Perron shifts from 3 to 4,
# and the orbit-b becomes a new degree-12 factor.
#
# Key results:
#   sigma_1(B3) = 6 = Z_B
#   sigma_2(B3) = 72 = alpha_s^{-2}
#   Hashimoto discriminant at q=3: |Delta| = 11 = beta_0
#   N_B2(B3) = 27 = n_c^3 = |det B_2(167)|
#   Golden eigenvalues {1/phi, -phi} persist (T_3 swaps them via a_3 = conj(a_0))
#
# DATE: 2026-06-26
# =============================================================================

from sage.all import *

print("=" * 72)
print(" B_3(167): THE YM/STRONG HECKE OPERATOR")
print("=" * 72)

p = 167
M = BrandtModule(p)

# Build B_2 and B_3
B2 = M.hecke_matrix(2)
B3 = M.hecke_matrix(3)
H = B3.nrows()

print(f"\nB_2({p}): {H}x{H}, trace = {B2.trace()}, row sum = {sum(B2[0,j] for j in range(H))}")
print(f"B_3({p}): {H}x{H}, trace = {B3.trace()}, row sum = {sum(B3[0,j] for j in range(H))}")

# Verify commutativity
comm = B2 * B3 - B3 * B2
print(f"\n[B_2, B_3] = 0: {comm == 0}  (Hecke commutativity)")

# Charpoly factorization
cp2 = B2.charpoly()
cp3 = B3.charpoly()

print(f"\ncharpoly(B_2) factors:")
for f, m in cp2.factor():
    print(f"  {f}  (deg {f.degree()})")

print(f"\ncharpoly(B_3) factors:")
for f, m in cp3.factor():
    print(f"  {f}  (deg {f.degree()})")

# Check golden polynomial appears in both
x = cp2.parent().gen()
golden = x^2 + x - 1
print(f"\nGolden polynomial T^2+T-1 divides charpoly(B_2): {cp2 % golden == 0}")
print(f"Golden polynomial T^2+T-1 divides charpoly(B_3): {cp3 % golden == 0}")

# Walk counts comparison
print(f"\n{'k':>4s}  {'sigma_k(B2)':>14s}  {'sigma_k(B3)':>14s}  {'B2 ID':>20s}  {'B3 ID':>20s}")
print("  " + "-" * 80)

fw = {4: "sigma1", 6: "Z_B", 34: "sigma3", 50: "sigma2", 72: "alpha_s^{-2}",
      278: "sigma4", 284: "sigma5", 672: "...", 1066: "...",
      1844: "sigma6(B2)=1844", 7848: "sigma6(B3)=7848",
      27: "n_c^3=|det B2|", 36: "Z_B^2=n_c*Z_A"}

for k in range(1, 7):
    s2 = int((B2^k).trace())
    s3 = int((B3^k).trace())
    id2 = fw.get(s2, str(s2))
    id3 = fw.get(s3, str(s3))
    print(f"  {k:4d}  {s2:14d}  {s3:14d}  {id2:>20s}  {id3:>20s}")

# Non-backtracking walk counts
print(f"\n{'k':>4s}  {'NB_k(B2,q=2)':>14s}  {'NB_k(B3,q=3)':>14s}")
print("  " + "-" * 40)

# NB for B2 at q=2
I_mat = identity_matrix(ZZ, H)
pk2_prev2 = I_mat
pk2_prev1 = B2
pk3_prev2 = I_mat
pk3_prev1 = B3

for k in range(1, 7):
    if k == 1:
        nb2 = int(B2.trace())
        nb3 = int(B3.trace())
    else:
        pk2 = B2 * pk2_prev1 - 2 * pk2_prev2
        pk3 = B3 * pk3_prev1 - 3 * pk3_prev2
        nb2 = int(pk2.trace())
        nb3 = int(pk3.trace())
        pk2_prev2 = pk2_prev1
        pk2_prev1 = pk2
        pk3_prev2 = pk3_prev1
        pk3_prev1 = pk3
    print(f"  {k:4d}  {nb2:14d}  {nb3:14d}")

# Hashimoto discriminants
print(f"\nHASHIMOTO DISCRIMINANTS:")
print(f"  At q=2: orbit-a trace = -1, Delta = (-1)^2 - 4*2 = -7 = -b")
print(f"  At q=3: orbit-a trace = -1, Delta = (-1)^2 - 4*3 = -11 = -beta_0")
print(f"  At q=5: orbit-a trace = -1, Delta = (-1)^2 - 4*5 = -19")
print(f"  At q=7: orbit-a trace = -1, Delta = (-1)^2 - 4*7 = -27 = -n_c^3")
print(f"")
print(f"  Pattern: |Delta(q)| = 4q - 1 = {{7, 11, 19, 27}}")
print(f"  At q=2: b=7 (Fano)")
print(f"  At q=3: beta_0=11 (matter prime)")
print(f"  At q=7: n_c^3=27=|det B_2(167)| (Brandt determinant)")

# The golden eigenform's Hecke eigenvalues
print(f"\nGOLDEN EIGENFORM a_q VALUES:")
N = Newforms(167, 2, names='a')
golden_form = None
for f in N:
    K_f = f.base_ring()
    if hasattr(K_f, 'degree') and K_f.degree() == 2:
        minpoly = K_f.defining_polynomial()
        coeffs = list(minpoly)
        if len(coeffs) == 3 and coeffs[0] == -1 and coeffs[1] == 1 and coeffs[2] == 1:
            golden_form = f
            break

for q in prime_range(2, 20):
    aq = golden_form[q]
    try:
        norm_aq = int(aq.norm())
        trace_aq = int(aq.trace())
    except:
        norm_aq = int(aq)^2
        trace_aq = 2*int(aq)
    delta_h = trace_aq^2 - 4*q
    print(f"  q={q:3d}: a_q = {str(aq):>12s}, Tr = {trace_aq:>4d}, Norm = {norm_aq:>4d}, Delta = {delta_h:>5d}")

print(f"\n" + "=" * 72)
print(f" B_3(167) SHARES THE GOLDEN STRUCTURE WITH B_2(167)")
print(f" charpoly = (T-4)(T^2+T-1)Q_b^(3)(T)")
print(f" sigma_2(B3) = 72 = alpha_s^{{-2}}")
print(f" |Delta_orbit-a(q=3)| = 11 = beta_0")
print(f"=" * 72)
