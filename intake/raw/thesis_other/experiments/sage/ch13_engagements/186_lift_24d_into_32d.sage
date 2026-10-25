#!/usr/bin/env sage
# 186_lift_24d_into_32d.sage
#
# Lift the 24D Leech structure into 32D BW_32.
# BW_32 is even unimodular, rank 32, min norm 4, kiss = 146880.
# Leech = E8^3 (Turyn). BW_32 contains E8 pairs.
# The lift: Lambda_24 + E8 -> BW_32 (24+8 = 32).
#
# At 24D: Theta_Leech = E_12 - (65520/691)*Delta
# At 32D: Theta_BW32 = E_16 - (16320/3617)*f_16
# The lift takes the Borcherds product from O(25,1) to O(33,1).

from sage.all import *

print("="*72)
print("186 — LIFT 24D INTO 32D")
print("="*72)

# 1. The theta functions at each level
E12 = EisensteinForms(1,12).0.qexp(8) / EisensteinForms(1,12).0.qexp(8)[0]
E16 = EisensteinForms(1,16).0.qexp(8) / EisensteinForms(1,16).0.qexp(8)[0]
E4 = EisensteinForms(1,4).0.qexp(8) / EisensteinForms(1,4).0.qexp(8)[0]
D = CuspForms(1,12).0.qexp(8)
f16 = CuspForms(1,16).0.qexp(8)

c_leech = E12[1] / D[1]
c_bw32 = E16[1] / f16[1]

theta_leech = E12 - c_leech * D
theta_bw32 = E16 - c_bw32 * f16
theta_e8 = E4

print(f"\nTheta functions:")
print(f"  E8 (d=8):    {theta_e8.add_bigoh(5)}")
print(f"  Leech (d=24): {theta_leech.add_bigoh(5)}")
print(f"  BW32 (d=32): {theta_bw32.add_bigoh(5)}")

# 2. Key: Theta_BW32 vs Theta_Leech * Theta_E8
# If BW_32 ~ Leech + E8, then Theta_BW32 ~ Theta_Leech * Theta_E8
product_24_8 = theta_leech * theta_e8

print(f"\n  Leech * E8 = {product_24_8.add_bigoh(5)}")
print(f"  BW32       = {theta_bw32.add_bigoh(5)}")

# They're different weight: Leech is wt 12, E8 is wt 4, product is wt 16.
# BW32 is wt 16. Same weight!
# But are the q-expansions equal?
print(f"\n  Leech*E8 == BW32? ", end="")
match = all(product_24_8[k] == theta_bw32[k] for k in range(min(8, theta_bw32.prec())))
print(match)

if not match:
    print(f"  Differences:")
    for k in range(min(8, theta_bw32.prec())):
        if product_24_8[k] != theta_bw32[k]:
            print(f"    q^{k}: Leech*E8 = {product_24_8[k]}, BW32 = {theta_bw32[k]}, diff = {product_24_8[k] - theta_bw32[k]}")

# 3. The Eisenstein decomposition of the product
# Theta_Leech * Theta_E8 = (E12 - c*D) * E4
# = E12*E4 - c*D*E4
# = E12*E4 - c*f16  (since f16 = E4*D)
# So the product decomposes cleanly!

print(f"\n3. Algebraic decomposition:")
print(f"  Theta_Leech * Theta_E8 = (E12 - c*D) * E4")
print(f"  = E12*E4 - c*D*E4")
print(f"  = E12*E4 - c*f16     (since f16 = E4*D)")
print(f"  c = 65520/691")

# E12*E4 is a weight 16 modular form. Decompose it as aE16 + b*f16:
# E12*E4 = a*E16 + b*f16 for some a, b
# At q^0: 1 = a*1 + b*0, so a = 1
# At q^1: E12[1]*E4[0] + E12[0]*E4[1] = E16[1] + b*f16[1]
# = E12[1] + E4[1] (since E12[0]=E4[0]=1)

E12E4 = E12 * E4
a_coeff = E12E4[0]  # should be 1
b_coeff = (E12E4[1] - E16[1]) / f16[1]

print(f"\n  E12*E4 = {a_coeff}*E16 + ({b_coeff})*f16")
print(f"  Check: a = {a_coeff}")

# Verify
reconstructed = a_coeff * E16 + b_coeff * f16
print(f"  E12*E4     = {E12E4.add_bigoh(5)}")
print(f"  a*E16+b*f16 = {reconstructed.add_bigoh(5)}")
print(f"  Match: {all(E12E4[k] == reconstructed[k] for k in range(5))}")

# 4. So: Theta_Leech * Theta_E8 = E16 + b*f16 - c*f16 = E16 + (b-c)*f16
combined_c = b_coeff - c_leech
print(f"\n4. Theta_Leech * Theta_E8 = E16 + ({b_coeff} - {c_leech})*f16")
print(f"   = E16 + ({combined_c})*f16")

# Compare to Theta_BW32 = E16 - (16320/3617)*f16
print(f"\n  Theta_BW32       = E16 - ({c_bw32})*f16")
print(f"  Leech*E8         = E16 + ({combined_c})*f16")
print(f"\n  These differ by ({combined_c} + {c_bw32})*f16 = ({combined_c + c_bw32})*f16")

# 5. What IS Theta_Leech * Theta_E8?
# It's a weight-16 level-1 form = some lattice's theta.
# Its q^1 coefficient:
q1_product = int(product_24_8[1])
q2_product = int(product_24_8[2])
print(f"\n5. Theta_Leech * Theta_E8:")
print(f"   q^0 = 1")
print(f"   q^1 = {q1_product} (= # norm-2 vectors)")
print(f"   q^2 = {q2_product} (= # norm-4 vectors)")

if q1_product == 0:
    print(f"   ROOTLESS (no norm-2 vectors, like BW32)")
else:
    print(f"   HAS ROOTS ({q1_product} norm-2 vectors)")
    print(f"   This is NOT BW32 (which is rootless)")
    # What lattice is it?
    print(f"   q1 = {q1_product} = {factor(q1_product)}")

# 6. The relationship between the three theta functions
print(f"\n6. STRUCTURAL RELATIONSHIP:")
print(f"   Theta_BW32 = E16 - (16320/3617)*f16")
print(f"   Theta_Leech*Theta_E8 = E16 + ({combined_c})*f16")
print(f"\n   Difference = ({combined_c + c_bw32})*f16")
print(f"   = ({float(combined_c + c_bw32):.6f})*f16")

# The difference is proportional to f16 = E4*Delta
# This means BW32 and Leech*E8 differ by a CUSPIDAL correction
# The cuspidal correction is proportional to E4*Delta
# which carries both zeta (through E4) and tau (through Delta)

diff_coeff = combined_c + c_bw32
print(f"\n   The correction coefficient: {diff_coeff}")
if diff_coeff in QQ:
    num = QQ(diff_coeff).numerator()
    den = QQ(diff_coeff).denominator()
    print(f"   = {num}/{den}")
    print(f"   num = {factor(abs(num))}")
    print(f"   den = {factor(abs(den))}")

# 7. What this means for the lift
print(f"\n7. THE LIFT:")
print(f"   Theta_BW32 = Theta_Leech * Theta_E8 - correction * f16")
print(f"   The correction = ({diff_coeff}) * f16")
print(f"   = ({diff_coeff}) * E4 * Delta")
print(f"\n   The lift from 24D to 32D adds one E8 factor (icosian)")
print(f"   and subtracts a cuspidal correction proportional to E4*Delta.")
print(f"   The E4 in the correction carries zeta(s)*zeta(s-3).")
print(f"   The Delta carries tau (Deligne-bounded).")
print(f"   The correction couples the 8D crystal (E4/E8) to the")
print(f"   24D condensate (Delta/Leech) in the 32D BW structure.")
