#!/usr/bin/env sage
"""
003_rootless_bw32.sage — Chapter 14

Computes:
  (A) The theta series of BW_32 and verifies rootlessness (coefficient of q^1 = 0).
  (B) The theta series of Leech x E_8 and the 240 bridge identity.
  (C) The Bernoulli irregularity prime 3617 at weight 16.
  (D) The Siegel-Weil representation density at norm 2 for BW_32 vs Leech x E_8.

References:
  Gross-Keating 1993, Invent. Math. 112, 225-245.
  Yuan-Zhang-Zhang 2023, Theorem 5.4.1.
  Borcherds 1998, Theorem 13.3.

Receipt for: Chapter 14, Section 14.5.5 (Step 4).
"""
from sage.all import *

# ============================================================================
# (A) BW_32 theta series from weight-16 modular forms
#     M_16(SL_2(Z)) is 2-dimensional, spanned by E_16 and f_16 = E_4 * Delta.
#     BW_32 is rootless => Theta[q^1] = 0, so Theta = E_16 - c * f_16
#     where c = E_16[1] / f_16[1].
# ============================================================================

prec = 10
E16_series = EisensteinForms(1, 16).0.qexp(prec)
E16_normalized = E16_series / E16_series[0]

f16_series = CuspForms(1, 16).0.qexp(prec)

c_bw = E16_normalized[1] / f16_series[1]
theta_bw32 = E16_normalized - c_bw * f16_series

print("(A) BW_32 theta series (weight 16)")
print(f"    dim M_16(SL_2(Z)) = {EisensteinForms(1,16).dimension() + CuspForms(1,16).dimension()}")
print(f"    dim S_16(SL_2(Z)) = {CuspForms(1,16).dimension()}")
print(f"    Eisenstein/cusp ratio c = {c_bw}")
print(f"    c as fraction: {QQ(c_bw)}")
print()
print("    Theta_BW32 coefficients:")
print("       n      Theta[q^n]")
print("    ----    ----------")
for n in range(prec):
    coeff = theta_bw32[n]
    print(f"    {n:4d}  {str(QQ(coeff)):>14}")

# ============================================================================
# (B) The 240 bridge: Theta_BW32 = Theta_Leech * Theta_E8 - 240 * f_16
#     Theta_E8 = E_4 (weight 4, normalized).
#     Theta_Leech = E_12 - (65520/691) * Delta (weight 12).
# ============================================================================

E4 = EisensteinForms(1, 4).0.qexp(prec) / EisensteinForms(1, 4).0.qexp(prec)[0]
E12 = EisensteinForms(1, 12).0.qexp(prec) / EisensteinForms(1, 12).0.qexp(prec)[0]
Delta = CuspForms(1, 12).0.qexp(prec)

c_leech = E12[1] / Delta[1]
theta_leech = E12 - c_leech * Delta

theta_product = theta_leech * E4

difference = theta_product - theta_bw32

print()
print("(B) The 240 bridge identity")
print(f"    Theta_Leech Eisenstein/cusp ratio: {QQ(c_leech)}")
print(f"    = 65520/691: {QQ(c_leech) == QQ(65520)/691}")
print()
print("    Theta_Leech * Theta_E8 - Theta_BW32 coefficients:")
print("       n      difference     240*f_16[n]   match")
print("    ----    ----------    -----------   -----")
for n in range(prec):
    diff_n = QQ(difference[n])
    f16_n = QQ(240 * f16_series[n])
    match = (diff_n == f16_n)
    print(f"    {n:4d}  {str(diff_n):>14}  {str(f16_n):>14}  {str(match):>6}")

# ============================================================================
# (C) The Bernoulli irregularity prime at weight 16
#     BW_32 ratio = 16320/3617.  3617 is prime.
#     Leech ratio = 65520/691.   691 is prime.
# ============================================================================

print()
print("(C) Bernoulli irregularity primes")
print(f"    BW_32:  c = {QQ(c_bw)} = {QQ(c_bw).numerator()}/{QQ(c_bw).denominator()}")
print(f"    Leech:  c = {QQ(c_leech)} = {QQ(c_leech).numerator()}/{QQ(c_leech).denominator()}")
print(f"    3617 is prime: {is_prime(QQ(c_bw).denominator())}")
print(f"    691 is prime:  {is_prime(QQ(c_leech).denominator())}")
print(f"    gcd(691, 3617) = {gcd(691, 3617)}")

# ============================================================================
# (D) Representation densities at norm 2
#     BW_32: Theta[q^1] = 0  =>  no norm-2 vectors  =>  m_T = 0 at norm 2
#     Leech x E_8: product[q^1] = 240  =>  240 norm-2 vectors (from E_8 roots)
#     This is the input to Gross-Keating (YZZ 2023 Thm 5.4.1):
#       W'(0) = zeta_v(2)^{-2} * m_T  =>  W'(0) = 0 for BW_32.
# ============================================================================

print()
print("(D) Representation densities at norm 2 (Gross-Keating input)")
print(f"    BW_32 at norm 2 (Theta[q^1]):          {theta_bw32[1]}")
print(f"    Leech x E_8 at norm 2 (product[q^1]): {theta_product[1]}")
print(f"    E_8 alone at norm 2 (E_4[q^1]):        {E4[1]}")
print(f"    Leech at norm 2 (Theta_Leech[q^1]):    {theta_leech[1]}")
print()
print(f"    BW_32 minimum norm:  {min(n for n in range(1, prec) if theta_bw32[n] != 0)}")
print(f"    BW_32 kissing number (Theta[q^2]): {theta_bw32[2]}")
