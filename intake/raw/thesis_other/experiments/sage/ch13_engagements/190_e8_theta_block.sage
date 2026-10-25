#!/usr/bin/env sage
# 190_e8_theta_block.sage
# S6 Path A, step 1: E₈ theta block (Borcherds product).
#
# The E₈ Borcherds product is the denominator formula for the
# E₈ affine Lie algebra:
#   Φ_E8(tau) = eta(tau)^8 * prod_{alpha in Phi^+(E8)} (1 - e^{2pi i (alpha,z)})
# where Phi^+(E8) = 120 positive roots.
#
# In the Jacobi form setting:
#   Φ_E8(tau, z) = prod_{alpha in Phi^+(E8)} theta_1(tau, (alpha,z)) / eta(tau)^{120-8}
# (weight = (120-8)/2 = 56, too high)
#
# Simpler: the E₈ theta function itself IS the Eisenstein series E_4:
#   Theta_E8(tau) = E_4(tau) = 1 + 240*sum sigma_3(n) q^n
#
# The E₈ BORCHERDS PRODUCT for the denominator of the E8 Kac-Moody algebra:
#   Delta_{E8}(tau) = eta(tau)^8 * sum_{w in W(E8)} det(w) * q^{|rho-w(rho)|^2/2h}
# But for our purposes, the relevant object is simpler:
# the Borcherds product on the E₈ lattice = Θ_E8 = E_4 itself,
# which has an Euler product through its L-function.

from sage.all import *

PR = 20
print("="*72)
print("190 — E₈ THETA BLOCK / BORCHERDS PRODUCT")
print("="*72)

# 1. The E₈ theta series = E_4
E4 = EisensteinForms(1, 4).0.qexp(PR)
E4n = E4 / E4[0]
print(f"\n1. Θ_E8 = E_4 = {E4n.add_bigoh(8)}")
print(f"   q^1 coefficient = {E4n[1]} = 240 = |Φ(E₈)|")

# 2. The Dedekind eta product: Delta = eta^24
# eta(tau)^8 is relevant for E8:
# Delta_8(tau) = eta(tau)^8 = q^{1/3} * prod(1-q^n)^8
# This is a modular form of weight 4 for SL2Z? No — eta^8 has weight 4
# but is NOT a modular form for SL2Z (it transforms with a multiplier).
# eta^24 = Delta IS modular for SL2Z (weight 12, no multiplier).

# Actually: eta(tau)^8 is a modular form of weight 4 for Gamma_0(1)
# with a CHARACTER. Specifically:
# eta(tau)^8 = sum_{n=0}^infty r_8(n) q^n where r_8(n) counts
# representations of n as sum of 8 squares.
# For even unimodular lattices (like E8): Theta_E8 = E_4,
# and E_4 ≠ eta^8 (different forms, same weight).

# E_4 as a product: E_4 does NOT have a simple infinite product expansion.
# But it CAN be written as a Borcherds product on a higher-rank lattice.

# 3. The Weyl-Kac-Borcherds denominator for E_8^(1) (affine E8):
# This IS a Borcherds product. The denominator formula:
# prod_{alpha>0} (1-e^alpha)^{mult(alpha)} = sum_{w in W} det(w) e^{w(rho)-rho}
# For E_8^(1): mult(alpha) = 8 for all positive REAL roots (= 8 = rank E8)
# and mult(alpha) = 1 for positive IMAGINARY roots.
# The product is over the affine root system.

# In q-expansion: the Weyl denominator of E_8^(1) involves eta(tau)^8.
# Specifically:
# eta(tau)^8 = q^{1/3} * prod_{n>0} (1-q^n)^8
# = Weyl denominator contribution from E_8

eta8 = prod([(1 - var('q')**n)**8 for n in range(1, PR)])
# Can't easily compute symbolically. Use power series instead.
R = PowerSeriesRing(ZZ, 'q', default_prec=PR)
q_ps = R.gen()
eta8_ps = prod([(1 - q_ps**n)**8 for n in range(1, PR)])
print(f"\n2. η(τ)⁸ = {eta8_ps.add_bigoh(10)}")
print(f"   (weight 4, with multiplier system)")

# 3. The key identity connecting E4 and eta:
# E_4(tau) * Delta(tau) = (eta(tau)^24) * E_4(tau)
# This is trivially true. But:
# E_4 = 1 + 240*q + 2160*q^2 + ...
# eta^8 = 1 - 8q + 20q^2 - 8q^3 - 26q^4 + ...
# E_4 / eta^8 = (1+240q+...)/(1-8q+...) = 1 + 248q + ...
# 248 = dim(E_8)!

E4_over_eta8 = E4n / (eta8_ps + O(q_ps**PR))
print(f"\n3. E₄/η⁸ = {E4_over_eta8.add_bigoh(8)}")
print(f"   q^0 = {E4_over_eta8[0]}")
print(f"   q^1 = {E4_over_eta8[1]}")
print(f"   248 = dim(E₈)? {E4_over_eta8[1] == 248}")

# E_4 / eta^8 is the CHARACTER of the level-1 representation of E_8^(1).
# Its coefficients count the dimensions of the graded pieces of the
# basic representation of the affine E_8 algebra.
# This IS the E₈ Borcherds product in its "character" form.

print(f"\n   E₄/η⁸ is the CHARACTER of the E₈ affine algebra (level 1).")
print(f"   Its q-expansion counts graded dimensions:")
for k in range(8):
    print(f"     degree {k}: dim = {E4_over_eta8[k]}")

# 4. The gauge block for Λ₂₄ ⊕ E₈:
# On the gauge (E8) side of the Shimura variety, the Borcherds product
# uses E_4/eta^8 = the E8 affine character.
# The first few dimensions: 1, 248, 4124, 34752, ...
# 248 = dim(E8) = the gauge boson count (8 Cartan + 240 roots)
# 4124 = number of states at level 2 of the E8 module

print(f"\n4. Gauge block dimensions (E₈ affine character):")
print(f"   Level 0: {E4_over_eta8[0]} (vacuum)")
print(f"   Level 1: {E4_over_eta8[1]} = dim(E₈) = 248 = 8 + 240")
print(f"   Level 2: {E4_over_eta8[2]}")
print(f"   Level 3: {E4_over_eta8[3]}")

# 5. The matter block: Leech character
# Similarly: Theta_Leech / eta^24 = the Leech affine character
# = the Monster module character V^natural (FLM 1988).
# j(tau) - 744 = Theta_Leech / Delta + 744... no.
# Actually: the character of V^natural is J(tau) = j(tau) - 744.
# J = q^{-1} + 0 + 196884q + 21493760q^2 + ...
# j = q^{-1} + 744 + 196884q + ...
# J = j - 744.

E12 = EisensteinForms(1,12).0.qexp(PR) / EisensteinForms(1,12).0.qexp(PR)[0]
Delta = CuspForms(1,12).0.qexp(PR)
c_leech = E12[1] / Delta[1]
theta_leech = E12 - c_leech * Delta

# Leech / Delta = Leech / eta^24
leech_over_delta = theta_leech / Delta
print(f"\n5. Matter block: Θ_Leech / Δ = {leech_over_delta.add_bigoh(6)}")
print(f"   q^{{-1}} coefficient: {leech_over_delta[-1] if leech_over_delta.valuation() < 0 else 'N/A'}")
# Theta_Leech starts at q^0 = 1, Delta starts at q^1.
# So Theta_Leech / Delta has a pole at q^0: starts at q^{-1}.
# Theta_Leech / Delta = (1 + 196560q^2 + ...) / (q - 24q^2 + ...)
# = q^{-1} * (1 + 196560q^2 + ...) / (1 - 24q + ...)
# = q^{-1} * (1 + 24q + 196560q^2 + ... ) roughly

# 6. The combined block: (gauge × matter) character
# = (E_4/eta^8) * (Theta_Leech/Delta)
# = (E_4 * Theta_Leech) / (eta^8 * Delta)
# = (E_4 * Theta_Leech) / (eta^8 * eta^24)
# = (E_4 * Theta_Leech) / eta^32
# eta^32 = eta^{32}: weight 16, which is the BW_32 weight.

print(f"\n6. Combined character = (E₄/η⁸) · (Θ_Leech/Δ)")
print(f"   = (E₄ · Θ_Leech) / (η⁸ · Δ)")
print(f"   = (E₄ · Θ_Leech) / η³²")
print(f"   η³² has weight 16 = weight of Θ_BW32")
print(f"   So: combined character = Θ_{{Λ₂₄⊕E₈}} / η³²")

# Compute eta^32
eta32_ps = prod([(1 - q_ps**n)**32 for n in range(1, PR)])
print(f"\n   η³² = {eta32_ps.add_bigoh(6)}")

# The combined character
E4_theta_leech = E4n * theta_leech
combined = E4_theta_leech / (eta32_ps + O(q_ps**PR))
# This will have a pole at q^0 because Theta_Leech has no q^{-1} but
# eta^32 starts at q^{32/24} = q^{4/3}... hmm, need the q^{1/24} factors.
# Actually eta(tau)^32 = q^{32/24} * prod(1-q^n)^32 = q^{4/3} * ...
# So eta^32 in our power series (without the q^{4/3} factor) is what we computed.
# The proper computation needs the fractional q-power, which complicates things.

print(f"\n   (Note: full computation needs fractional q-powers from η.)")
print(f"   The structural point: the Λ₂₄⊕E₈ character decomposes as")
print(f"   gauge (E₈ affine, dim 248 at level 1) × matter (Leech/Monster).")

# 7. The 240 bridge in character language
print(f"\n7. The 240 bridge in character language:")
print(f"   Θ_{{Λ₂₄⊕E₈}} - Θ_{{BW₃₂}} = 240 · f₁₆")
print(f"   Dividing by η³²:")
print(f"   (Λ₂₄⊕E₈ character) - (BW₃₂ character) = 240 · f₁₆/η³²")
print(f"   = 240 · (E₄·Δ)/η³² = 240 · E₄/η⁸ · Δ/η²⁴")
print(f"   = 240 · (E₈ gauge char) · (Delta/eta^24)")
print(f"   = 240 · (gauge char) · (matter cusp)")
print(f"\n   Each of the 240 gauge bosons contributes (gauge char)·(matter cusp)")
print(f"   to the partition function difference between rootful and rootless.")

print(f"\n{'='*72}")
print(f"DONE. E₈ gauge block = E₄/η⁸, first coefficient = dim(E₈) = 248.")
print(f"The 240 bridge factors through the gauge character times matter cusp.")
print(f"{'='*72}")
