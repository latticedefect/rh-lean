"""
Test #4: Run gauge couplings upward — do they converge at Pati-Salam scale?

Framework values at M_Z:
  α_EM^{-1}(M_Z) = 128.09 (running from α^{-1} = 137 at q=0)
  α_s(M_Z) = 1/√72 = 0.11785
  sin²θ_W(M_Z) = 34/147 = 0.2313

Connes' prediction: g₃² = g₂² = 5/3 g₁² at cutoff Λ (SU(5) relations)

Test: run the SM 1-loop RG upward. Do the three couplings meet?

2026-06-24
"""

import math

# SM 1-loop beta coefficients (with n_f = 6 active flavors at high scale)
# dα_i/d(ln μ) = b_i α_i² / (2π)
b1 = 41/6   # U(1)_Y
b2 = -19/6  # SU(2)_L
b3 = -7     # SU(3)_C

# Input values at M_Z = 91.1876 GeV
M_Z = 91.1876  # GeV
alpha_em_MZ = 1/128.09  # running EM at M_Z
alpha_s_MZ = 1/math.sqrt(72)  # framework: 0.11785
sin2_tw = 34/147  # framework: 0.2313

# Convert to GUT normalization: α₁ = (5/3) α_Y, α₂ = α_W, α₃ = α_s
# α_em = α₂ sin²θ_W = α₁ cos²θ_W (in GUT normalization with 5/3)
# So: α₂ = α_em / sin²θ_W, α₁ = (5/3) α_em / cos²θ_W

alpha_2 = alpha_em_MZ / sin2_tw
alpha_1 = (5/3) * alpha_em_MZ / (1 - sin2_tw)
alpha_3 = alpha_s_MZ

print("=" * 70)
print("TEST #4: GAUGE COUPLING UNIFICATION")
print("=" * 70)

print(f"\nInput at M_Z = {M_Z} GeV:")
print(f"  α₁⁻¹(M_Z) = {1/alpha_1:.4f}  (GUT normalized)")
print(f"  α₂⁻¹(M_Z) = {1/alpha_2:.4f}")
print(f"  α₃⁻¹(M_Z) = {1/alpha_3:.4f}")

# 1-loop RG running: α_i⁻¹(μ) = α_i⁻¹(M_Z) - b_i/(2π) ln(μ/M_Z)
# Find where pairs cross
print(f"\n1-loop β coefficients (SM, n_f=6):")
print(f"  b₁ = {float(b1):.4f}")
print(f"  b₂ = {float(b2):.4f}")
print(f"  b₃ = {float(b3):.4f}")

# α₂⁻¹ = α₃⁻¹ crossing:
# α₂⁻¹(M_Z) - b₂/(2π) ln(Λ/M_Z) = α₃⁻¹(M_Z) - b₃/(2π) ln(Λ/M_Z)
# ln(Λ/M_Z) = 2π (α₃⁻¹ - α₂⁻¹) / (b₃ - b₂)
diff_23 = 1/alpha_3 - 1/alpha_2
slope_23 = float(b3 - b2)
if slope_23 != 0:
    ln_Lambda_23 = 2 * math.pi * diff_23 / slope_23
    Lambda_23 = M_Z * math.exp(ln_Lambda_23)
    print(f"\nα₂ = α₃ crossing:")
    print(f"  ln(Λ/M_Z) = {ln_Lambda_23:.4f}")
    print(f"  Λ₂₃ = {Lambda_23:.4e} GeV")

# α₁⁻¹ = α₂⁻¹ crossing:
diff_12 = 1/alpha_2 - 1/alpha_1
slope_12 = float(b2 - b1)
if slope_12 != 0:
    ln_Lambda_12 = 2 * math.pi * diff_12 / slope_12
    Lambda_12 = M_Z * math.exp(ln_Lambda_12)
    print(f"\nα₁ = α₂ crossing:")
    print(f"  ln(Λ/M_Z) = {ln_Lambda_12:.4f}")
    print(f"  Λ₁₂ = {Lambda_12:.4e} GeV")

# α₁⁻¹ = α₃⁻¹ crossing:
diff_13 = 1/alpha_3 - 1/alpha_1
slope_13 = float(b3 - b1)
if slope_13 != 0:
    ln_Lambda_13 = 2 * math.pi * diff_13 / slope_13
    Lambda_13 = M_Z * math.exp(ln_Lambda_13)
    print(f"\nα₁ = α₃ crossing:")
    print(f"  ln(Λ/M_Z) = {ln_Lambda_13:.4f}")
    print(f"  Λ₁₃ = {Lambda_13:.4e} GeV")

# Do they meet at one point?
print(f"\n--- Unification test ---")
if all(v > 0 for v in [Lambda_23, Lambda_12, Lambda_13]):
    print(f"  Λ₂₃ = {Lambda_23:.4e} GeV")
    print(f"  Λ₁₂ = {Lambda_12:.4e} GeV")
    print(f"  Λ₁₃ = {Lambda_13:.4e} GeV")
    ratio_spread = max(Lambda_23, Lambda_12, Lambda_13) / min(Lambda_23, Lambda_12, Lambda_13)
    print(f"  Spread ratio: {ratio_spread:.2f}")
    if ratio_spread < 10:
        print(f"  ** Near-unification (spread < 10×) **")
    else:
        print(f"  No clean unification (spread > 10×)")

# Connes' prediction: Λ ~ 10¹⁵ GeV, sin²θ_w(Λ) = 3/8
print(f"\n--- Connes comparison ---")
print(f"  Connes predicts Λ ~ 10¹⁵ GeV")
print(f"  Framework Λ₂₃ = {Lambda_23:.2e} GeV")
print(f"  Ratio framework/Connes: {Lambda_23/1e15:.2f}")

# Values at the crossing scales
print(f"\n--- Coupling values at crossing scales ---")
for name, Lambda_cross in [("Λ₂₃", Lambda_23), ("Λ₁₂", Lambda_12), ("Λ₁₃", Lambda_13)]:
    t = math.log(Lambda_cross / M_Z)
    a1_run = 1/(1/alpha_1 - float(b1)/(2*math.pi)*t)
    a2_run = 1/(1/alpha_2 - float(b2)/(2*math.pi)*t)
    a3_run = 1/(1/alpha_3 - float(b3)/(2*math.pi)*t)
    print(f"  At {name} = {Lambda_cross:.2e} GeV:")
    print(f"    α₁⁻¹ = {1/a1_run:.2f}, α₂⁻¹ = {1/a2_run:.2f}, α₃⁻¹ = {1/a3_run:.2f}")
    # Connes' SU(5) relation: g₃² = g₂² = 5/3 g₁²
    # i.e. α₃ = α₂ = 3/5 α₁ (in GUT normalization α₁ already has 5/3 factor)
    # so we need α₁ = α₂ = α₃ at unification
    print(f"    sin²θ_W = α₁/(α₁+α₂) = {a1_run/(a1_run+a2_run):.4f}")

# Framework-specific: what's the Planck mass / α_G?
M_Pl = 1.22e19  # GeV
print(f"\n--- Framework scales ---")
print(f"  Planck mass: {M_Pl:.2e} GeV")
print(f"  Λ₂₃ / M_Pl = {Lambda_23/M_Pl:.4f}")
print(f"  φ^(-107) × M_Pl ≈ {M_Pl * (1/1.618)**107:.2e} GeV (electron scale)")

print(f"\n{'=' * 70}")
