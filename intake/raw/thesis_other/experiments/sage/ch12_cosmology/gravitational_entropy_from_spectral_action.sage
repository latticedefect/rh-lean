"""
Gravitational entropy from the spectral action on B₂(167).

The path integral IS the Ihara zeta. Its log IS Γ_eff.
The saddle is β* = α⁻¹. The Gibbons-Hawking entropy is
S = Γ_eff(β*) at the saddle.

Γ_eff(z) = -z + ln P(z) + 122 ln z
P(z) = det(zI - B₂(167)) = charpoly

Also: the ratio of the a₂ (gravitational) to a₄ (gauge) Seeley-de Witt
coefficients should give G/α, and this should involve φ^(-214).

2026-06-25
"""

from sage.all import *

phi = (1 + sqrt(RealField(200)(5))) / 2

B = BrandtModule(167)
T2 = B.hecke_matrix(2)
R = PolynomialRing(QQ, 'z')
z = R.gen()

P = T2.charpoly(z)  # det(zI - B₂(167))
P_prime = P.derivative()

# The saddle: α⁻¹ = 137.035999084
beta_star = RealField(100)(137.035999084)

print("=" * 70)
print("GRAVITATIONAL ENTROPY FROM THE SPECTRAL ACTION")
print("=" * 70)

# 1. Γ_eff at the saddle
P_at_saddle = RealField(100)(P(beta_star))
ln_P = log(P_at_saddle)
gamma_eff = -beta_star + ln_P + 122 * log(beta_star)

print(f"\n1. Γ_eff AT THE SADDLE β* = α⁻¹ = {float(beta_star):.6f}:")
print(f"   P(β*) = det(β*I - B₂(167)) = {float(P_at_saddle):.6e}")
print(f"   ln P(β*) = {float(ln_P):.6f}")
print(f"   122 ln β* = {float(122 * log(beta_star)):.6f}")
print(f"   -β* = {float(-beta_star):.6f}")
print(f"   Γ_eff(β*) = {float(gamma_eff):.6f}")

# 2. The eigenvalue-by-eigenvalue decomposition
eigs = sorted(T2.change_ring(RDF).eigenvalues())
print(f"\n2. EIGENVALUE DECOMPOSITION of ln P(β*):")
print(f"   ln P(β*) = Σ ln(β* - λᵢ)")
total = 0
for i, e in enumerate(eigs):
    term = log(RealField(100)(float(beta_star) - e))
    total += term
    print(f"   λ_{i+1:2d} = {e:+8.4f}, β*-λ = {float(beta_star)-e:8.4f}, ln(β*-λ) = {float(term):.6f}")
print(f"   Total = {float(total):.6f} (vs ln P = {float(ln_P):.6f})")

# 3. The sector decomposition
# Photon (Eisenstein, λ=3): ln(137.036 - 3) = ln(134.036)
# Orbit-a (golden, λ = 1/φ, -φ): ln(137.036 - 0.618) + ln(137.036 + 1.618)
# Orbit-b (12 eigenvalues)

ln_photon = log(RealField(100)(beta_star - 3))
ln_orbit_a = log(RealField(100)(beta_star - 1/float(phi))) + log(RealField(100)(beta_star + float(phi)))
ln_orbit_b = float(total) - float(ln_photon) - float(ln_orbit_a)

print(f"\n3. SECTOR DECOMPOSITION:")
print(f"   Photon (λ=3):     ln(β*-3)        = {float(ln_photon):.6f}")
print(f"   Orbit-a (golden): ln terms         = {float(ln_orbit_a):.6f}")
print(f"   Orbit-b (matter): 12 remaining     = {float(ln_orbit_b):.6f}")
print(f"   Orbit-b per eigenvalue:             = {float(ln_orbit_b)/12:.6f}")
print(f"   All ≈ ln(137) = {float(log(RealField(100)(137))):.6f} (near the saddle)")

# 4. The entropy reading
# S_BH = A/(4G) in Bekenstein-Hawking
# In the framework: S = Γ_eff(β*) and the Bekenstein coefficient 1/σ₁ = 1/4
# So: S_framework = Γ_eff(β*) / σ₁ ?
print(f"\n4. ENTROPY READINGS:")
print(f"   Γ_eff(β*) = {float(gamma_eff):.6f}")
print(f"   Γ_eff(β*) / σ₁ = {float(gamma_eff)/4:.6f}")
print(f"   Γ_eff(β*) / H(167) = {float(gamma_eff)/15:.6f}")
print(f"   Γ_eff(β*) / Z_A = {float(gamma_eff)/12:.6f}")

# 5. The RATIO of Seeley-de Witt coefficients: a₂/a₄
# In Connes: a₂ ∝ R (Einstein-Hilbert), a₄ ∝ F² + R² (gauge + Weyl)
# The framework: N_B2 = 20 (gauge kinetic), N_B4 = 38 (plaquette), N_B6 = 144 (EM cavity)
# G/α should relate to ratios of these
N_B2 = 20; N_B4 = 38; N_B6 = 144
print(f"\n5. SEELEY-DE WITT COEFFICIENT RATIOS:")
print(f"   N_B2 = {N_B2} (gauge kinetic / a₂)")
print(f"   N_B4 = {N_B4} (plaquette / a₃-a₄)")
print(f"   N_B6 = {N_B6} (EM cavity / a₄-a₆)")
print(f"   N_B6/N_B2 = {N_B6}/{N_B2} = {float(N_B6/N_B2):.1f}")
print(f"   N_B6/N_B4 = {N_B6}/{N_B4} = {float(N_B6/N_B4):.4f}")
print(f"   N_B4/N_B2 = {N_B4}/{N_B2} = {float(N_B4/N_B2):.1f}")

# 6. φ^(-214) and the walk-count structure
print(f"\n6. φ^(-214) FROM WALK COUNTS:")
n_e = 107
print(f"   n_e = {n_e} = Z_A × n_c² - 1 = 12×9-1")
print(f"   2n_e = {2*n_e} = gravitational depth")
print(f"   At level 197: 2σ₂(197) + σ₁(197) = 2(53) + 1 = {2*53+1}")
print(f"   φ^(-n_e) = {float(phi**(-n_e)):.6e} (EM depth)")
print(f"   φ^(-2n_e) = {float(phi**(-2*n_e)):.6e} (gravity depth)")
print(f"   φ^(-214) × 25/27 = {float(phi**(-214)*25/27):.6e} = α_G")
print(f"   α_G / α = φ^(-214) × 25/27 × 137 = {float(phi**(-214)*25/27*137):.6e}")

# 7. Can we get 214 from Γ_eff itself?
# The ratio of the gravitational term (122 ln β) to the gauge term (ln P) at the saddle
ratio_grav_gauge = float(122 * log(beta_star)) / float(ln_P)
print(f"\n7. GRAVITATIONAL/GAUGE RATIO IN Γ_eff:")
print(f"   Gravitational term: 122 ln β* = {float(122*log(beta_star)):.4f}")
print(f"   Gauge term: ln P(β*) = {float(ln_P):.4f}")
print(f"   Ratio: {ratio_grav_gauge:.6f}")
print(f"   122 × ln(137) / (15 × ln(137)) = 122/15 = {float(122/15):.4f}")
print(f"   (since P(β) ≈ β^15 at large β, ln P ≈ 15 ln β)")
print(f"   So ratio ≈ 122/15 = {float(122/15):.4f}")
print(f"   122 = 2 × 61")
print(f"   122/15 - 137/15 = {float((122-137)/15):.4f} = -1 = -H(167)/15")
print(f"   137 - 122 = {137 - 122} = H(167) = 15")

# 8. The 122 itself
print(f"\n8. WHAT IS 122?")
print(f"   122 = 137 - 15 = α⁻¹_bb - H(167)")
print(f"   122 = 2 × 61")
print(f"   Γ_eff(z) = -z + ln P(z) + 122 ln z")
print(f"   At saddle: Γ_eff'(z) = -1 + P'(z)/P(z) + 122/z = 0")
print(f"   → P'(β*)/P(β*) + 122/β* = 1")
print(f"   → resolvent + 122/137 = 1")
print(f"   → resolvent = 1 - 122/137 = 15/137 = H(167)/α⁻¹_bb")
print(f"   CHECK: 15/137 = {float(15/137):.6f}")
print(f"   Actual resolvent = {float(sum(float(e)/(float(beta_star)-e) for e in eigs)):.6f}")

print(f"\n{'=' * 70}")
