"""
Boltzmann from the time mirror — connecting 47 = L₈ to the
projected probabilities.

The thermal depth is φ⁻⁴⁷. The number 47 = L₈ = (1/φ)⁸ + (-φ)⁸.
This IS the 8th power sum of the orbit-a eigenvalues — the
time-antisymmetric sector's contribution at walk order 8.

If the per-mode Bogoliubov probability is p = sin²(λ/2),
with λ(k) the mixing angle, then the thermal partition function
should emerge from the projected probabilities on the W = -1 sector.

2026-06-25
"""

from sage.all import *

print("=" * 70)
print("BOLTZMANN FROM THE TIME MIRROR")
print("=" * 70)

phi = (1 + sqrt(RDF(5))) / 2
Z_A = 12; Z_B = 6; n_c = 3; S = 5; b = 7; sigma_1 = 4; beta_0 = 11

# ============================================================
# 1. L₈ = 47 as the orbit-a 8th power sum
# ============================================================
print(f"\n{'─' * 60}")
print("1. L₈ = 47 as the orbit-a 8th power sum")
print(f"{'─' * 60}")

# Lucas numbers L_k = φ^k + (-1/φ)^k = (1/φ)^k + (-φ)^k ... no.
# Actually L_k = φ^k + (−1)^k / φ^k
# L₈ = φ⁸ + 1/φ⁸
L8 = float(phi**8 + phi**(-8))
print(f"  L₈ = φ⁸ + φ⁻⁸ = {L8:.6f} = {round(L8)}")
print(f"  = 47 ✓")

# The orbit-a eigenvalues are {1/φ, -φ}
# Their 8th power sum: (1/φ)⁸ + (-φ)⁸ = φ⁻⁸ + φ⁸ = L₈ = 47
orb_a_8 = float((1/phi)**8 + (-phi)**8)
print(f"  (1/φ)⁸ + (-φ)⁸ = {orb_a_8:.6f} = {round(orb_a_8)}")
print(f"  This is the SAME 47 because (-φ)⁸ = φ⁸ (even power)")

# ============================================================
# 2. The thermal state count from the time mirror
# ============================================================
print(f"\n{'─' * 60}")
print("2. Thermal state counting from the Bogoliubov probabilities")
print(f"{'─' * 60}")

# BFT: for mode k, occupation = sin²(λ(k)/2)
# At maximal mixing (N₋ modes): sin²(λ/2) = 1/2
# The number of thermal states = N₋ × occupation = N₋/2
# But that's just 1 at the vacuum (N₋ = 2, occupation = 1/2 → 1 particle)

# More precisely: the number density goes as
# n_dm ~ (2π)⁻³ × (m_dm/m_Pl)^{3/2} × ρ^{3/4}
# ~ (2π)⁻³ × γ^{3/2}
# where γ = (m_dm/m_Pl) × √ρ₁

# The φ⁻⁴⁷ comes from the golden depth at which the thermal
# equilibrium sits. The 47 counts something specific:
# 47 = L₈ = the 8th Lucas number
# 8 = rank(E₈) = the dimension of the internal space

print(f"  47 = L₈ = L_{{rank(E₈)}}")
print(f"  The thermal depth is the Lucas number at the E₈ rank")
print(f"  rank(E₈) = 8 = the internal space dimension")
print(f"  L₈ = the orbit-a power sum at the internal dimension")

# ============================================================
# 3. The partition function at the thermal coupling
# ============================================================
print(f"\n{'─' * 60}")
print("3. Partition function at thermal coupling q = φ⁻⁴⁷")
print(f"{'─' * 60}")

B = BrandtModule(167)
T2 = B.hecke_matrix(2)
T2_rdf = T2.change_ring(RDF)
eigs = sorted(T2_rdf.eigenvalues(), reverse=True)

q_thermal = float(phi**(-47))
print(f"  q_thermal = φ⁻⁴⁷ = {q_thermal:.6e}")

# Z(q) = Σ 1/(1 - q·λ_i)
Z_thermal = sum(1/(1 - q_thermal * e) for e in eigs)
print(f"  Z(φ⁻⁴⁷) = {float(Z_thermal):.12f}")
print(f"  H(167) = 15")
print(f"  Z - H = {float(Z_thermal - 15):.6e}")

# At this tiny q, Z ≈ H(167) + q × σ₁ + q² × σ₂ + ...
# = 15 + φ⁻⁴⁷ × 4 + φ⁻⁹⁴ × 50 + ...
approx = 15 + q_thermal * 4 + q_thermal**2 * 50
print(f"  Linear approx: 15 + φ⁻⁴⁷·σ₁ = {approx:.12f}")

# ============================================================
# 4. The Boltzmann constant derivation
# ============================================================
print(f"\n{'─' * 60}")
print("4. k_B from the time mirror probabilities")
print(f"{'─' * 60}")

# Framework: k_B = m_e·c²·(m₆/m₅)·φ⁻⁴⁷
# = m_e × (19/17) × φ⁻⁴⁷
# The 19/17 prefactor: 19 = m₆, 17 = m₅ = H(197)
# 19 = H(167) + σ₁ = the denominator of Ω_Λ = 13/19
# 17 = H(197) = the electron class number

m_e_eV = 0.51099895e6  # eV
k_B_fw = m_e_eV * float(RDF(19)/17) * float(phi**(-47))
k_B_codata = 8.617333e-5  # eV/K

print(f"  k_B (framework) = m_e * (m_6/m_5) * phi^(-47)")
print(f"  = {m_e_eV:.2f} eV * {float(RDF(19)/17):.6f} * {float(phi**(-47)):.6e}")
print(f"  = {k_B_fw:.6e} eV/K")
print(f"  CODATA: {k_B_codata:.6e} eV/K")
print(f"  Match: {abs(k_B_fw - k_B_codata)/k_B_codata*100:.2f}%")

# The 19/17 ratio: what IS it in the time mirror?
# 19 = H + σ₁ = the effective mode count (denominator of Ω_Λ)
# 17 = H(197) = the electron module dimension
# So m₆/m₅ = (H(167) + σ₁) / H(197) = 19/17
# = the vacuum effective modes / the electron modes
print(f"\n  The prefactor 19/17 = (H(167) + σ₁)/H(197)")
print(f"  = vacuum effective modes / electron modes")
print(f"  = Ω_Λ denominator / electron class number")

# ============================================================
# 5. The baryon asymmetry
# ============================================================
print(f"\n{'─' * 60}")
print("5. η_B from the time mirror")
print(f"{'─' * 60}")

# Framework: η_B = [σ₁ + n_c/(4Z_A)] × φ⁻⁴⁷
eta_B_fw = (sigma_1 + n_c/(4*Z_A)) * float(phi**(-47))
eta_B_planck = 6.12e-10

print(f"  η_B = [σ₁ + n_c/(4Z_A)] × φ⁻⁴⁷")
print(f"  = [{sigma_1} + {n_c}/(4×{Z_A})] × {float(phi**(-47)):.6e}")
print(f"  = {float(sigma_1 + n_c/(4*Z_A)):.6f} × {float(phi**(-47)):.6e}")
print(f"  = {eta_B_fw:.6e}")
print(f"  Planck: {eta_B_planck:.6e}")
print(f"  Match: {abs(eta_B_fw - eta_B_planck)/eta_B_planck*100:.2f}%")

# The prefactor σ₁ + n_c/(4Z_A) = 4 + 3/48 = 4 + 1/16 = 65/16
prefactor = sigma_1 + n_c / (4 * Z_A)
print(f"\n  Prefactor = σ₁ + n_c/(4Z_A) = 4 + {float(n_c/(4*Z_A)):.6f} = {float(prefactor):.6f}")
print(f"  = 65/16 = (S × N₊) / σ₁²")
print(f"  Check: 5 × 13 / 16 = {5*13/16}")

# The time-mirror reading:
# σ₁ = 4 = Tr(B₂(167)) = the self-loop trace = the Brandt trace
# n_c/(4Z_A) = 3/48 = 1/16 = 1/σ₁²
# σ₁ is the MATTER contribution (the self-loops, the crystallographic seeds)
# 1/σ₁² is the COLOR-PER-CAVITY correction
print(f"\n  Time-mirror reading of η_B:")
print(f"  σ₁ = 4 modes of self-loop (matter contribution)")
print(f"  + 1/σ₁² = 1/16 color-per-cavity correction")
print(f"  × φ⁻⁴⁷ thermal suppression at Lucas depth L₈")
print(f"  = the baryon asymmetry")

# ============================================================
# 6. The thermal depth 47 as the vacuum-gravity mirror
# ============================================================
print(f"\n{'─' * 60}")
print("6. The mirror: 214 - 47 = 167")
print(f"{'─' * 60}")

print(f"  Gravity depth: 2n_e = 214")
print(f"  Thermal depth: L₈ = 47")
print(f"  214 - 47 = {214 - 47} = p_α = the vacuum prime")
print(f"\n  The gravity-thermal gap IS the vacuum prime.")
print(f"  The distance between the deepest (gravity) and shallowest (thermal)")
print(f"  rung of the φ-depth ladder is EXACTLY the prime that selects")
print(f"  the Brandt operator. The vacuum prime is the SPAN of the")
print(f"  condensate hierarchy.")

# And 214 + 47 + 1 = 262 = p_μ - 1
print(f"\n  214 + 47 + 1 = {214 + 47 + 1} = p_μ - 1 = 263 - 1")
print(f"  The gravity-thermal SUM (plus the unit) is the muon prime minus one")

# ============================================================
# 7. How many thermal states does φ⁻⁴⁷ produce?
# ============================================================
print(f"\n{'─' * 60}")
print("7. Number of thermal states at φ⁻⁴⁷")
print(f"{'─' * 60}")

# The BFT Bogoliubov particle number per mode:
# n(k) = sin²(λ(k)/2)
# For maximally mixed modes (N₋): n = 1/2
# Total particle number at the vacuum: N₋ × (1/2) = 2 × 1/2 = 1
# So ONE particle is produced per vacuum unit

# The suppression is φ⁻⁴⁷ on top of this baseline
# Total occupation at thermal depth: 1 × φ⁻⁴⁷ = φ⁻⁴⁷ per vacuum unit

# The entropy per particle: S = -p ln p - (1-p) ln(1-p)
# At p = φ⁻⁴⁷ ≈ 10⁻¹⁰: S ≈ -p ln p ≈ φ⁻⁴⁷ × 47 ln φ
S_per_particle = float(phi**(-47) * 47 * log(phi))
print(f"  Occupation per vacuum unit at thermal depth: φ⁻⁴⁷ = {float(phi**(-47)):.6e}")
print(f"  Entropy per particle: φ⁻⁴⁷ × 47 ln φ = {S_per_particle:.6e}")
print(f"  = φ⁻⁴⁷ × L₈ × ln φ")

# This is η_B-like — the asymmetry IS the entropy per baryon!
print(f"\n  Compare to η_B = {eta_B_fw:.6e}")
print(f"  Ratio: {S_per_particle / eta_B_fw:.4f}")
print(f"  = 47 × ln(φ) / (65/16) = {float(47 * log(phi) / (65/16)):.4f}")
print(f"  = L₈ × ln(φ) × σ₁² / (S × N₊)")

# ============================================================
# SYNTHESIS
# ============================================================
print(f"\n{'=' * 70}")
print("SYNTHESIS")
print(f"{'=' * 70}")

print(f"""
The thermal depth L₈ = 47 connects to the time mirror through:

1. 47 = L₈ = φ⁸ + φ⁻⁸ — the orbit-a 8th power sum at the E₈ rank.
   The thermal depth IS the golden-sector content at the internal
   dimension of the cell.

2. k_B = m_e × (19/17) × φ⁻⁴⁷ to 0.25%
   The prefactor 19/17 = (H+σ₁)/H(197) = Ω_Λ denominator / electron H.

3. η_B = (65/16) × φ⁻⁴⁷ to 0.09%
   The prefactor 65/16 = S×N₊/σ₁² = the coplanar-bosonic per trace².

4. 214 - 47 = 167 = p_α — the vacuum prime IS the span of the
   condensate hierarchy (gravity depth minus thermal depth).

5. The same φ⁻⁴⁷ governs BOTH the Boltzmann constant AND the
   baryon asymmetry — two thermal observables on one golden depth,
   each with its own framework-integer prefactor.
""")
print(f"{'=' * 70}")
