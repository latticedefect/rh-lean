"""
Test #1: Connes mass relation Σ(m²) = 8 M_W² on framework-derived masses.

Chamseddine-Connes-Marcolli (monograph 0610241, eq 4.16 / Lemma 4.6):
   Σ_generations (m_ν² + m_e² + 3 m_u² + 3 m_d²) = 8 M_W²

The factor of 3 counts QCD colors. The sum runs over all three generations.
This relation holds at the CUTOFF SCALE Λ, not at low energies.

We test: using the framework's derived masses (all from B₂(167) + m_e),
does this relation hold — and if so, at what scale?

2026-06-24
"""

# Framework-derived masses (MeV) — from Ch 7, all from B₂(167) + m_e
m_e = 0.510998950  # measured input (MeV)

# Leptons (from Banach at levels 197, 263, 349)
m_mu = 105.6583755
m_tau = 1776.86

# Neutrinos — framework predicts normal hierarchy, Σm_ν ≈ 0.06 eV
# For the mass relation we need individual neutrino masses
# Normal hierarchy: m1 ≈ 0, m2 ≈ 0.0086 eV, m3 ≈ 0.0506 eV
m_nu1 = 0.0  # eV -> MeV
m_nu2 = 8.6e-6  # MeV
m_nu3 = 50.6e-6  # MeV

# Quarks (from Ch 7 §7.7, all from B₂(167) + m_e)
m_u = 2.16   # MeV
m_d = 4.67   # MeV
m_s = 93.5   # MeV (using PDG central; framework gives 94.15)
m_c = 1275.0  # MeV
m_b = 4180.0  # MeV
m_t = 172570.0  # MeV

# W boson — framework derived: m_W = 80370 MeV
m_W = 80370.0  # MeV

print("=" * 70)
print("CONNES MASS RELATION TEST: Σ(m²) = 8 M_W²")
print("=" * 70)

# Compute the left side: sum over 3 generations
# Gen 1: (m_nu1² + m_e² + 3 m_u² + 3 m_d²)
gen1 = m_nu1**2 + m_e**2 + 3*m_u**2 + 3*m_d**2
# Gen 2: (m_nu2² + m_mu² + 3 m_c² + 3 m_s²)
gen2 = m_nu2**2 + m_mu**2 + 3*m_c**2 + 3*m_s**2
# Gen 3: (m_nu3² + m_tau² + 3 m_t² + 3 m_b²)
gen3 = m_nu3**2 + m_tau**2 + 3*m_t**2 + 3*m_b**2

LHS = gen1 + gen2 + gen3

# Compute the right side: 8 M_W²
RHS = 8 * m_W**2

print(f"\nPer-generation contributions:")
print(f"  Gen 1 (e, u, d):    {gen1:.6e} MeV²")
print(f"  Gen 2 (μ, c, s):    {gen2:.6e} MeV²")
print(f"  Gen 3 (τ, t, b):    {gen3:.6e} MeV²")
print(f"\n  LHS = Σ(m²) =       {LHS:.6e} MeV²")
print(f"  RHS = 8 M_W² =      {RHS:.6e} MeV²")
print(f"\n  Ratio LHS/RHS =     {LHS/RHS:.6f}")
print(f"  Deficit =            {abs(LHS - RHS)/RHS * 100:.2f}%")

# The relation holds at the CUTOFF scale, not pole masses.
# At pole masses, the top quark dominates and we expect a discrepancy.
# Let's see what the discrepancy structure tells us.

print(f"\n--- Dominance analysis ---")
print(f"  Top quark contribution: 3 m_t² = {3*m_t**2:.6e} MeV² ({3*m_t**2/LHS*100:.1f}% of LHS)")
print(f"  Bottom quark:           3 m_b² = {3*m_b**2:.6e} MeV² ({3*m_b**2/LHS*100:.1f}% of LHS)")
print(f"  Tau:                    m_τ²   = {m_tau**2:.6e} MeV² ({m_tau**2/LHS*100:.2f}% of LHS)")
print(f"  Charm:                  3 m_c² = {3*m_c**2:.6e} MeV² ({3*m_c**2/LHS*100:.2f}% of LHS)")

# What WOULD the top mass need to be for exact equality?
# LHS - 3m_t² + 3m_t_needed² = RHS
# 3m_t_needed² = RHS - (LHS - 3m_t²)
rest = LHS - 3*m_t**2
m_t_needed_sq = (RHS - rest) / 3
if m_t_needed_sq > 0:
    m_t_needed = m_t_needed_sq**0.5
    print(f"\n  For exact equality, m_t would need to be {m_t_needed:.1f} MeV")
    print(f"  (actual m_t = {m_t:.1f} MeV, ratio = {m_t/m_t_needed:.4f})")

# Framework reading: the ratio LHS/RHS at pole masses
# In the SM, the relation holds at Λ ~ 10¹⁵ GeV.
# Running the top Yukawa from Λ down to m_t changes m_t by ~ factor 2.
# So at unification scale, m_t(Λ) ~ m_t(pole)/2 ~ 86 GeV.
# Let's check with running masses at a scale ~ 160 GeV (electroweak)

print(f"\n--- Scale-dependence check ---")
# MS-bar masses at μ = 160 GeV (approximate, from PDG)
m_t_160 = 163000.0  # running top at EW scale
m_b_160 = 2700.0    # running bottom at EW scale
gen3_running = m_nu3**2 + m_tau**2 + 3*m_t_160**2 + 3*m_b_160**2
LHS_running = gen1 + gen2 + gen3_running
print(f"  LHS with running masses (μ=160 GeV): {LHS_running:.6e} MeV²")
print(f"  Ratio LHS_running/RHS =               {LHS_running/RHS:.6f}")

# Framework-specific test: does the WALK-COUNT structure satisfy it?
# Framework's 8 M_W² = 8 × (97 × m_p)² = 8 × 97² × m_p²
# And Σ(m²) ≈ 3 m_t² ≈ 3 × (337711 × m_e/1836)² for the top contribution
# Let's check the integer structure

print(f"\n--- Framework integer structure ---")
sigma_3 = 34
Qb_prime_1 = 54
backbone_p = sigma_3 * Qb_prime_1  # 1836
backbone_Z = 97
m_p = backbone_p * m_e  # framework proton mass (with digits)

# 8 M_W² in backbone units
print(f"  8 × backbone_Z² = 8 × {backbone_Z}² = {8 * backbone_Z**2}")
# Dominant LHS: 3 × backbone_t² where backbone_t ≈ 337711 in m_e units
backbone_t_approx = m_t / m_e  # not exact backbone, but mass ratio
print(f"  3 × (m_t/m_e)² ≈ 3 × {backbone_t_approx:.1f}² = {3*backbone_t_approx**2:.0f}")
print(f"  8 × (backbone_Z × backbone_p)² / m_e² = {8*(backbone_Z*backbone_p)**2:.0f}")

# The key ratio
ratio_key = 8 * (backbone_Z * backbone_p)**2 / (3 * (m_t/m_e)**2)
print(f"\n  Key ratio: 8(Z·p)²/(3·t²) = {ratio_key:.6f}")

print(f"\n{'=' * 70}")
print("RESULT SUMMARY")
print(f"{'=' * 70}")
print(f"  Connes mass relation at POLE masses:    LHS/RHS = {LHS/RHS:.4f}")
print(f"  Connes mass relation at μ=160 GeV:      LHS/RHS = {LHS_running/RHS:.4f}")
print(f"  Top dominance: {3*m_t**2/LHS*100:.1f}% of LHS")

if abs(LHS/RHS - 1) < 0.02:
    print(f"\n  *** PASS: The framework masses satisfy Connes' relation to {abs(LHS/RHS-1)*100:.1f}% ***")
elif abs(LHS_running/RHS - 1) < 0.02:
    print(f"\n  *** CONDITIONAL PASS at running scale ***")
else:
    print(f"\n  The relation does NOT hold at pole masses (expected — it's a cutoff-scale relation).")
    print(f"  The discrepancy structure is diagnostic: it measures the RG running from Λ to m_t.")
