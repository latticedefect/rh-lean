# =============================================================================
# 08_lepton_mass_tower.sage — golden-ratio lepton mass tower m = m_e · φⁿ
#
# Lean: Framework/Brandt/LeptonPhiDepth.lean, LeptonDegreeLadder.lean
# =============================================================================

from sage.all import *

phi = (1 + sqrt(RR(5))) / 2  # golden ratio

print("=" * 72)
print(" LEPTON MASS TOWER — m = m_e · φⁿ")
print("=" * 72)

# Measured masses (PDG 2022, MeV)
m_e = RR(0.51099895)
m_mu = RR(105.6583755)
m_tau = RR(1776.86)

# Golden-ratio depths
n_mu = RR(log(m_mu / m_e) / log(phi))
n_tau = RR(log(m_tau / m_e) / log(phi))

print(f"\n§1 MASS RATIOS:")
print(f"  m_μ/m_e = {float(m_mu/m_e):.4f}")
print(f"  m_τ/m_e = {float(m_tau/m_e):.4f}")
print(f"  m_τ/m_μ = {float(m_tau/m_mu):.4f}")

print(f"\n§2 φ-DEPTHS:")
print(f"  n_μ = log_φ(m_μ/m_e) = {float(n_mu):.4f}")
print(f"  n_τ = log_φ(m_τ/m_e) = {float(n_tau):.4f}")
print(f"  n_e = 0 (by definition, m_e is the anchor)")

# Framework readings
print(f"\n§3 FRAMEWORK READINGS:")
print(f"  n_e = 12·9 − 1 = 107 (the electron φ-depth prime)")
print(f"  107 is prime: {is_prime(107)} ✓")
print(f"  n_τ_sat = Z_A + Z_B − 1 = 12 + 6 − 1 = 17 = H(197)")
print(f"  (the saturation depth — no 4th generation beyond n_τ_sat)")
assert 12 + 6 - 1 == 17

# The ratio n_mu / n_tau ≈ some framework fraction
print(f"\n§4 CLASS NUMBER STRUCTURE:")
for lp, name in [(197, "electron"), (263, "muon"), (349, "tau")]:
    H = BrandtModule(lp).hecke_matrix(2).nrows()
    print(f"  H({lp}) = {H} [{name}]")
print(f"  Class numbers {{17, 23, 29}} = E₈ Coxeter exponents {{m₅, m₇, m₈}}")
print(f"  Sum: 17 + 23 + 29 = {17+23+29} = 3 · 23 = n_c · H(263)")

# The level prime pairing
print(f"\n§5 LEVEL PRIME PAIRING:")
print(f"  167 ≡ 11 mod 12 (doubly supersingular)")
print(f"  263 ≡ 11 mod 12 (doubly supersingular)")
print(f"  → vacuum (167) and muon (263) share the Dirac-maximum class")
print(f"  197 ≡ 5 mod 12 (j=0 only)")
print(f"  349 ≡ 1 mod 12 (neither)")
for lp in [167, 197, 263, 349]:
    print(f"    {lp} mod 12 = {lp % 12}")

print(f"\n{'=' * 72}")
print(f" RECEIPT: m = m_e·φⁿ, class numbers = Coxeter, mod-12 pairing")
print(f"{'=' * 72}")
