# =============================================================================
# 10_collective_closure.sage — §4.3.4: collective closure (light vs mass)
#
# THE COMPUTATION:
#   The photon's closure count N_γ = lcm(n_c, Z_A²-1) = lcm(3, 143) = 429
#   The electron's count N_e = σ₁·n_e = 4·107 = 428 = N_γ - 1
#   gcd(3, 143) = 1 → both cycles close exactly at 429
#   Mass = the deficit 2π/143 from failing to close
#
# SOURCE: fresh_start/54 §2
# LEAN: Framework/Substrate/CollectiveClosure.lean
# TIER: computation (the lcm/gcd); identification (the mass reading)
# =============================================================================

from sage.all import *

print("=" * 72)
print(" COLLECTIVE CLOSURE — §4.3.4")
print("=" * 72)

n_c = 3
Z_A = 12
sigma1 = 4
n_e = 107  # electron phi-depth

# Color cycle period
color_period = n_c
print(f"\n  Color cycle period: n_c = {color_period}")

# Phase cycle period
cavity = Z_A^2
phase_period = cavity - 1
print(f"  Phase cycle period: Z_A² - 1 = {cavity} - 1 = {phase_period}")
print(f"    = {factor(phase_period)} = 11 · 13 = β₀ · N₊")

# Photon closure
g = gcd(color_period, phase_period)
N_gamma = lcm(color_period, phase_period)
print(f"\n  gcd({color_period}, {phase_period}) = {g}")
assert g == 1
print(f"  gcd = 1 → coprime, both cycles close exactly")
print(f"  N_γ = lcm({color_period}, {phase_period}) = {N_gamma}")
assert N_gamma == 429
print(f"     = n_c · (Z_A² - 1) = {n_c} · {phase_period} = {n_c * phase_period}")
print(f"  The photon mode spans 429 cells — MASSLESS ✓")

# Electron closure
N_e = sigma1 * n_e
print(f"\n  N_e = σ₁ · n_e = {sigma1} · {n_e} = {N_e}")
print(f"  N_γ - N_e = {N_gamma} - {N_e} = {N_gamma - N_e}")
assert N_gamma - N_e == 1
print(f"  The electron is ONE CELL SHORT of closure → MASSIVE ✓")
print(f"  Phase deficit = 2π/{phase_period} = 2π/143")

# Exceptional shell ladder
print(f"\n  The exceptional shell ladder:")
shells = [12, 18, 42, 54, 78, 248, 428]
names = ['Z_A', 'h(E₇)', 'n_c·dim(G₂)', 'Q_b\'(1)', 'dim(E₆)', 'dim(E₈)', 'σ₁·n_e']
for s, n in zip(shells, names):
    print(f"    {s:4d} = {n}")

print("\n" + "=" * 72)
print(" RECEIPT: N_γ = 429 (closed → massless); N_e = 428 (one short → massive)")
print("=" * 72)
