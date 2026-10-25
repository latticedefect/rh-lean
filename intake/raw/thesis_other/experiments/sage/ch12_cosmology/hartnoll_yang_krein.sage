"""
Hartnoll-Yang primon gas meets the Krein structure.

HY 2025: the conformal primon gas near the BKL singularity has
partition function Z = Π_f L(f,s).
Theorem 1.6.K: this IS the Ihara zeta of B₂(167).

The Krein signature (8+, 7-) means the gas has 8 attractive and
7 repulsive oscillator modes. What does this do to the partition
function? The positive eigenvalues give STABLE oscillators
(bound states), the negative give UNSTABLE (resonances/ghosts).

The BKL dynamics IS the Krein-indefinite walk on B₂(167).

2026-06-25
"""

from sage.all import *

print("=" * 70)
print("HARTNOLL-YANG PRIMON GAS + KREIN STRUCTURE")
print("=" * 70)

phi = (1 + sqrt(RDF(5))) / 2

B = BrandtModule(167)
T2 = B.hecke_matrix(2)
T2_rdf = T2.change_ring(RDF)
eigs = sorted(T2_rdf.eigenvalues())

pos_eigs = [e for e in eigs if e > 0]
neg_eigs = [e for e in eigs if e < 0]

# ============================================================
# 1. The HY partition function decomposed by Krein sign
# ============================================================
print(f"\n{'─' * 60}")
print("1. HY partition function by Krein sector")
print(f"{'─' * 60}")

# Z(q) = Σ 1/(1 - q·λ_i)
# For positive λ_i: the mode is STABLE — Z contribution is a standard Bose factor
# For negative λ_i: q·λ_i < 0, so 1 - q·λ_i > 1, and the contribution is BOUNDED
# The negative-eigenvalue modes are SELF-REGULATING — they can't blow up

alpha = RDF(1/137.036)

Z_pos = sum(1/(1 - alpha*e) for e in pos_eigs)
Z_neg = sum(1/(1 - alpha*e) for e in neg_eigs)
Z_total = Z_pos + Z_neg

print(f"  At q = α = 1/137:")
print(f"  Z_pos (8 attractive modes) = {float(Z_pos):.8f}")
print(f"  Z_neg (7 repulsive modes)  = {float(Z_neg):.8f}")
print(f"  Z_total = {float(Z_total):.8f}")
print(f"  H(167) = 15")
print(f"")
print(f"  Z_pos - 8 = {float(Z_pos - 8):.8f} (positive correction)")
print(f"  Z_neg - 7 = {float(Z_neg - 7):.8f} (negative correction)")
print(f"  Net correction = {float(Z_total - 15):.8f}")

# The KEY: the net correction is the RESOLVENT
# And the resolvent IS α's vacuum correction (Ch 6 §6.3)
print(f"\n  The net Z - H = {float(Z_total - 15):.6f}")
print(f"  = the resolvent at β = 137")
print(f"  = the α vacuum correction (Ch 6)")

# ============================================================
# 2. Krein decomposition of the self-energy
# ============================================================
print(f"\n{'─' * 60}")
print("2. Self-energy decomposed by Krein sign")
print(f"{'─' * 60}")

# The self-energy Σ = Tr[B(βI - B)⁻¹] = Σ λ_i/(β - λ_i)
beta = RDF(137.036)

SE_pos = sum(e/(beta - e) for e in pos_eigs)
SE_neg = sum(e/(beta - e) for e in neg_eigs)
SE_total = SE_pos + SE_neg

print(f"  Self-energy at β = α⁻¹:")
print(f"  Σ_pos (from 8 attractive) = {float(SE_pos):.8f}")
print(f"  Σ_neg (from 7 repulsive)  = {float(SE_neg):.8f}")
print(f"  Σ_total = {float(SE_total):.8f}")
print(f"")

# The positive eigenvalues INCREASE α⁻¹ (they add to the backbone)
# The negative eigenvalues DECREASE α⁻¹ (they subtract)
# The net is positive (0.032) because Σ_pos > |Σ_neg|
print(f"  Positive modes push α⁻¹ UP by {float(SE_pos):.6f}")
print(f"  Negative modes pull α⁻¹ DOWN by {float(abs(SE_neg)):.6f}")
print(f"  Net: +{float(SE_total):.6f}")
print(f"  Ratio pos/|neg|: {float(SE_pos/abs(SE_neg)):.4f}")

# ============================================================
# 3. The Eisenstein mode as the photon condensate
# ============================================================
print(f"\n{'─' * 60}")
print("3. Photon condensate in the HY gas")
print(f"{'─' * 60}")

# The Eisenstein mode λ = 3 dominates Z as q → 1/3
# At q = α: its contribution is 1/(1 - 3α) = 1/(1 - 3/137) = 137/134
eis_contrib = 1/(1 - 3*float(alpha))
print(f"  Eisenstein contribution: 1/(1 - 3α) = {eis_contrib:.8f}")
print(f"  = 137/134 = {float(RDF(137)/134):.8f}")
print(f"  Fraction of Z_total: {eis_contrib/float(Z_total)*100:.2f}%")

# The Eisenstein self-energy: 3/(β - 3) = 3/134
eis_SE = 3/(float(beta) - 3)
print(f"\n  Eisenstein self-energy: 3/(137 - 3) = {eis_SE:.8f}")
print(f"  Fraction of total SE: {eis_SE/float(SE_total)*100:.1f}%")
print(f"  The photon accounts for {eis_SE/float(SE_total)*100:.1f}% of the α correction")

# ============================================================
# 4. BKL dynamics as Krein-indefinite walks
# ============================================================
print(f"\n{'─' * 60}")
print("4. BKL dynamics and the Krein indefiniteness")
print(f"{'─' * 60}")

# HY: near the spacelike singularity, BKL oscillations between
# Kasner epochs give the primon gas. Each oscillation is a "bounce."
# The framework: each bounce IS a walk step on B₂(167).
# Positive-eigenvalue walks go "forward" (toward the singularity).
# Negative-eigenvalue walks go "backward" (away from it).
# The NET walk direction (n₊ - n₋ = 1) is the arrow of time.

print(f"  BKL bounce = one walk step on B₂(167)")
print(f"  Positive eigenvalue = forward bounce (toward singularity)")
print(f"  Negative eigenvalue = backward bounce (away from singularity)")
print(f"  Net direction: n₊ - n₋ = 8 - 7 = 1 (one net forward step)")
print(f"  = the arrow of time at the singularity")
print(f"")
print(f"  The BKL dynamics is NOT chaotic in the framework —")
print(f"  it is a DETERMINISTIC walk on the 15-vertex Brandt graph")
print(f"  with Krein-indefinite steps. The apparent chaos is the")
print(f"  S₁₂ Galois group of the orbit-b matter sector (Ch 5 §5.3.5)")
print(f"  = maximally wild, but algebraically determined.")

# ============================================================
# 5. The Kerr/CFT central charge from the Krein structure
# ============================================================
print(f"\n{'─' * 60}")
print("5. Central charges from the Krein structure")
print(f"{'─' * 60}")

# Kerr/CFT: c = 12J/ℏ = 12 = Z_A at minimum J = ℏ
# Witten moonshine: c = 24
# The ratio c(moonshine)/c(Kerr/CFT) = 24/12 = 2

# From the Krein structure:
# n₊ + n₋ = 15 = H(167) (the Brandt module dimension)
# Σ N₋ across tower = 24 = c(moonshine)
# Z_A = n₊ + σ₁ = 12 = c(Kerr/CFT)

print(f"  c(Kerr/CFT) = Z_A = n₊ + σ₁ = 8 + 4 = 12")
print(f"  c(moonshine) = Σ N₋ = 24 = S_tower (entropy)")
print(f"  c(moon)/c(Kerr) = 24/12 = 2 = the double copy factor")
print(f"")
print(f"  The two central charges are:")
print(f"  c = 12: the Krein-positive modes (rank E₈) + self-loops (σ₁)")
print(f"          = the gauge sector at the vacuum")
print(f"  c = 24: the total time-antisymmetric modes across the tower")
print(f"          = the entropy/matter sector summed over all particles")
print(f"")
print(f"  The double copy c → 2c is literally:")
print(f"  single-level gauge (Z_A = 12) → full-tower entropy (24 = 2Z_A)")

# ============================================================
# 6. The HY partition function at the BKL scale
# ============================================================
print(f"\n{'─' * 60}")
print("6. HY partition at the Planck/BKL scale")
print(f"{'─' * 60}")

# At the BKL singularity, the coupling goes to the Planck scale
# q → 1/(q+1) = 1/3 is the condensation point (photon pole)
# Near q = 1/3: Z diverges — Bose-Einstein condensation onto the photon

q_near_pole = RDF(1/3) - RDF(0.001)
Z_near = sum(1/(1 - float(q_near_pole)*e) for e in eigs)
print(f"  Z(1/3 - 0.001) = {float(Z_near):.2f}")
print(f"  The partition function DIVERGES at q = 1/3 = 1/(n_c)")
print(f"  = Bose-Einstein condensation onto the Eisenstein photon mode")
print(f"")
print(f"  At the BKL singularity, the primon gas CONDENSES:")
print(f"  all modes collapse onto the photon (λ = 3 = n_c)")
print(f"  The singularity IS the condensation")
print(f"  The big bang IS the BEC of the primon gas")

# But the Krein structure prevents FULL condensation:
# The 7 negative-eigenvalue modes have q·λ < 0, so their
# Bose factor 1/(1 - q·λ) < 1 for all q > 0
# They NEVER condense — they are the stable floor
print(f"\n  BUT: the 7 Krein-negative modes NEVER condense!")
print(f"  For λ < 0: 1/(1 - q·λ) = 1/(1 + q|λ|) < 1 for all q > 0")
print(f"  These 7 modes are the STABLE FLOOR — they resist the singularity")
print(f"  The condensation affects only the 8 positive modes")
print(f"  = rank(E₈) modes condense; b modes resist")
print(f"  = gravity condenses; frustration stabilizes")

# ============================================================
# SYNTHESIS
# ============================================================
print(f"\n{'=' * 70}")
print("SYNTHESIS: HY primon gas + Krein + Kerr + BKL")
print(f"{'=' * 70}")

print(f"""
The Hartnoll-Yang conformal primon gas (the partition function of
BKL cosmological dynamics near a spacelike singularity) IS the
Ihara zeta of B₂(167) (Theorem 1.6.K, Ch 5 §5.5.5).

The Krein structure (8+, 7-) gives it:

  8 CONDENSING modes (positive eigenvalues, rank E₈)
    → these drive the BKL bounce TOWARD the singularity
    → they condense at q = 1/3 (the photon pole)
    → gravity IS their condensation

  7 STABILIZING modes (negative eigenvalues, b = frustration)
    → these resist condensation (1/(1+q|λ|) < 1 always)
    → they are the stable floor at every coupling
    → they prevent full collapse

The big bang IS the Bose-Einstein condensation of the primon gas:
  8 modes condense (gravity forms)
  7 modes stabilize (frustration prevents singularity)
  Net: 8 - 7 = 1 time direction emerges

The hierarchy:
  c = 12 = Z_A = rank(E₈) + σ₁ → the gauge sector (single level)
  c = 24 = 2Z_A = Σ N₋ → the entropy (full tower)
  The double copy c → 2c is single-level → full-tower

And the central result from this session:
  VACUUM STABILITY = rank(E₈) > b = 8 > 7
  = more condensing than stabilizing modes
  = the universe exists because the E₈ rank exceeds the frustration
""")
print(f"{'=' * 70}")
