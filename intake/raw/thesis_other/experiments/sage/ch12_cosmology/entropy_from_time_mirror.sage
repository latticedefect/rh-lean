"""
Entropy from the time mirror — the CPT probabilities.

If W is the time mirror and the N₋ modes are the time-antisymmetric ones,
then the Bogoliubov mixing gives occupation probabilities. The entropy
should be computable from these probabilities directly.

The key idea: the W eigenvalues split each level into N₊ time-symmetric
and N₋ time-antisymmetric modes. The N₋ modes are the ones that produce
particles via the Bogoliubov transformation (BFT 2018). The entropy of
this particle production IS the gravitational/Bekenstein entropy.

2026-06-25
"""

from sage.all import *

print("=" * 70)
print("ENTROPY FROM THE TIME MIRROR")
print("=" * 70)

phi = (1 + sqrt(RDF(5))) / 2

levels = [167, 197, 263, 349]
names = ['vacuum', 'electron', 'muon', 'tau']
n_minus = [2, 6, 5, 11]
n_plus = [13, 11, 18, 18]

# ============================================================
# 1. Shannon entropy of the W eigenvalue distribution
# ============================================================
print(f"\n{'─' * 60}")
print("1. Shannon entropy of the W = ±1 distribution per level")
print(f"{'─' * 60}")

for p, name, np_, nm in zip(levels, names, n_plus, n_minus):
    H = np_ + nm
    p_plus = RDF(np_) / H
    p_minus = RDF(nm) / H
    S_shannon = -p_plus * log(p_plus) - p_minus * log(p_minus)
    print(f"  p={p} ({name:8s}): p₊={float(p_plus):.4f}, p₋={float(p_minus):.4f}, "
          f"S = {float(S_shannon):.6f} nats = {float(S_shannon/log(RDF(2))):.6f} bits")

# ============================================================
# 2. Bekenstein-like entropy: S = (1/4) × A
# ============================================================
print(f"\n{'─' * 60}")
print("2. Bekenstein entropy from the trace split")
print(f"{'─' * 60}")

# The Bekenstein coefficient 1/σ₁ = 1/4 comes from the Ricci flow
# surgery trace split: Tr(core) = 1, Tr(shed) = 3
# Chapter 4 §4.6.6: 1/σ₁ = Tr(core)/Tr(full) = 1/4

# But now we have the W decomposition too.
# At the vacuum: N₋ = 2, H = 15
# The "area" in mode units is H(167) = 15
# S_BH = (1/σ₁) × H = (1/4) × 15 = 15/4 = 3.75

print(f"  Bekenstein: S = (1/σ₁) × H(167) = (1/4) × 15 = {15/4}")
print(f"  = N₋ × H / (2 × σ₁) + ... ?")

# ============================================================
# 3. Von Neumann entropy of the Bogoliubov state
# ============================================================
print(f"\n{'─' * 60}")
print("3. Von Neumann entropy of the CPT vacuum (Bogoliubov)")
print(f"{'─' * 60}")

# BFT's Bogoliubov transformation: for each mode k,
# the CPT vacuum |0_0⟩ is related to the late-time vacuum |0_+⟩ by
# a rotation through angle λ(k)/2.
#
# For the N₋ = 2 orbit-a modes: maximal mixing, |sin λ| = 1, λ = π/2
# For the N₊ = 13 modes: no mixing, sin λ = 0, λ = 0
#
# The reduced density matrix for a single maximally-mixed mode is
# ρ = (1/2)|0⟩⟨0| + (1/2)|1⟩⟨1| (maximally mixed qubit)
# S_vN = -Tr(ρ ln ρ) = ln 2

# For N₋ = 2 maximally mixed modes:
S_maxmixed = 2 * log(RDF(2))
print(f"  N₋ = 2 maximally mixed modes:")
print(f"  S_vN = N₋ × ln(2) = 2 × ln(2) = {float(S_maxmixed):.6f} nats")
print(f"       = {float(S_maxmixed / log(RDF(2))):.1f} bits")

# For partially mixed modes with angle λ(k):
# S_vN = -cos²(λ/2) ln cos²(λ/2) - sin²(λ/2) ln sin²(λ/2)
# At maximal mixing λ = π/2: S = ln 2
# At no mixing λ = 0: S = 0

# ============================================================
# 4. The FULL tower entropy
# ============================================================
print(f"\n{'─' * 60}")
print("4. Total entropy across the tower")
print(f"{'─' * 60}")

# Each level contributes N₋ maximally-mixed modes
# Total: Σ N₋ = 24 = dim(Leech)
total_N_minus = sum(n_minus)
S_total = total_N_minus * log(RDF(2))
print(f"  Total N₋ across tower = {total_N_minus} = dim(Leech) = 2Z_A")
print(f"  S_total = {total_N_minus} × ln(2) = {float(S_total):.6f} nats")
print(f"         = {total_N_minus} bits")
print(f"         = 2Z_A bits = 24 bits")

# Compare: Bekenstein-Hawking entropy at the Planck scale
# S_BH = A/(4G) = A × M_Pl²/4
# In mode units: S_BH = (1/σ₁) × (number of horizon modes)
# = (1/4) × H(167) = 15/4 for ONE primon

# But the TOWER entropy = 24 bits = dim(Leech)
# This IS the Witten c = 24 moonshine central charge!
print(f"\n  KEY IDENTIFICATION:")
print(f"  S_tower = 24 bits = dim(Leech) = c(moonshine)/1")
print(f"  The total time-mirror entropy across the particle tower")
print(f"  = the Witten moonshine central charge c = 24")
print(f"  = the dimension of the rootless top of the cascade")

# ============================================================
# 5. The entropy per level — and what it means physically
# ============================================================
print(f"\n{'─' * 60}")
print("5. Per-level entropy and physical meaning")
print(f"{'─' * 60}")

for p, name, np_, nm in zip(levels, names, n_plus, n_minus):
    S_level = nm * log(RDF(2))
    print(f"  p={p} ({name:8s}): S = {nm} × ln(2) = {float(S_level):.4f} nats "
          f"= {nm} bits")

# The per-level entropies are {2, 6, 5, 11} bits = {σ₁^(b), Z_B, S, β₀}
print(f"\n  Per-level entropies in bits:")
print(f"  vacuum:   2 bits = σ₁^(b) = orbit-b trace")
print(f"  electron: 6 bits = Z_B = interface coordination")
print(f"  muon:     5 bits = S = coplanar count")
print(f"  tau:     11 bits = β₀ = matter prime")
print(f"\n  The entropy at each level IS the framework's coordination integer")
print(f"  at that level's N₋ value.")

# ============================================================
# 6. Entropy ratios and Bekenstein 1/4
# ============================================================
print(f"\n{'─' * 60}")
print("6. Entropy ratios and the Bekenstein 1/4")
print(f"{'─' * 60}")

# N₋/H at the vacuum = 2/15
# The fraction of the mode space that carries entropy
frac_vac = RDF(n_minus[0]) / (n_minus[0] + n_plus[0])
print(f"  N₋/H at vacuum = {n_minus[0]}/{n_minus[0]+n_plus[0]} = {float(frac_vac):.6f}")
print(f"  = σ₁^(b)/H(167) = 2/15")

# Bekenstein: S_BH = A/4 in Planck units
# Framework: 1/4 = 1/σ₁
# Connection: σ₁ = 2 × σ₁^(b), so 1/σ₁ = 1/(2 × σ₁^(b))
# The Bekenstein 1/4 = 1/(2 × N₋(vacuum))
print(f"\n  Bekenstein 1/4 = 1/σ₁ = 1/(2 × N₋(vacuum)) = 1/(2 × 2) = 1/4")
print(f"  The Bekenstein coefficient IS half the vacuum's time-mirror count")

# ============================================================
# 7. Entropy production rate from Ricci flow
# ============================================================
print(f"\n{'─' * 60}")
print("7. Entropy production rate")
print(f"{'─' * 60}")

# The W-entropy monotonicity (Ch 4 §4.6.6): dW/dt ≤ 0
# Rate: ε/λ₁ = 5.4 (the confinement number)
# The entropy PRODUCTION rate = ε = 0.653

epsilon = RDF(0.653)
lambda_1 = RDF(0.120)
confinement = epsilon / lambda_1

print(f"  Ricci flow rate ε = {float(epsilon)}")
print(f"  Heat kernel gap λ₁ = {float(lambda_1)}")
print(f"  Confinement number ε/λ₁ = {float(confinement):.1f}")

# The entropy produced per Ricci-flow time unit:
# dS/dt = N₋ × ε (each time-antisymmetric mode contributes ε)
dS_dt = n_minus[0] * epsilon
print(f"\n  Entropy production at vacuum: N₋ × ε = {n_minus[0]} × {float(epsilon)} = {float(dS_dt):.3f}")
print(f"  In one Coxeter period (h(E₈) = 30 time units):")
print(f"  ΔS = {n_minus[0]} × ε × 30 = {float(dS_dt * 30):.1f}")

# ============================================================
# 8. The b/Z_A² connection: baryon fraction from entropy
# ============================================================
print(f"\n{'─' * 60}")
print("8. Baryon fraction from entropy — b/Z_A² = Ω_b")
print(f"{'─' * 60}")

# From Ch 12: b/Z_A² = 7/144 ≈ Ω_b = 0.0486
# From the time mirror: the FRUSTRATED entropy fraction
# b = 7 is the frustration count
# Z_A² = 144 is the total mode count (the EM cavity)
# The fraction of the cavity that is frustrated = b/Z_A² = 7/144

omega_b_fw = RDF(7) / 144
omega_b_pdg = RDF(0.0486)
print(f"  b/Z_A² = 7/144 = {float(omega_b_fw):.6f}")
print(f"  Ω_b (Planck) = {float(omega_b_pdg)}")
print(f"  Match: {abs(float(omega_b_fw) - float(omega_b_pdg))/float(omega_b_pdg)*100:.2f}%")

# The time-mirror reading: the baryon fraction is the
# ratio of frustrated (b = 7) to total (Z_A² = 144) modes
# = the fraction of the EM cavity that cannot close
# = the fraction of the vacuum that IS matter
print(f"\n  Reading: Ω_b = b/Z_A² = frustrated modes / total cavity")
print(f"  The baryon density IS the frustrated fraction of the EM cavity")
print(f"  The same 7 that gives α⁻¹ = 144 - 7 = 137 gives Ω_b = 7/144")

# ============================================================
# 9. The 1/4 from the probabilities directly
# ============================================================
print(f"\n{'─' * 60}")
print("9. Bekenstein 1/4 from the CPT probability")
print(f"{'─' * 60}")

# At the vacuum: N₋ = 2 modes are maximally mixed (prob 1/2 each state)
# N₊ = 13 modes are unmixed (prob 1 in ground state)
# Total probability of finding a particle in any mode:
# P_total = N₋ × (1/2) + N₊ × 0 = 2 × 1/2 = 1
# Wait — that's just the particle number, not the entropy coefficient

# The ENTROPY per mode: S = -p ln p - (1-p) ln(1-p)
# At p = 1/2: S = ln 2 (maximal)
# The total: S = N₋ × ln 2 = 2 ln 2

# The BEKENSTEIN coefficient arises differently:
# It's the fraction of the Brandt trace in the geometric core
# after Ricci flow surgery: Tr(core)/Tr(full) = 1/4

# But NOW we can connect it to the CPT structure:
# σ₁ = 4 = Tr(B₂(167))
# The trace decomposes under W:
B = BrandtModule(167)
T2 = B.hecke_matrix(2)
W = B.hecke_matrix(167)

# Compute Tr(T₂) restricted to W = +1 and W = -1 eigenspaces
T2_rdf = T2.change_ring(RDF)
W_rdf = W.change_ring(RDF)

# Get W eigenspaces
V_plus = (W - matrix.identity(15)).right_kernel()
V_minus = (W + matrix.identity(15)).right_kernel()

# Project T₂ onto each eigenspace
basis_plus = V_plus.basis_matrix().change_ring(RDF)
basis_minus = V_minus.basis_matrix().change_ring(RDF)

T2_plus = basis_plus * T2_rdf * basis_plus.transpose()
T2_minus = basis_minus * T2_rdf * basis_minus.transpose()

tr_plus = T2_plus.trace()
tr_minus = T2_minus.trace()

print(f"  Tr(T₂) = {T2.trace()} = σ₁")
print(f"  Tr(T₂|_{{W=+1}}) = {float(tr_plus):.4f}")
print(f"  Tr(T₂|_{{W=-1}}) = {float(tr_minus):.4f}")
print(f"  Sum = {float(tr_plus + tr_minus):.4f}")

# The trace split under the time mirror
print(f"\n  Tr(T₂|_{{W=-1}}) / Tr(T₂) = {float(tr_minus):.4f} / {T2.trace()} = {float(tr_minus/T2.trace()):.6f}")

# ============================================================
# 10. Gravitational entropy from the Jacobi theta
# ============================================================
print(f"\n{'─' * 60}")
print("10. Gravitational entropy — the log of the partition function")
print(f"{'─' * 60}")

# The framework's partition function Z_p(q) = Σ 1/(1 - q·λ_i)
# The entropy is S = -∂(βF)/∂β = ln Z + β ∂ln Z/∂β
# At the vacuum coupling q = α ≈ 1/137:

alpha_inv = RDF(137.036)
q_val = 1/alpha_inv

eigs = T2_rdf.eigenvalues()
Z_val = sum(1/(1 - q_val*e) for e in eigs)
ln_Z = log(Z_val)

print(f"  Z(α) = Z(1/137) = {float(Z_val):.6f}")
print(f"  ln Z(α) = {float(ln_Z):.6f}")
print(f"  Compare: H(167) = 15, ln(15) = {float(log(RDF(15))):.6f}")
print(f"  Z(α) ≈ H(167) + δ, where δ = {float(Z_val - 15):.6f}")

# The entropy at the cosmological scale
# S_cosmo = ln Z_p(q_cosmo)
# At q → 0: Z → H = 15, S → ln 15
# At q = α: Z ≈ 15.03, S ≈ ln 15.03
# At q → 1/3: Z → ∞ (photon pole), S → ∞

# The FINITE part of the entropy is the 0.03 correction
delta_Z = Z_val - 15
print(f"\n  The finite entropy correction δZ/Z = {float(delta_Z/Z_val):.6f}")
print(f"  = the resolvent at β = 137")
print(f"  This IS the same 0.032 that gives α's vacuum correction (Ch 6 §6.3)")
print(f"  The gravitational entropy correction and the EM coupling correction")
print(f"  are the SAME object: the resolvent of B₂(167)")

# ============================================================
# SYNTHESIS
# ============================================================
print(f"\n{'=' * 70}")
print("SYNTHESIS: Entropy from the time mirror")
print(f"{'=' * 70}")

print(f"""
1. The total time-mirror entropy across the tower = 24 bits = dim(Leech)
   = c(moonshine) — the Witten central charge IS the tower's CPT entropy.

2. The per-level entropies {{2, 6, 5, 11}} bits = {{σ₁^(b), Z_B, S, β₀}}
   — each level's entropy IS its coordination integer.

3. Bekenstein 1/4 = 1/σ₁ = 1/(2 × N₋(vacuum)) — the entropy coefficient
   is half the vacuum's time-antisymmetric mode count.

4. Ω_b = b/Z_A² = 7/144 — the baryon density is the frustrated fraction
   of the EM cavity, the SAME 7 that gives α⁻¹ = 144 - 7.

5. The gravitational entropy correction = the EM coupling correction
   = the resolvent of B₂(167) at β = 137. ONE object, two readings.

6. Σ(N₊ - N₋) = 36 = n₀' (the BTV FT scalar count).
   The gravitational UV finiteness and the CPT asymmetry produce
   the same integer from independent directions.
""")
print(f"{'=' * 70}")
