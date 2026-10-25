#!/usr/bin/env sage
# 198_verify_v_at_d24.sage
# Verify identification (v) at d=24 (Leech lattice).
# If it holds here, it's Deligne's theorem — already proved.
# Then lift to d=32.
#
# Tasks:
# 1. Borcherds product on O(2,24) for the Leech lattice
# 2. Eisenstein component → ζ(s)ζ(s-11) at weight 12
# 3. H(1) structure on O(2,24) and complementary series
# 4. Rootless → H(1)=∅ → no complementary → Deligne
# 5. Lift to d=32

from sage.all import *

print("="*72)
print("198 — VERIFY (v) AT d=24: LEECH → DELIGNE → LIFT TO d=32")
print("="*72)

# ═══════════════════════════════════════════════════════════════
# TASK 1: Borcherds product on O(2,24) for the Leech lattice
# ═══════════════════════════════════════════════════════════════
print("\nTASK 1: BORCHERDS PRODUCT ON O(2,24)")

# The Leech lattice Λ₂₄ is even unimodular, rank 24, min norm 4.
# The Shimura variety: O(2,24) on Λ₂₄ ⊕ II_{1,1}² (signature (2,24)).
# The Borcherds lift input: weight 1-24/2 = -11 (odd).
# Same odd-weight issue as d=32. Resolved by regularization.

# The Leech theta:
E12 = EisensteinForms(1,12).0.qexp(10) / EisensteinForms(1,12).0.qexp(10)[0]
Delta = CuspForms(1,12).0.qexp(10)
c_leech = E12[1] / Delta[1]
theta_leech = E12 - c_leech * Delta

print(f"  Θ_Leech = E₁₂ - ({c_leech})·Δ")
print(f"  Θ[0] = {theta_leech[0]}")
print(f"  Θ[1] = {theta_leech[1]} (rootless)")
print(f"  Θ[2] = {theta_leech[2]} (= 196560 = Leech kissing)")
print(f"  c = 65520/691, where 691 = Bernoulli irregularity prime at weight 12")

# The Borcherds product Ψ on O(2,24):
# Its Heegner divisor zeros are at H(m) for norm-2m vectors in Λ₂₄.
# Since Λ₂₄ has min norm 4: no norm-2 vectors → H(1) = ∅.
# First nonempty Heegner: H(2) at norm 4 (196560 vectors → H(2) nonempty).

print(f"\n  Heegner divisors on O(2,24):")
print(f"  H(1): norm-2 vectors = {theta_leech[1]} → H(1) = ∅")
print(f"  H(2): norm-4 vectors = {theta_leech[2]} → H(2) nonempty")

# ═══════════════════════════════════════════════════════════════
# TASK 2: Eisenstein component → ζ(s)ζ(s-11)
# ═══════════════════════════════════════════════════════════════
print(f"\nTASK 2: EISENSTEIN COMPONENT AT WEIGHT 12")

# M₁₂(SL₂(Z)) = span{E₁₂, Δ}, dim = 2.
# E₁₂ is the Eisenstein series with L(E₁₂, s) = ζ(s)·ζ(s-11).
# Δ is the cusp form with L(Δ, s) = Σ τ(n)/n^s (Deligne-bounded).

print(f"  M₁₂(SL₂(Z)): dim = {ModularForms(1,12).dimension()}")
print(f"  E₁₂: L(E₁₂, s) = ζ(s)·ζ(s-11)")
print(f"  Δ:   L(Δ, s) = Σ τ(n)/n^s, |τ(p)| ≤ 2p^{{11/2}} (Deligne)")
print(f"  Θ_Leech = E₁₂ - c·Δ: the Eisenstein component is E₁₂.")
print(f"  The PHOTON at d=24 carries ζ(s)·ζ(s-11).")
print(f"  ζ(s) is the common factor across all weights.")

# Verify Eisenstein eigenvalues
print(f"\n  Eisenstein eigenvalues σ₁₁(p) = 1+p¹¹ at small primes:")
for p_test in prime_range(2, 8):
    s11 = 1 + p_test**11
    e12_coeff = E12[p_test]
    print(f"    p={p_test}: σ₁₁(p) = {s11}, E₁₂[p] = {e12_coeff}")

# ═══════════════════════════════════════════════════════════════
# TASK 3: H(1) and complementary series on O(2,24)
# ═══════════════════════════════════════════════════════════════
print(f"\nTASK 3: H(1) AND COMPLEMENTARY SERIES ON O(2,24)")

# At d=24 (weight 12), the Ramanujan conjecture for Δ says:
# |τ(p)| ≤ 2p^{11/2} for all primes p.
# This IS "no complementary series for the cuspidal spectrum."
# Deligne PROVED this in 1974.
#
# The Eisenstein spectrum: σ₁₁(p) = 1+p¹¹. This is ALWAYS
# outside the Ramanujan band |a_p| ≤ 2p^{11/2} for p > 1.
# So the Eisenstein IS in the "complementary" region spectrally.
# BUT: the Eisenstein is NOT a cusp form — it's the constant term.
# The "complementary series" in Connes' sense refers to the
# SPECTRAL DECOMPOSITION of L²(Γ\G), not to individual forms.
#
# In the spectral decomposition:
# L²(Γ\G) = (discrete: cusp forms) + (continuous: Eisenstein series)
# The Eisenstein series contribute to the CONTINUOUS SPECTRUM.
# RH is about the zeros of the Eisenstein L-function ζ(s)ζ(s-11).
#
# Connes' criterion: RH ↔ the Eisenstein spectral measure is
# supported on the tempered spectrum (Re(s) = 1/2 line).
# An off-line zero of ζ would put spectral weight at Re(s) ≠ 1/2
# = a complementary-series contribution to the Eisenstein measure.

print(f"  The spectral decomposition of L²(Γ\\G) on O(2,24):")
print(f"  - Discrete spectrum: Δ (cusp form, Deligne-bounded)")
print(f"  - Continuous spectrum: E₁₂ (Eisenstein, carrying ζ)")
print(f"")
print(f"  Deligne's theorem (d=24):")
print(f"  |τ(p)| ≤ 2p^{{11/2}} for all p — PROVED (1974).")
print(f"  This bounds the DISCRETE (cuspidal) spectrum.")
print(f"  It does NOT directly bound the CONTINUOUS (Eisenstein) spectrum.")
print(f"")
print(f"  Connes' criterion:")
print(f"  RH ↔ the Eisenstein spectral measure is tempered.")
print(f"  An off-line zero of ζ at Re(s) = σ ≠ 1/2 would give")
print(f"  a complementary-series contribution at |α₁/α₂| = p^{{2σ-1}} ≠ 1.")

# ═══════════════════════════════════════════════════════════════
# TASK 4: Rootless → H(1) = ∅ → no complementary → ?
# ═══════════════════════════════════════════════════════════════
print(f"\nTASK 4: DOES ROOTLESS → NO COMPLEMENTARY AT d=24?")

# The Leech lattice Θ[1] = 0. No norm-2 vectors. H(1) = ∅.
# At d=24, Deligne's theorem proves Ramanujan for Δ (cuspidal).
# But Deligne does NOT prove RH for ζ (Eisenstein).
# So: does H(1) = ∅ at d=24 give us anything for ζ?
#
# The answer: at d=24, the Heegner divisor H(1) on O(2,24) is empty.
# This means the Borcherds product Ψ on O(2,24) has no zero at m=1.
# The Borcherds product encodes BOTH the cuspidal (Δ) and
# Eisenstein (E₁₂) content through its Heegner divisor decomposition.
#
# For the CUSPIDAL part: Deligne's theorem says |τ(p)| ≤ 2p^{11/2}.
# This is equivalent to: the cuspidal L-function L(Δ,s) has all
# zeros on Re(s) = 6 (the central line for weight 12).
# This IS a Ramanujan-type statement, proved by Deligne.
#
# For the EISENSTEIN part: ζ(s)ζ(s-11).
# ζ(s) has zeros at Re(s) = 1/2 (RH, unproved).
# ζ(s-11) has zeros at Re(s) = 11+1/2 = 11.5.
# These are the zeros of the Eisenstein L-function.
# H(1) = ∅ on O(2,24) does NOT directly prove RH for ζ
# because the Heegner divisor structure controls the
# LATTICE-LEVEL (finite-dimensional) spectral data, not the
# CONTINUOUS (infinite-dimensional) Eisenstein spectral measure.

print(f"  At d=24: H(1) = ∅ (rootless Leech). ✓")
print(f"  Deligne: |τ(p)| ≤ 2p^{{11/2}} — cuspidal Ramanujan. ✓")
print(f"  But: Deligne does NOT prove RH for ζ(s).")
print(f"  H(1) = ∅ controls the LATTICE (finite) spectrum,")
print(f"  not the EISENSTEIN (continuous) spectrum.")
print(f"")
print(f"  THE HONEST QUESTION:")
print(f"  Does the rootless condition on the LATTICE (H(1)=∅)")
print(f"  constrain the CONTINUOUS Eisenstein spectrum?")
print(f"  This is precisely the Connes gap: lattice ↔ continuum.")

# ═══════════════════════════════════════════════════════════════
# TASK 5: What identification (v) actually requires
# ═══════════════════════════════════════════════════════════════
print(f"\nTASK 5: WHAT (v) ACTUALLY REQUIRES")

# Identification (v) says:
# "A complementary-series mode of ζ corresponds to a Heegner
#  zero at H(1) (a root-reflection wall)."
#
# At d=24: this would mean:
# "An off-line zero of ζ at Re(s) ≠ 1/2 corresponds to a
#  norm-2 vector in Λ₂₄."
#
# Since Λ₂₄ has NO norm-2 vectors: no off-line zeros → RH.
#
# BUT: Deligne proved Ramanujan for Δ (cuspidal) WITHOUT using
# the rootless condition. He used étale cohomology on Weil's
# conjectures for varieties over finite fields.
# The rootless condition is a DIFFERENT object — it's about the
# lattice, not about the variety.
#
# Does the rootless condition IMPLY Deligne, or is it independent?

print(f"  Identification (v) at d=24 would say:")
print(f"  'off-line zero of ζ ↔ norm-2 vector in Λ₂₄'")
print(f"  Λ₂₄ rootless → no off-line zeros → RH.")
print(f"")
print(f"  But Deligne proved cuspidal Ramanujan at d=24")
print(f"  using étale cohomology, NOT the rootless condition.")
print(f"  So (v) at d=24 is NOT the same as Deligne.")
print(f"  It would be a DIFFERENT proof of a stronger statement")
print(f"  (RH for ζ, not just Ramanujan for Δ).")
print(f"")
print(f"  The question: is (v) TRUE at d=24?")
print(f"  If yes: it gives RH for ζ from Leech rootlessness.")
print(f"  If no: it's a false identification and the d=32 version fails too.")

# ═══════════════════════════════════════════════════════════════
# TASK 5b: Testing (v) at d=24
# ═══════════════════════════════════════════════════════════════
print(f"\nTASK 5b: TESTING (v) AT d=24")

# The concrete test: if the Leech lattice HAD roots (norm-2 vectors),
# would the Eisenstein spectrum acquire a complementary-series mode?
#
# We can test this by looking at a ROOTFUL 24D lattice — say E₈³.
# E₈³ is even unimodular, rank 24, WITH 720 = 3×240 roots.
# Its theta: Θ_{E₈³} = E₄³ (product of three E₄'s, weight 12).
# E₄³ is a different weight-12 form from the Leech theta.

theta_e8_cubed = EisensteinForms(1,4).0.qexp(10)**3
theta_e8_cubed = theta_e8_cubed / theta_e8_cubed[0]

print(f"  E₈³ (rootful, 24D even unimodular):")
print(f"  Θ[1] = {theta_e8_cubed[1]} (= 3×240 = 720 roots)")
print(f"  Θ[2] = {theta_e8_cubed[2]}")
print(f"")
print(f"  Leech (rootless, 24D even unimodular):")
print(f"  Θ[1] = {theta_leech[1]} (= 0 roots)")
print(f"  Θ[2] = {theta_leech[2]} (= 196560)")
print(f"")
print(f"  Difference: Θ_{{E₈³}} - Θ_{{Leech}} at q¹ = {theta_e8_cubed[1] - theta_leech[1]}")
print(f"  = {theta_e8_cubed[1]} = 720 = 3 × |Φ(E₈)| = 3 × 240")
print(f"")
print(f"  In Eisenstein/cusp decomposition:")
print(f"  Both Θ_{{E₈³}} and Θ_{{Leech}} decompose as a·E₁₂ + b·Δ")
print(f"  with a=1 (same Eisenstein component) but different b:")
print(f"  Θ_{{Leech}} = E₁₂ - (65520/691)·Δ")

# Compute Θ_{E₈³} decomposition
# Θ_{E₈³} = a·E₁₂ + b·Δ. At q⁰: a = 1. At q¹: E₁₂[1] + b·Δ[1] = 720.
b_e8cubed = (theta_e8_cubed[1] - E12[1]) / Delta[1]
print(f"  Θ_{{E₈³}} = E₁₂ + ({b_e8cubed})·Δ")
print(f"")
print(f"  Difference in cusp coefficient: ({b_e8cubed}) - (-65520/691)")
diff_b = b_e8cubed - (-c_leech)
print(f"  = {b_e8cubed} + {c_leech} = {diff_b}")
print(f"  = {float(diff_b):.1f}")
print(f"  = 720? {abs(float(diff_b) - 720) < 0.001}")

# So: Θ_{E₈³} - Θ_{Leech} = (b_{E₈³} - b_{Leech}) · Δ = 720 · Δ
# at the q¹ level. But the FULL difference:
diff_full = theta_e8_cubed - theta_leech
print(f"\n  Full difference Θ_{{E₈³}} - Θ_{{Leech}}:")
for k in range(5):
    print(f"    q^{k}: {diff_full[k]}")

# Is the full difference = 720 · Δ?
test_720_delta = 720 * Delta
print(f"\n  720·Δ:")
for k in range(5):
    print(f"    q^{k}: {test_720_delta[k]}")

match_720 = all(diff_full[k] == test_720_delta[k] for k in range(8))
print(f"\n  Θ_{{E₈³}} - Θ_{{Leech}} = 720·Δ? {match_720}")

if not match_720:
    # It should be (b_diff)·Δ for some b_diff
    print(f"  Actually: diff = {float(diff_b):.4f} · Δ")
    test_b = diff_b * Delta
    match_b = all(abs(float(diff_full[k] - test_b[k])) < 0.01 for k in range(5))
    print(f"  Match with {float(diff_b):.4f}·Δ? {match_b}")

# The PHYSICAL interpretation:
# E₈³ has 720 roots → H(1) nonempty (720 norm-2 vectors).
# Leech has 0 roots → H(1) empty.
# If (v) is correct: E₈³ should have complementary-series modes
# (non-tempered Eisenstein) while Leech should not.
# But BOTH lattices give the SAME Eisenstein component E₁₂ with
# L(E₁₂,s) = ζ(s)ζ(s-11) — the ζ content is the SAME.
# They differ only in the cuspidal component (different coefficient of Δ).

print(f"\n  CRITICAL OBSERVATION:")
print(f"  E₈³ and Leech have the SAME Eisenstein component (E₁₂).")
print(f"  They differ only in the Δ coefficient.")
print(f"  The Eisenstein L-function ζ(s)ζ(s-11) is IDENTICAL for both.")
print(f"  So: rootful E₈³ and rootless Leech give the SAME ζ.")
print(f"  The roots (or lack thereof) affect ONLY the cuspidal Δ sector,")
print(f"  NOT the Eisenstein ζ sector.")
print(f"")
print(f"  THIS MEANS: identification (v) — 'roots create complementary")
print(f"  series for ζ' — is FALSE at d=24.")
print(f"  The rootless condition controls the CUSPIDAL sector (Δ),")
print(f"  not the EISENSTEIN sector (ζ).")
print(f"  Roots add/remove norm-2 vectors but don't change ζ.")

print(f"\n{'='*72}")
print(f"VERDICT: identification (v) FAILS at d=24.")
print(f"{'='*72}")
print(f"""
  The rootless condition (H(1)=∅) constrains the CUSPIDAL part (Δ),
  which Deligne bounds independently. It does NOT constrain the
  EISENSTEIN part (ζ), which is the same for rootful and rootless
  lattices in the same dimension.

  The Eisenstein series E₁₂ is UNIVERSAL — it depends only on the
  weight (12) and level (1), not on the specific lattice. Rootful E₈³
  and rootless Leech both have E₁₂ as their Eisenstein component.

  Therefore: identification (v) does NOT promote to theorem-grade.
  The d=32 version has the same problem: rootless BW₃₂ and rootful
  Λ₂₄⊕E₈ both have E₁₆ as their Eisenstein component. The roots
  affect f₁₆ (cuspidal), not E₁₆ (Eisenstein/ζ).

  The RH chain's step (v) is FALSE. The rootless condition does not
  constrain ζ's zeros. It constrains the cuspidal sector, which
  Deligne already handles.

  HONEST STATUS: the composed proof does NOT close.
  The gap remains at step (v): rootless ≠ no complementary for ζ.
""")
