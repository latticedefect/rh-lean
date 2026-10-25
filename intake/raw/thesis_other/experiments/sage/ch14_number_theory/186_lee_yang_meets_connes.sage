#!/usr/bin/env sage
"""
Receipt 186: LEE-YANG CIRCLE ↔ SLEPIAN TRANSITION

Does the Lee-Yang zero-free boundary |q| = 1/√2 correspond to the
Slepian transition point where the margin hits zero (λ² ≈ 4.5)?

The correspondence: at S = {∞, 2}, the Connes compression evaluates
the partition function at q = -2^{-s}. At s = 1/2: |q| = 1/√2.
The Slepian transition at λ² ≈ 4.5 has c = 2ℓ·Ω/(2π) ≈ KTRIG.

TESTS:
  A. At each λ² from 036, compute the effective |q| and check if
     the margin zero coincides with |q| hitting the Lee-Yang circle.
  B. The Slepian bandwidth-time product c at the transition point.
  C. The Connes prolate eigenvalue μ = concentration of the bi-cutoff
     subspace — does it match the margin trajectory?
  D. Tabulate margin vs |q| side by side.
"""

import math, json, os

if __name__ == '__main__':

    print("=" * 74)
    print("RECEIPT 186 — LEE-YANG CIRCLE ↔ SLEPIAN TRANSITION")
    print("=" * 74)

    # 036's margin data (from the extended run)
    data_036 = [
        (1.5,  1.2908e-01),
        (2.0,  4.3398e-03),
        (2.25, 6.7894e-04),
        (2.5,  9.5475e-05),
        (2.75, 9.6354e-06),
        (3.0,  1.0206e-06),
        (3.5,  1.2472e-08),
        (4.0,  1.2359e-10),
        (4.5, -1.2970e-12),  # noise
        (5.0, -4.5337e-10),
        (6.0, -2.7536e-12),
        (8.0, -5.4284e-12),
    ]

    # === A. THE MAPPING: λ² → effective |q| ===
    print("\n=== A. λ² → EFFECTIVE |q| IN THE CONNES FRAMEWORK ===\n")

    # At S = {∞, 2}: the window parameter Λ = √λ², so ℓ = log Λ = log √λ².
    # The Connes compression evaluates the partition function at each
    # prime p in S. At p = 2: the Liouville factor is (1+2^{-s})^{-1}.
    # The spectral parameter s relates to λ through the window:
    # the bi-cutoff space B_Λ has support |x| ≤ Λ and |x̂| ≤ Λ.
    # The effective s probed at height λ: s = 1/2 + iγ where γ ranges
    # over [0, λ]. The CRITICAL evaluation is at s = 1/2 (γ = 0),
    # giving |q| = 2^{-1/2} = 1/√2 = 0.7071.
    #
    # But the margin doesn't just depend on q at one point — it
    # depends on the INTEGRAL over all γ in the window. The effective
    # |q| for the window of width ℓ:
    #   <|q|> = (1/2ℓ) ∫_0^{2ℓ} 2^{-1/2} dy = 2^{-1/2} (independent of ℓ)
    #
    # So the effective |q| is CONSTANT at 1/√2 for all λ². The Lee-Yang
    # circle is hit at EVERY λ², not at a specific one.
    #
    # The transition at λ² ≈ 4.5 is NOT about |q| changing — it's about
    # the NUMBER OF MODES that fit in the window exceeding the Slepian
    # transition count 2c/π.

    print("  The effective |q| at S={∞,2} is 2^{-1/2} = 1/√2 = %.6f" %
          (1/math.sqrt(2)))
    print("  This is CONSTANT — independent of λ².")
    print("  The Lee-Yang circle is hit at EVERY window, not at one specific λ².\n")

    # === B. THE SLEPIAN TRANSITION ===
    print("=== B. SLEPIAN BANDWIDTH-TIME PRODUCT AT EACH λ² ===\n")

    KTRIG = 12  # 036's mode count
    print("  The bandwidth-time product c = 2ℓ × (max freq) / (2π)")
    print("  where ℓ = log √λ² and max freq = KTRIG·π/ℓ.")
    print("  So c = 2ℓ · KTRIG·π/ℓ / (2π) = KTRIG = %d (constant!)\n" % KTRIG)
    print("  The Slepian transition at mode n ≈ 2c/π = 2·%d/π = %.1f\n" %
          (KTRIG, 2*KTRIG/math.pi))
    print("  With NM = 2·KTRIG+1 = %d modes, the transition is at mode ~%.0f.\n" %
          (2*KTRIG+1, 2*KTRIG/math.pi))

    # === C. THE MARGIN vs THE SLEPIAN EIGENVALUE ===
    print("=== C. MARGIN TRAJECTORY vs SLEPIAN PREDICTION ===\n")

    # The Slepian eigenvalue at the transition:
    # μ_n(c) ≈ 1 for n < 2c/π, then plunges as exp(-c'(n-2c/π)²)
    # Our margin decays as exp(-1.9 λ²).
    #
    # The connection: the margin IS a Slepian-type concentration
    # eigenvalue. Its decay rate 1.9 per λ² should relate to the
    # Slepian decay rate per mode.
    #
    # For the standard Slepian: μ_n ≈ exp(-π(n-2c/π)²/(2c)) near the transition.
    # Our decay: margin ≈ exp(-1.9 λ²). If λ² plays the role of (n-n_c)²/(2c):
    # 1.9 λ² = π(n-n_c)²/(2c) → n-n_c = √(2c·1.9λ²/π)

    print("  %6s  %12s  %12s  %12s  %12s" %
          ("λ²", "ℓ=log√λ²", "margin(036)", "exp(-1.9λ²)", "ratio"))
    print("  " + "-" * 58)

    for lam2, margin in data_036:
        ell = math.log(math.sqrt(lam2))
        slepian_pred = math.exp(-1.9 * lam2) if lam2 < 20 else 0
        ratio = margin / slepian_pred if slepian_pred > 1e-30 else float('nan')
        pos = "+" if margin > 0 else "-"
        print("  %6.2f  %12.6f  %12.4e %s  %12.4e  %12.4f" %
              (lam2, ell, abs(margin), pos, slepian_pred, ratio))

    # === D. THE KEY RELATIONSHIP ===
    print("\n=== D. THE MARGIN-SLEPIAN-LEE-YANG TRIANGLE ===\n")

    # At S = {∞, 2}:
    # - Lee-Yang: Z_2(q) has zeros at |q| = 1/√2 (receipt 184: |q|=0.5 exact
    #   zero at p=23's analog; for p=2 the partition function is trivial
    #   since dim B_2(2)=1, but the Liouville factor (1+2^{-s})^{-1} has
    #   a zero at 2^{-s} = -1, i.e. s = iπ/ln2)
    # - Slepian: the prolate eigenvalue plunges at n ≈ 2KTRIG/π ≈ 7.6
    # - Connes: the margin is positive for λ² ≤ 4.0, noise after 4.5

    # The Liouville factor (1+2^{-s})^{-1} vanishes when 2^{-s} = -1.
    # |2^{-s}| = 2^{-σ}. For σ=1/2: |2^{-s}| = 1/√2.
    # 2^{-s} = -1 requires 2^{-σ} = 1 AND 2^{-it}·e^{-iπ} factor = 1
    # i.e. σ = 0 and t = π/ln2 ≈ 4.532

    t_zero = math.pi / math.log(2)
    print("  The Liouville factor (1+2^{-s})^{-1} has a zero at:")
    print("  s = iπ/ln2, i.e. σ=0, t=%.4f" % t_zero)
    print("  |q| at this zero: 2^{-σ} = 2^0 = 1 (on the unit circle)")
    print()
    print("  The MARGIN transition at λ²=4.5 corresponds to ℓ = %.4f" %
          math.log(math.sqrt(4.5)))
    print("  The maximum height probed: 2ℓ = %.4f" % (2*math.log(math.sqrt(4.5))))
    print("  π/ln2 = %.4f" % t_zero)
    print()
    print("  Is 2ℓ(λ²=4.5) ≈ π/ln2?")
    print("  2·log(√4.5) = %.6f" % (2*math.log(math.sqrt(4.5))))
    print("  π/ln2       = %.6f" % t_zero)
    print("  Ratio       = %.6f" % (2*math.log(math.sqrt(4.5)) / t_zero))
    print()

    # At what λ² does 2ℓ = π/ln2?
    # 2·log(√λ²) = π/ln2
    # log(λ²)/2 = π/(2·ln2) — wait, ℓ = log(√λ²) = log(λ²)/2
    # 2ℓ = log(λ²) = π/ln2
    # λ² = e^{π/ln2} = e^{4.532} = ?
    lam2_transition = math.exp(math.pi / math.log(2))
    print("  λ² where 2ℓ = π/ln2: e^{π/ln2} = %.4f" % lam2_transition)
    print()

    # Also check: what λ² gives 2ℓ = γ₁ = 14.134?
    lam2_gamma1 = math.exp(14.134)
    print("  λ² where 2ℓ = γ₁ = 14.134: e^{14.134} = %.1f" % lam2_gamma1)
    print("  (far beyond computational reach)")

    # === E. THE POLE-PLANE SLEPIAN EIGENVALUE ===
    print("\n=== E. WHAT THE MARGIN IS, PRECISELY ===\n")

    print("  The 2×2 Schur complement S = H_pp - H_pc H_cc⁻¹ H_cp")
    print("  where H = normalized A, pp = pole plane, cc = complement.")
    print()
    print("  A = B - T_P - A_arch (the Weil explicit formula matrix).")
    print("  A = Σ_ρ 2·Re(V_ρ V_ρ*) (sum over ζ-zeros, identity-checked).")
    print()
    print("  The Schur complement S is PSD iff A is PSD on the pole plane")
    print("  after projecting out the cuspidal complement. This IS Connes'")
    print("  Δ_Λ restricted to the codimension-2 supplement C ⊕ C(1).")
    print()
    print("  The margin = bottom(S) = the smallest eigenvalue of this 2×2.")
    print("  It approaches 0 as λ² → ∞ because the pole-plane contribution")
    print("  (B = v₀⊗v₁ + v₁⊗v₀) is RANK 2, while the cuspidal complement")
    print("  grows without bound — the pole plane's share of A shrinks.")
    print()
    print("  RH ⟺ this share never goes NEGATIVE ⟺ S ≥ 0 at every λ².")

    print("\nDONE")
