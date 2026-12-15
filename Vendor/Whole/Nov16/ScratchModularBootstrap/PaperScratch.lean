-- MOVED from intake/raw/plans_2026-11-16/modular_bootstrap/scratch/PaperScratch.lean@3844aae6e (whole file, raw; scratch-only result).
import Mathlib

/-!
Quick test, 2026-11-18 (not a receipt, no door): three statements of hexagon:2611.00174v1 that the notes of
2026-11-16 (§5) list as not converted. Run: `lake env lean intake/raw/plans_2026-11-16/modular_bootstrap/scratch/PaperScratch.lean`.
-/

open Complex MeasureTheory Set
open scoped Real

namespace RH.Bootstrap.PaperScratch

/-- Appendix A, (A.3)(i), without the Gamma factor: the crossing relation `F β = -β⁻¹ F(1/β)` makes the
Mellin transform odd under `s ↦ 1 - s`. -/
theorem mellin_reflect_of_crossing (F : ℝ → ℂ)
    (h : ∀ β : ℝ, 0 < β → F β = -((β : ℂ)⁻¹ * F β⁻¹)) (s : ℂ) :
    mellin F (1 - s) = - mellin F s := by
  have h1 : mellin F s = mellin (fun t : ℝ => -((t : ℂ) ^ (-1 : ℂ) • F t⁻¹)) s := by
    unfold mellin
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht' : (0 : ℝ) < t := ht
    simp only [cpow_neg_one, smul_eq_mul]
    rw [h t ht']
  have h2 : mellin (fun t : ℝ => -((t : ℂ) ^ (-1 : ℂ) • F t⁻¹)) s
      = - mellin (fun t : ℝ => (t : ℂ) ^ (-1 : ℂ) • F t⁻¹) s := by
    simp only [mellin, smul_neg, integral_neg]
  have h3 : -(s + -1) = 1 - s := by ring
  rw [h1, h2, mellin_cpow_smul, mellin_comp_inv, h3, neg_neg]

/-- Section 7.1, (7.1), cross-multiplied: the strip's Blaschke factor
`tanh(π(b-ζ)/2) tanh(π(b+ζ)/2) = (cosh πb - cosh πζ)/(cosh πb + cosh πζ)`. -/
theorem strip_blaschke (b ζ : ℂ) :
    sinh (π * (b - ζ) / 2) * sinh (π * (b + ζ) / 2) * (cosh (π * b) + cosh (π * ζ))
      = cosh (π * (b - ζ) / 2) * cosh (π * (b + ζ) / 2) * (cosh (π * b) - cosh (π * ζ)) := by
  have hb : (π : ℂ) * b = π * (b - ζ) / 2 + π * (b + ζ) / 2 := by ring
  have hz : (π : ℂ) * ζ = π * (b + ζ) / 2 - π * (b - ζ) / 2 := by ring
  rw [hb, hz, cosh_add, cosh_sub]
  ring

/-- Section 7.1, (T3): at the vacuum point `b = i/2` the numerator and denominator of the factor are
opposite, so the factor is `-1` there for every `ζ`. -/
theorem strip_blaschke_vacuum (ζ : ℂ) :
    cosh (π * (I / 2)) - cosh (π * ζ) = -(cosh (π * (I / 2)) + cosh (π * ζ)) := by
  have h0 : cosh ((π : ℂ) * (I / 2)) = 0 := by
    have : (π : ℂ) * (I / 2) = ((π / 2 : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, cosh_mul_I, ← ofReal_cos, Real.cos_pi_div_two, ofReal_zero]
  rw [h0]; ring

end RH.Bootstrap.PaperScratch

#print axioms RH.Bootstrap.PaperScratch.mellin_reflect_of_crossing
#print axioms RH.Bootstrap.PaperScratch.strip_blaschke
#print axioms RH.Bootstrap.PaperScratch.strip_blaschke_vacuum
