-- rh-lean's own. Builds on the intake `RH.Plans.DedekindGaussian` (compiled as a module by `../qi_chain/build.sh`).
import Theorems.Thm_RH_Stitch_B2_autocorr_endpoint_zero
import DedekindGaussian

/-!
# The `ℚ(i)` form at level 4 is level 3's form on wider windows

At level 4 the `ℚ(i)` prime weights `Λ(n)(1 + χ₋₄(n))` are `log 2` at `n = 2`, `0` at `n = 3` (inert: `ζ`'s term and the
twisted term cancel), and `log 2` at `n = 4`, where a level-4 window has `A_g(log 4) = 0`. So on level-4 windows the comb is
`(log 2/√2) A_g(log 2)`, as on level-3 windows, and `weilFormK 4 g` is the level-3 expression `QK g`
(`weilFormK_four`, `weilFormK_three_eq`). `PFLevelK 4` is therefore `QK ≥ 0` on pole-free windows supported in
`[−log 2, log 2]` (`pfLevelK_four_iff`).
-/

set_option autoImplicit false
noncomputable section

namespace RH.QiLevelFour

open RH.Thesis MeasureTheory RH.Plans.DedekindGaussian
open scoped ArithmeticFunction

/-- `χ₋₄(4) = 0`. -/
theorem chi4_four : chi4 4 = 0 := by
  unfold chi4; rw [ZMod.χ₄_nat_eq_if_mod_four]; norm_num

/-- The level-3 expression of the `ℚ(i)` form:
`2 M₀² + (1/π)(∫₀^∞ ĝ² k + ∫₀^∞ ĝ² k_χ) − 2 (log 2/√2) A_g(log 2)`. -/
def QK (g : ℝ → ℝ) : ℝ :=
  2 * poleMoment g ^ 2
    + (1 / Real.pi) * ((∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ)
      + ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernelChi τ)
    - 2 * (Real.log 2 / Real.sqrt 2 * autocorr g (Real.log 2))

/-- On a level-4 window the `ℚ(i)` comb is `(log 2/√2) A_g(log 2)`: the prime 3 cancels (inert), the prime power 4 sits at
the window edge. Proof path: level 4 adds no prime to the `ℚ(i)` form. -/
theorem primeCombK_four {g : ℝ → ℝ} (hg : IsWindow 4 g) :
    primeComb 4 g + primeCombChi 4 g = Real.log 2 / Real.sqrt 2 * autocorr g (Real.log 2) := by
  rw [primeComb_add_primeCombChi]
  have h4 : ⌊(4 : ℝ)⌋₊ = 4 := by norm_num
  rw [h4, show Finset.Icc 1 4 = {1, 2, 3, 4} by rfl]
  have hedge : autocorr g (Real.log ((4 : ℕ) : ℝ)) = 0 := by
    have := RH.Stitch.B2.autocorr_endpoint_zero (y := 4) (by norm_num) hg
    simpa using this
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, hedge, chi4_two, chi4_three,
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
  simp [ArithmeticFunction.vonMangoldt_apply_one]

/-- On a level-3 window the `ℚ(i)` comb is `(log 2/√2) A_g(log 2)` too. -/
theorem primeCombK_three {g : ℝ → ℝ} (hg : IsWindow 3 g) :
    primeComb 3 g + primeCombChi 3 g = Real.log 2 / Real.sqrt 2 * autocorr g (Real.log 2) := by
  rw [primeCombChi_three g hg, add_zero]
  unfold primeComb
  have h3 : ⌊(3 : ℝ)⌋₊ = 3 := by norm_num
  rw [h3, show Finset.Icc 1 3 = {1, 2, 3} by rfl]
  have hedge : autocorr g (Real.log ((3 : ℕ) : ℝ)) = 0 := by
    have := RH.Stitch.B2.autocorr_endpoint_zero (y := 3) (by norm_num) hg
    simpa using this
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, hedge,
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
  simp [ArithmeticFunction.vonMangoldt_apply_one]

/-- `weilFormK x g = QK g` whenever the `ℚ(i)` comb at `x` is `(log 2/√2) A_g(log 2)`. -/
theorem weilFormK_eq_QK {x : ℝ} {g : ℝ → ℝ}
    (h : primeComb x g + primeCombChi x g = Real.log 2 / Real.sqrt 2 * autocorr g (Real.log 2)) :
    weilFormK x g = QK g := by
  unfold weilFormK weilFormChi weilForm QK
  linear_combination (-2 : ℝ) * h

/-- **Level 4.** On a level-4 window, `weilFormK 4 g = QK g`. Proof path: the target of a level-4 certificate. -/
theorem weilFormK_four {g : ℝ → ℝ} (hg : IsWindow 4 g) : weilFormK 4 g = QK g :=
  weilFormK_eq_QK (primeCombK_four hg)

/-- On a level-3 window, `weilFormK 3 g = QK g`: the same expression. -/
theorem weilFormK_three_eq {g : ℝ → ℝ} (hg : IsWindow 3 g) : weilFormK 3 g = QK g :=
  weilFormK_eq_QK (primeCombK_three hg)

/-- **`PFLevelK 4` is `QK ≥ 0` on pole-free level-4 windows**, those supported in `[−log 2, log 2]`. Proof path: the
statement a level-4 certificate proves. -/
theorem pfLevelK_four_iff :
    PFLevelK 4 ↔ ∀ g : ℝ → ℝ, IsWindow 4 g → poleMoment g = 0 → 0 ≤ QK g := by
  constructor
  · intro h g hg hM
    rw [← weilFormK_four hg]
    exact h g hg hM
  · intro h g hg hM
    rw [weilFormK_four hg]
    exact h g hg hM

end RH.QiLevelFour

#print axioms RH.QiLevelFour.chi4_four
#print axioms RH.QiLevelFour.primeCombK_four
#print axioms RH.QiLevelFour.primeCombK_three
#print axioms RH.QiLevelFour.weilFormK_eq_QK
#print axioms RH.QiLevelFour.weilFormK_four
#print axioms RH.QiLevelFour.weilFormK_three_eq
#print axioms RH.QiLevelFour.pfLevelK_four_iff
