import Definitions.Def_RH_Thesis_WeilForm
import Definitions.Def_RH_Thesis_Fib_Moment
import Definitions.Def_RH_Thesis_Fib_Comb
import Theorems.Thm_RH_Thesis_Golden_archEnergy_dilate
import Theorems.Thm_RH_Thesis_Fib_primeComb_dilate
import Theorems.Thm_RH_Thesis_Fib_poleMoment_dilate
import Theorems.Thm_RH_Thesis_Fib_primeComb_eq_combAt_one
import Theorems.Thm_RH_Thesis_Fib_poleMoment_eq_moment_one
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# `hcomp` is monotonicity, and monotonicity is false (2026-10-31; Tom's plan)

`hcomp_iff_monotone`: the comb comparison `golden_step_of_comb` asks for is exactly `W_x(h) ≤ W_{x^φ}(h(·/φ)) / φ`, monotonicity of
the Weil form under the golden stretch. Monotonicity is false: in kernel form it would need
`(k(τ) − k(τ/φ))/2 ≤ P_{1,x}(τ) − P_{φ,x^φ}(τ)`, which fails at low frequency (`primeCos_zero_le`) and is never eventually
true at high frequency (`RH.Thesis.GoldenNotEventually.kernel_ineq_not_eventually`); windows modulated to a failing
frequency violate it while staying positive at both levels (argued, not formalised here). The step needs a weaker
comparison `W_{x^φ}(h(·/φ)) ≥ c_x · W_x(h)` with `c_x > 0`. LSP-checked at the pin, pure trio. Intake (not built).
-/

open RH.Thesis RH.Thesis.Fib MeasureTheory

namespace RH.Thesis.Fib

theorem hcomp_iff_monotone (x : ℝ) (h : ℝ → ℝ) :
    (moment 1 h ^ 2 - Real.goldenRatio * moment Real.goldenRatio h ^ 2
        + (1 / (2 * Real.pi)) * ((∫ u in Set.Ioi (0 : ℝ), cosTransform h u ^ 2 * archKernel u)
          - ∫ u in Set.Ioi (0 : ℝ), cosTransform h u ^ 2 * archKernel (u / Real.goldenRatio))
        ≤ combAt 1 x h - combAt Real.goldenRatio (x ^ Real.goldenRatio) h)
      ↔ weilForm x h ≤ weilForm (x ^ Real.goldenRatio) (fun w => h (w / Real.goldenRatio)) / Real.goldenRatio := by
  have hφ := Real.goldenRatio_pos
  have hpi := Real.pi_pos
  have hE := RH.Thesis.Golden.archEnergy_dilate h hφ
  unfold RH.Thesis.Golden.archEnergy at hE
  unfold weilForm
  rw [poleMoment_dilate h hφ, primeComb_dilate h hφ, hE, poleMoment_eq_moment_one, primeComb_eq_combAt_one,
    le_div_iff₀ hφ]
  set A := ∫ u in Set.Ioi (0 : ℝ), cosTransform h u ^ 2 * archKernel u
  set B := ∫ u in Set.Ioi (0 : ℝ), cosTransform h u ^ 2 * archKernel (u / Real.goldenRatio)
  have e1 : (1 / (2 * Real.pi)) * (A - B) = ((1 / Real.pi) * A - (1 / Real.pi) * B) / 2 := by field_simp
  rw [e1]
  have h2 : 0 < 2 * Real.goldenRatio := by linarith
  constructor
  · intro hc; nlinarith [mul_le_mul_of_nonneg_left hc h2.le]
  · intro hc
    by_contra hn
    push_neg at hn
    nlinarith [mul_lt_mul_of_pos_left hn h2]

end RH.Thesis.Fib
