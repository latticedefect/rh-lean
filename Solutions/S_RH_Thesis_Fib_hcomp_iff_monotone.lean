-- GENERATED from intake/raw/plans_2026-10-31/golden_kernel/HcompIff.lean@9f5eb57 (namespace RH.Thesis.Fib) :: RH.Thesis.Fib.hcomp_iff_monotone
-- (intake copy intake/raw/plans_2026-10-31/golden_kernel/HcompIff.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.HcompIff = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_Fib_hcomp_iff_monotone.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: []; bundles: [].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit14.json (gen.py --units unit14).
-- Renaming: references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_Fib_Comb
import Definitions.Def_RH_Thesis_Fib_Moment
import Definitions.Def_RH_Thesis_Golden
import Definitions.Def_RH_Thesis_WeilForm
import Theorems.Thm_RH_Thesis_Fib_poleMoment_dilate
import Theorems.Thm_RH_Thesis_Fib_poleMoment_eq_moment_one
import Theorems.Thm_RH_Thesis_Fib_primeComb_dilate
import Theorems.Thm_RH_Thesis_Fib_primeComb_eq_combAt_one
import Theorems.Thm_RH_Thesis_Golden_archEnergy_dilate
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw

section

/-!

`hcomp_iff_monotone`: the comb comparison `golden_step_of_comb` asks for is exactly `W_x(h) ≤ W_{x^φ}(h(·/φ)) / φ`, monotonicity of
the Weil form under the golden stretch. Monotonicity is false: in kernel form it would need
`(k(τ) − k(τ/φ))/2 ≤ P_{1,x}(τ) − P_{φ,x^φ}(τ)`, which fails at low frequency (`primeCos_zero_le`) and is never eventually
true at high frequency (`RH.Thesis.GoldenNotEventually.kernel_ineq_not_eventually`); windows modulated to a failing
frequency violate it while staying positive at both levels (argued, not formalised here). The step needs a weaker
comparison `W_{x^φ}(h(·/φ)) ≥ c_x · W_x(h)` with `c_x > 0`. LSP-checked at the pin, pure trio. Intake (not built).
-/

open RH.Thesis RH.Thesis.Fib MeasureTheory

namespace RH.Thesis.Fib

theorem _root_.P2MW.S_RH_Thesis_Fib_hcomp_iff_monotone.solution (x : ℝ) (h : ℝ → ℝ) :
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

end
