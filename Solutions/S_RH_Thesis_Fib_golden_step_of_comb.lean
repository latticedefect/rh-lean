-- GENERATED from intake/raw/plans_2026-10-31/golden_ladder/GoldenLadder.lean@f404361 (namespace RH.Thesis.Fib) :: RH.Thesis.Fib.golden_step_of_comb
-- (intake copy intake/raw/plans_2026-10-31/golden_ladder/GoldenLadder.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.GoldenLadder = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_Fib_golden_step_of_comb.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: ['RH_Thesis_Fib_poleMoment_dilate', 'RH_Thesis_Fib_poleMoment_eq_moment_one', 'RH_Thesis_Fib_primeComb_dilate', 'RH_Thesis_Fib_primeComb_eq_combAt_one']; bundles: ['Def_RH_Thesis_Fib_Comb', 'Def_RH_Thesis_Fib_Moment'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit13.json (gen.py --units unit13).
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
import Mathlib.Order.Filter.Basic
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

On the frozen `Def_RH_Thesis_WeilForm` / `Def_RH_Thesis_PhotonFree`, checked through the Lean LSP at the pin (pure trio):
* `zeta_ne_zero_of_golden_induction`: photon-free positivity at a base `x₀ > 1` plus the golden step
  `PFLevel x → PFLevel (x^φ)` give the leaf (the ladder `x₀^(φⁿ)` is unbounded; positivity carries down).
* `isWindow_shrink`, `moment_shrink` (`M_c(g(φ·)) = φ⁻¹ M_{c/φ}(g)`), `doubly_golden_not_closed`,
  `golden_orbit_of_closed`: a photon condition closed under the step contains the whole orbit `φ^{-k}`.
* `autocorr_dilate`, `primeComb_dilate`, `poleMoment_dilate` and `golden_step_of_comb`: positivity of `h` at level `x`
  and the comb comparison `M₁² − φM_φ² + (1/2π)(∫ĥ²k − ∫ĥ²k(·/φ)) ≤ combAt 1 x h − combAt φ (x^φ) h` give positivity
  of `h(·/φ)` at level `x^φ`.
* `moment_eq_cosh`, `moment_bounds`, `photon_term_le`: on nonnegative windows `M₁² − φM_φ² ≤ (cosh²(log x/4) − φ)(∫g)²`.
* `autocorr_bounds`, `combAt_bounds`: `0 ≤ A_g ≤ M∫g`, `0 ≤ combAt ≤ M (∫g) S(y)` for `0 ≤ g ≤ M`.
Intake (not built).
-/

open RH.Thesis MeasureTheory Filter

namespace RH.Thesis.Fib

/-- **The golden step from the comb comparison.** -/
theorem _root_.P2MW.S_RH_Thesis_Fib_golden_step_of_comb.solution (x : ℝ) (h : ℝ → ℝ) (hpos : 0 ≤ weilForm x h)
    (hcomp : moment 1 h ^ 2 - Real.goldenRatio * moment Real.goldenRatio h ^ 2
        + (1 / (2 * Real.pi)) * ((∫ u in Set.Ioi (0 : ℝ), cosTransform h u ^ 2 * archKernel u)
          - ∫ u in Set.Ioi (0 : ℝ), cosTransform h u ^ 2 * archKernel (u / Real.goldenRatio))
        ≤ combAt 1 x h - combAt Real.goldenRatio (x ^ Real.goldenRatio) h) :
    0 ≤ weilForm (x ^ Real.goldenRatio) (fun w => h (w / Real.goldenRatio)) := by
  have hφ := Real.goldenRatio_pos
  have hpi := Real.pi_pos
  have hE := RH.Thesis.Golden.archEnergy_dilate h hφ
  unfold RH.Thesis.Golden.archEnergy at hE
  unfold weilForm at hpos ⊢
  rw [RH.Thesis.Fib.poleMoment_dilate h hφ, RH.Thesis.Fib.primeComb_dilate h hφ, hE]
  rw [RH.Thesis.Fib.poleMoment_eq_moment_one, RH.Thesis.Fib.primeComb_eq_combAt_one] at hpos
  set A := ∫ u in Set.Ioi (0 : ℝ), cosTransform h u ^ 2 * archKernel u
  set B := ∫ u in Set.Ioi (0 : ℝ), cosTransform h u ^ 2 * archKernel (u / Real.goldenRatio)
  have key : 0 ≤ Real.goldenRatio * (2 * moment 1 h ^ 2 + 1 / Real.pi * A - 2 * combAt 1 x h) :=
    mul_nonneg hφ.le hpos
  have hsplit : (1 / (2 * Real.pi)) * (A - B) = (1 / Real.pi) * A / 2 - (1 / Real.pi) * B / 2 := by
    field_simp
  rw [hsplit] at hcomp
  nlinarith [mul_le_mul_of_nonneg_left hcomp (by linarith : (0:ℝ) ≤ 2 * Real.goldenRatio)]

end RH.Thesis.Fib

end
