-- GENERATED from intake/raw/plans_2026-10-31/golden_kernel/GoldenHighFreq.lean@aed017b (namespace RH.Thesis.GoldenHighFreq) :: RH.Thesis.GoldenHighFreq.abs_integral_cos_le
-- (intake copy intake/raw/plans_2026-10-31/golden_kernel/GoldenHighFreq.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.GoldenHighFreq = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_GoldenHighFreq_abs_integral_cos_le.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: []; bundles: [].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit14.json (gen.py --units unit14).
-- Renaming: references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Lattice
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

LSP-checked at the pin (pure trio). A finite cosine sum with positive frequencies has bounded running integral
(`abs_integral_cosSum_le`), so it cannot stay `≥ ε > 0` on a half-line (`no_positive_floor`). Applied to
`P_{1,x} − P_{φ,x^φ}` (frequencies `log n`, `log n / φ`): the golden kernel inequality cannot hold pointwise with a
positive margin at high frequency. Intake (not built).
-/

open MeasureTheory

namespace RH.Thesis.GoldenHighFreq

theorem _root_.P2MW.S_RH_Thesis_GoldenHighFreq_abs_integral_cos_le.solution {a : ℝ} (ha : 0 < a) (T : ℝ) :
    |∫ τ in (0 : ℝ)..T, Real.cos (τ * a)| ≤ 1 / a := by
  have h : ∫ τ in (0 : ℝ)..T, Real.cos (τ * a) = Real.sin (T * a) / a := by
    have := intervalIntegral.integral_comp_mul_right (fun u => Real.cos u) (ne_of_gt ha) (a := 0) (b := T)
    simp only [zero_mul] at this
    rw [this, integral_cos, Real.sin_zero, sub_zero, smul_eq_mul]
    field_simp
  rw [h, abs_div, abs_of_pos ha]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) ha.le

end RH.Thesis.GoldenHighFreq

end
