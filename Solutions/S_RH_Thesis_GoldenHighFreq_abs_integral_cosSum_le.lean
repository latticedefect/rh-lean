-- GENERATED from intake/raw/plans_2026-10-31/golden_kernel/GoldenHighFreq.lean@aed017b (namespace RH.Thesis.GoldenHighFreq) :: RH.Thesis.GoldenHighFreq.abs_integral_cosSum_le
-- (intake copy intake/raw/plans_2026-10-31/golden_kernel/GoldenHighFreq.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.GoldenHighFreq = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_GoldenHighFreq_abs_integral_cosSum_le.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: ['RH_Thesis_GoldenHighFreq_abs_integral_cos_le']; bundles: [].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit14.json (gen.py --units unit14).
-- Renaming: references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Theorems.Thm_RH_Thesis_GoldenHighFreq_abs_integral_cos_le
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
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
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Continuous
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

section

/-!

LSP-checked at the pin (pure trio). A finite cosine sum with positive frequencies has bounded running integral
(`abs_integral_cosSum_le`), so it cannot stay `≥ ε > 0` on a half-line (`no_positive_floor`). Applied to
`P_{1,x} − P_{φ,x^φ}` (frequencies `log n`, `log n / φ`): the golden kernel inequality cannot hold pointwise with a
positive margin at high frequency. Intake (not built).
-/

open MeasureTheory

namespace RH.Thesis.GoldenHighFreq

theorem _root_.P2MW.S_RH_Thesis_GoldenHighFreq_abs_integral_cosSum_le.solution (s : Finset ℕ) (c a : ℕ → ℝ) (ha : ∀ n ∈ s, 0 < a n) (T : ℝ) :
    |∫ τ in (0 : ℝ)..T, ∑ n ∈ s, c n * Real.cos (τ * a n)| ≤ ∑ n ∈ s, |c n| / a n := by
  rw [intervalIntegral.integral_finsetSum]
  · calc |∑ n ∈ s, ∫ τ in (0 : ℝ)..T, c n * Real.cos (τ * a n)|
        ≤ ∑ n ∈ s, |∫ τ in (0 : ℝ)..T, c n * Real.cos (τ * a n)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ s, |c n| / a n := by
        apply Finset.sum_le_sum
        intro n hn
        rw [intervalIntegral.integral_const_mul, abs_mul]
        calc |c n| * |∫ τ in (0 : ℝ)..T, Real.cos (τ * a n)| ≤ |c n| * (1 / a n) :=
              mul_le_mul_of_nonneg_left (RH.Thesis.GoldenHighFreq.abs_integral_cos_le (ha n hn) T) (abs_nonneg _)
          _ = |c n| / a n := by ring
  · intro n _
    exact (continuous_const.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const))).intervalIntegrable _ _

end RH.Thesis.GoldenHighFreq

end
