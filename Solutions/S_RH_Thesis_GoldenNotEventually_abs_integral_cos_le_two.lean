-- GENERATED from intake/raw/plans_2026-10-31/golden_kernel/KernelNotEventually.lean@860845a (namespace RH.Thesis.GoldenNotEventually) :: RH.Thesis.GoldenNotEventually.abs_integral_cos_le_two
-- (intake copy intake/raw/plans_2026-10-31/golden_kernel/KernelNotEventually.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.KernelNotEventually = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_GoldenNotEventually_abs_integral_cos_le_two.solution`;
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
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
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

`kernel_ineq_not_eventually`: for `2 ≤ x^φ` there is no `τ₁` with `(k(τ) − k(τ/φ))/2 ≤ P_{1,x}(τ) − P_{φ,x^φ}(τ)` for
all `τ ≥ τ₁`. (a) `coeff_zero_of_nonneg_tail`: a finite cosine sum `≥ 0` on a half-line has zero coefficient at every
isolated positive frequency. (b) the frequency `log 2 / φ < log 2` occurs only in `P_{φ,x^φ}`, coefficient `−log 2/√2`.
(c) `k(τ/φ) ≤ k(τ)` is the sealed `RH.Thesis.Golden.archKernel_mono`. LSP-checked at the pin, pure trio. Intake.
-/

open MeasureTheory

namespace RH.Thesis.GoldenNotEventually

theorem _root_.P2MW.S_RH_Thesis_GoldenNotEventually_abs_integral_cos_le_two.solution {b : ℝ} (hb : b ≠ 0) (α β : ℝ) :
    |∫ τ in α..β, Real.cos (τ * b)| ≤ 2 / |b| := by
  have h : ∫ τ in α..β, Real.cos (τ * b) = (Real.sin (β * b) - Real.sin (α * b)) / b := by
    rw [intervalIntegral.integral_comp_mul_right (fun u => Real.cos u) hb, integral_cos, smul_eq_mul]
    field_simp
  rw [h, abs_div]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  calc |Real.sin (β * b) - Real.sin (α * b)| ≤ |Real.sin (β * b)| + |Real.sin (α * b)| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
    _ = 2 := by norm_num

end RH.Thesis.GoldenNotEventually

end
