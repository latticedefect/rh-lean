-- GENERATED from intake/raw/plans_2026-10-31/golden_kernel/GoldenKernel.lean@aed017b (namespace RH.Thesis.GoldenKernel) :: RH.Thesis.GoldenKernel.primeCos_zero_le
-- (intake copy intake/raw/plans_2026-10-31/golden_kernel/GoldenKernel.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.GoldenKernel = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_GoldenKernel_primeCos_zero_le.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: []; bundles: ['Def_RH_Thesis_GoldenKernel'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit14.json (gen.py --units unit14).
-- Renaming: references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_GoldenKernel
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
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

On the frozen `Def_RH_Thesis_WeilForm`, LSP-checked at the pin (pure trio):
* `combAt_eq_integral`: given the cosine representation of the autocorrelation, the comb at `log n / λ` is
  `(1/π) ∫₀^∞ ĝ² P_{λ,y}` with the prime cosine sum `P_{λ,y}(τ) = Σ_{n≤y} Λ(n) n^{−1/2} cos(τ log n / λ)`.
* `comb_energy_of_kernel`: the comb-and-energy part of the golden step follows from the pointwise kernel inequality
  `(k(τ) − k(τ/φ))/2 ≤ P_{1,x}(τ) − P_{φ,x^φ}(τ)` on `τ > 0`.
* `primeCos_zero_le`: at `τ = 0` the comparison goes the wrong way (`P_{1,x}(0) ≤ P_{φ,x^φ}(0)`).
Intake (not built).
-/

open RH.Thesis MeasureTheory

namespace RH.Thesis.GoldenKernel

theorem _root_.P2MW.S_RH_Thesis_GoldenKernel_primeCos_zero_le.solution {x : ℝ} (hx : 1 < x) :
    primeCos 1 x 0 ≤ primeCos Real.goldenRatio (x ^ Real.goldenRatio) 0 := by
  unfold primeCos
  simp only [zero_mul, Real.cos_zero, mul_one]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · apply Finset.Icc_subset_Icc le_rfl
    apply Nat.floor_le_floor
    exact Real.self_le_rpow_of_one_le hx.le Real.one_lt_goldenRatio.le
  · intro n _ _
    exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)

end RH.Thesis.GoldenKernel

end
