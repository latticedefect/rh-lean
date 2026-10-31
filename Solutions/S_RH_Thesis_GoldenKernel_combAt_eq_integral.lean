-- GENERATED from intake/raw/plans_2026-10-31/golden_kernel/GoldenKernel.lean@aed017b (namespace RH.Thesis.GoldenKernel) :: RH.Thesis.GoldenKernel.combAt_eq_integral
-- (intake copy intake/raw/plans_2026-10-31/golden_kernel/GoldenKernel.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.GoldenKernel = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_GoldenKernel_combAt_eq_integral.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: []; bundles: ['Def_RH_Thesis_GoldenKernel'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit14.json (gen.py --units unit14).
-- Renaming: references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_GoldenKernel
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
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
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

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

theorem _root_.P2MW.S_RH_Thesis_GoldenKernel_combAt_eq_integral.solution (g : ℝ → ℝ) (lam y : ℝ)
    (hinv : ∀ t, autocorr g t = (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * Real.cos (τ * t))
    (hint : ∀ t, IntegrableOn (fun τ => cosTransform g τ ^ 2 * Real.cos (τ * t)) (Set.Ioi 0)) :
    combAt lam y g = (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * primeCos lam y τ := by
  unfold combAt primeCos
  simp_rw [hinv]
  have hfin : ∀ τ, cosTransform g τ ^ 2 * ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
      ArithmeticFunction.vonMangoldt n / Real.sqrt n * Real.cos (τ * (Real.log n / lam))
      = ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ArithmeticFunction.vonMangoldt n / Real.sqrt n *
          (cosTransform g τ ^ 2 * Real.cos (τ * (Real.log n / lam))) := by
    intro τ; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _; ring
  simp_rw [hfin]
  rw [integral_finsetSum _ (fun n _ => (hint _).const_mul _), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [integral_const_mul]
  ring

end RH.Thesis.GoldenKernel

end
