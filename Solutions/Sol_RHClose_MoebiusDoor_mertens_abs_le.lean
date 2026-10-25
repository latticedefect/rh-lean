-- GENERATED from thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/MoebiusDoor.lean @ new-physics 677706748
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). solution for RHClose.MoebiusDoor.mertens_abs_le: inline helpers []; imports stubs []; node hoisted out of namespace as `theorem solution`.
-- Do not edit; regenerate.
import Definitions.Def_RHClose_MoebiusDoor
import Definitions.Def_RiemannHypothesis_Xi
import Definitions.Def_RiemannHypothesis_Zeros
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.Basic
open Complex Filter Topology MeasureTheory
open scoped ArithmeticFunction.Moebius


namespace RHClose.MoebiusDoor

open Complex Filter Topology MeasureTheory
open scoped ArithmeticFunction.Moebius

noncomputable section
end

end RHClose.MoebiusDoor

open RHClose RHClose.MoebiusDoor in
theorem solution {x : ℝ} (hx : 1 ≤ x) : |(mertens x : ℝ)| ≤ x := by
  unfold mertens
  push_cast
  calc |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ))| ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, |(μ n : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro n _
        have := ArithmeticFunction.abs_moebius_le_one (n := n)
        exact_mod_cast this
    _ = (Finset.Icc 1 ⌊x⌋₊).card := by simp
    _ ≤ x := by
        rw [Nat.card_Icc]
        have h1 : ((⌊x⌋₊ + 1 - 1 : ℕ) : ℝ) ≤ x := by
          have heq : ⌊x⌋₊ + 1 - 1 = ⌊x⌋₊ := by omega
          rw [heq]
          exact Nat.floor_le (by linarith)
        exact h1