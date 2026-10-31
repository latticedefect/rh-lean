-- GENERATED definitions from intake/raw/plans_2026-10-31/golden_kernel/GoldenKernel.lean@aed017b (namespace RH.Thesis.GoldenKernel) :: RH.Thesis.GoldenKernel.combAt, RH.Thesis.GoldenKernel.primeCos
-- (intake copy intake/raw/plans_2026-10-31/golden_kernel/GoldenKernel.lean; laid out at the pin as module Plans.Oct31.GoldenKernel = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit14 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat

namespace RH.Thesis.GoldenKernel

open RH.Thesis MeasureTheory

noncomputable def combAt (lam y : ℝ) (h : ℝ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ArithmeticFunction.vonMangoldt n / Real.sqrt n * autocorr h (Real.log n / lam)

/-- The prime cosine sum `P_{λ,y}(τ)`. -/
noncomputable def primeCos (lam y τ : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ArithmeticFunction.vonMangoldt n / Real.sqrt n * Real.cos (τ * (Real.log n / lam))

end RH.Thesis.GoldenKernel
