-- GENERATED definitions from intake/raw/plans_2026-10-31/golden_kernel/KernelNotEventually.lean@860845a (namespace RH.Thesis.GoldenNotEventually) :: RH.Thesis.GoldenNotEventually.primeCos, RH.Thesis.GoldenNotEventually.cc, RH.Thesis.GoldenNotEventually.aa, RH.Thesis.GoldenNotEventually.idx
-- (intake copy intake/raw/plans_2026-10-31/golden_kernel/KernelNotEventually.lean; laid out at the pin as module Plans.Oct31.KernelNotEventually = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit14 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat

namespace RH.Thesis.GoldenNotEventually

open MeasureTheory RH.Thesis

/-- The prime cosine sum `P_{λ,y}(τ)`. -/
noncomputable def primeCos (lam y τ : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ArithmeticFunction.vonMangoldt n / Real.sqrt n * Real.cos (τ * (Real.log n / lam))

noncomputable def cc (j : ℕ) : ℝ :=
  if j % 2 = 0 then ArithmeticFunction.vonMangoldt (j / 2) / Real.sqrt (j / 2 : ℕ)
  else -(ArithmeticFunction.vonMangoldt (j / 2) / Real.sqrt (j / 2 : ℕ))

noncomputable def aa (lam : ℝ) (j : ℕ) : ℝ :=
  if j % 2 = 0 then Real.log (j / 2 : ℕ) else Real.log (j / 2 : ℕ) / lam

def idx (X Y : ℕ) : Finset ℕ := (Finset.Icc 2 X).image (fun n => 2 * n) ∪ (Finset.Icc 2 Y).image (fun m => 2 * m + 1)

end RH.Thesis.GoldenNotEventually
