-- GENERATED definitions from intake/raw/plans_2026-11-12/door_h3_level_two/Bounds.lean@18a87634 (whole file; commit 18a87634, plans 2026-11-12/door h3 level two: Bounds) :: RH.DoorH3.Cin, RH.DoorH3.cosT, RH.DoorH3.cinLow, RH.DoorH3.cinPoly, RH.DoorH3.levyHead
-- (intake copy intake/raw/plans_2026-11-12/door_h3_level_two/Bounds.lean; laid out at the pin as module Plans.Nov12.Bounds = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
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

namespace RH.DoorH3

noncomputable section
open MeasureTheory Real

/-- `Cin(z) = ∫₀^z (1 − cos s)/s ds`. -/
def Cin (z : ℝ) : ℝ := ∫ s in (0:ℝ)..z, (1 - cos s) / s

end

end RH.DoorH3

namespace RH.DoorH3

noncomputable section
open MeasureTheory Real

/-- The Taylor polynomial `Σ_{m<M} (−1)^m x^{2m}/(2m)!` of `cos`. -/
def cosT (M : ℕ) (x : ℝ) : ℝ := ∑ m ∈ Finset.range M, (-1 : ℝ) ^ m * x ^ (2 * m) / ((2 * m).factorial : ℝ)

end

end RH.DoorH3

namespace RH.DoorH3

noncomputable section
open MeasureTheory Real

/-- The integrated Taylor lower bound:
`cinLow M z = Σ_{1 ≤ m < M} (−1)^{m+1} z^{2m}/(2m (2m)!) − 2 z^{2M}/(2M (2M)!)`. -/
def cinLow (M : ℕ) (z : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (M - 1), (-1 : ℝ) ^ m * z ^ (2 * m + 2) / ((2 * m + 2) * ((2 * m + 2).factorial : ℝ))
    - 2 * z ^ (2 * M) / (2 * M * ((2 * M).factorial : ℝ))

end

end RH.DoorH3

namespace RH.DoorH3

noncomputable section
open MeasureTheory Real

/-- The integrand of `cinLow`. -/
def cinPoly (M : ℕ) (s : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (M - 1), (-1 : ℝ) ^ m * s ^ (2 * m + 1) / ((2 * m + 2).factorial : ℝ)
    - 2 * s ^ (2 * M - 1) / ((2 * M).factorial : ℝ)

end

end RH.DoorH3

namespace RH.DoorH3

noncomputable section
open MeasureTheory Real

/-- The first four exponential terms of `w(u) = Σ_n 2e^{−(2n+½)u}`. -/
def levyHead (u : ℝ) : ℝ := ∑ n ∈ Finset.range 4, 2 * exp (-(2 * (n : ℝ) + 1 / 2) * u)

end

end RH.DoorH3
