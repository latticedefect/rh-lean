-- GENERATED statement from intake/raw/plans_2026-11-12/door_h3_level_two/Fourier.lean@18a87634 (whole file; commit 18a87634, plans 2026-11-12/door h3 level two: Fourier) :: RH.DoorH3.fourierCoeffOn_shift
-- (intake copy intake/raw/plans_2026-11-12/door_h3_level_two/Fourier.lean; laid out at the pin as module Plans.Nov12.Fourier = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorH3_fourierCoeffOn_shift
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Interval.Set.Defs

namespace RH.DoorH3

noncomputable section
open MeasureTheory Complex
open scoped ComplexConjugate

/-- Shifting `f` by `y` multiplies its Fourier coefficient on `(0, 2L]` by `exp(−πiky/L)`, when `f` vanishes off
`[0, L]` and `0 ≤ y ≤ L`. -/
@[blueprint "thm:rh-doorh3-fouriercoeffon-shift"]
lemma fourierCoeffOn_shift {L y : ℝ} (hL : 0 < L) (hy0 : 0 ≤ y) (hyL : y ≤ L) {f : ℝ → ℂ}
    (hf : ∀ x, x ∉ Set.Icc 0 L → f x = 0) (k : ℤ) :
    fourierCoeffOn (by linarith : (0:ℝ) < 2 * L) (fun x => f (x - y)) k
      = conj (Complex.exp (2 * Real.pi * Complex.I * k * y / (2 * L))) *
          fourierCoeffOn (by linarith : (0:ℝ) < 2 * L) f k := by p2m_exact_reverting @P2MW.S_RH_DoorH3_fourierCoeffOn_shift.solution

end

end RH.DoorH3
