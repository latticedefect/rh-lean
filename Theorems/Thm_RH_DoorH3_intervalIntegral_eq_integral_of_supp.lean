-- GENERATED statement from intake/raw/plans_2026-11-12/door_h3_level_two/Fourier.lean@18a87634 (whole file; commit 18a87634, plans 2026-11-12/door h3 level two: Fourier) :: RH.DoorH3.intervalIntegral_eq_integral_of_supp
-- (intake copy intake/raw/plans_2026-11-12/door_h3_level_two/Fourier.lean; laid out at the pin as module Plans.Nov12.Fourier = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorH3_intervalIntegral_eq_integral_of_supp
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Interval.Set.Defs

namespace RH.DoorH3

noncomputable section
open MeasureTheory Complex
open scoped ComplexConjugate

/-- An integral over `[a, b] ⊇ [0, L]` of a function vanishing off `[0, L]` is its integral over `ℝ`. -/
@[blueprint "thm:rh-doorh3-intervalintegral-eq-integral-of-supp"]
lemma intervalIntegral_eq_integral_of_supp {L a b : ℝ} {G : ℝ → ℂ} (hG : ∀ x, x ∉ Set.Icc 0 L → G x = 0)
    (ha : a ≤ 0) (hb : L ≤ b) (hL : 0 ≤ L) : ∫ x in a..b, G x = ∫ x, G x := by p2m_exact_reverting @P2MW.S_RH_DoorH3_intervalIntegral_eq_integral_of_supp.solution

end

end RH.DoorH3
