-- GENERATED statement from intake/raw/plans_2026-11-12/door_h3_level_two/Bounds.lean@18a87634 (whole file; commit 18a87634, plans 2026-11-12/door h3 level two: Bounds) :: RH.DoorH3.integral_rho_one_sub_cos
-- (intake copy intake/raw/plans_2026-11-12/door_h3_level_two/Bounds.lean; laid out at the pin as module Plans.Nov12.Bounds = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorH3_integral_rho_one_sub_cos
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.DoorH3

noncomputable section
open MeasureTheory Real

/-- `R(ω) = ∫₀ᴸ (1/2 − y/24 − y²/16)(1 − cos(ωy)) dy` when `sin(ωL) = 0`, `cos(ωL) = σ`:
`L/2 − L²/48 − L³/48 − (1/24 − (1/24 + L/8)σ)/ω²`. -/
@[blueprint "thm:rh-doorh3-integral-rho-one-sub-cos"]
lemma integral_rho_one_sub_cos {L ω σ : ℝ} (hω : ω ≠ 0) (hs : sin (ω * L) = 0) (hc : cos (ω * L) = σ) :
    ∫ y in (0:ℝ)..L, (1 / 2 - y / 24 - y ^ 2 / 16) * (1 - cos (ω * y))
      = L / 2 - L ^ 2 / 48 - L ^ 3 / 48 - (1 / 24 - (1 / 24 + L / 8) * σ) / ω ^ 2 := by p2m_exact_reverting @P2MW.S_RH_DoorH3_integral_rho_one_sub_cos.solution

end

end RH.DoorH3
