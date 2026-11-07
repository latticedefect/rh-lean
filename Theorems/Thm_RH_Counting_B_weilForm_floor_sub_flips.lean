-- GENERATED statement from intake/raw/plans_2026-11-01/counting/Counting.lean@6957994d (whole file; commit 6957994d, zero counting, throat correlator, floor-versus-flips (Door-2 verbatim copies stay as helpers)) :: RH.Counting.B.weilForm_floor_sub_flips
-- (intake copy intake/raw/plans_2026-11-01/counting/Counting.lean; laid out at the pin as module Plans.Nov01.Counting = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Counting_B_weilForm_floor_sub_flips
import Definitions.Def_RH_DoorsMisc_Counting
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Counting.B

section
open Complex
open MeasureTheory RH.Thesis RH.Counting.Door2Verbatim

/-- For a window g of level x with zero pole moment, W_x(g) = floorTerm g - flipTerm x g. Proof path: zeta_ne_zero_of_photonFree (photon-free positivity implies ζ s ≠ 0 for Re s > 1/2) and photonFree_iff_rh (photon-free positivity is equivalent to RH) — the Weil form as a thermal floor minus prime flips, so that RH amounts to the floor dominating the flips on pole-free windows. -/
@[blueprint "thm:rh-counting-b-weilform-floor-sub-flips"]
theorem weilForm_floor_sub_flips {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (hpole : poleMoment g = 0) :
    weilForm x g = floorTerm g - flipTerm x g := by p2m_exact_reverting @P2MW.S_RH_Counting_B_weilForm_floor_sub_flips.solution

end

end RH.Counting.B
