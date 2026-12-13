-- GENERATED statement from intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean@ (whole file; commit , the tie-outs: every statement equivalent to RH or GRH, every door input and open statement that follows, each from RH or GRH) :: RH.TieOut.Counting.B.rh_iff_floor_ge_flips
-- (intake copy intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean; laid out at the pin as module Plans.Dec13.TieOut = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TieOut_Counting_B_rh_iff_floor_ge_flips
import Definitions.Def_RH_DoorsMisc_Counting
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

section

/-- `RiemannHypothesis` gives this side of the equivalence `RH.Counting.B.rh_iff_floor_ge_flips`; its other side comes from `RiemannHypothesis`. On the proof path it ties `RH.Counting.B.rh_iff_floor_ge_flips` to the root's statement. -/
@[blueprint "thm:rh-tieout-counting-b-rh-iff-floor-ge-flips"]
theorem RH.TieOut.Counting.B.rh_iff_floor_ge_flips (h : RiemannHypothesis) :
    ∀ (x : ℝ),
      1 < x →
        ∀ (g : ℝ → ℝ),
          RH.Thesis.IsWindow x g →
            RH.Thesis.poleMoment g = 0 → RH.Counting.B.flipTerm x g ≤ RH.Counting.B.floorTerm g := by p2m_exact_reverting @P2MW.S_RH_TieOut_Counting_B_rh_iff_floor_ge_flips.solution

end
