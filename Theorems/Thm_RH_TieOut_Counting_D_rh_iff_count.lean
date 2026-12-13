-- GENERATED statement from intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean@ (whole file; commit , the tie-outs: every statement equivalent to RH or GRH, every door input and open statement that follows, each from RH or GRH) :: RH.TieOut.Counting.D.rh_iff_count
-- (intake copy intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean; laid out at the pin as module Plans.Dec13.TieOut = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TieOut_Counting_D_rh_iff_count
import Definitions.Def_RH_DoorsMisc_Counting
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

section

/-- `RiemannHypothesis` gives this side of the equivalence `RH.Counting.D.rh_iff_count`; its other side comes from `RiemannHypothesis`. On the proof path it ties `RH.Counting.D.rh_iff_count` to the root's statement. -/
@[blueprint "thm:rh-tieout-counting-d-rh-iff-count"]
theorem RH.TieOut.Counting.D.rh_iff_count (h : RiemannHypothesis) :
    ∀ (T : ℝ), 0 < T → RH.Counting.D.N₀ T = RH.Counting.D.N T := by p2m_exact_reverting @P2MW.S_RH_TieOut_Counting_D_rh_iff_count.solution

end
