-- GENERATED statement from intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean@ (whole file; commit , the tie-outs: every statement equivalent to RH or GRH, every door input and open statement that follows, each from RH or GRH) :: RH.TieOut.Bet.photonFree_iff_S3
-- (intake copy intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean; laid out at the pin as module Plans.Dec13.TieOut = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TieOut_Bet_photonFree_iff_S3
import Definitions.Def_RH_DoorsMisc_Bet
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

section

/-- `RiemannHypothesis` gives this side of the equivalence `RH.Bet.photonFree_iff_S3`; its other side comes from `RiemannHypothesis` through `RH.TieOut.Hub.leaf_iff_photonFree`. On the proof path it ties `RH.Bet.photonFree_iff_S3` to the root's statement. -/
@[blueprint "thm:rh-tieout-bet-photonfree-iff-s3"]
theorem RH.TieOut.Bet.photonFree_iff_S3 (h : RiemannHypothesis) :
    ∀ (x : ℝ), 1 < x → RH.Bet.S3 x (RH.Bet.Tcut x) := by p2m_exact_reverting @P2MW.S_RH_TieOut_Bet_photonFree_iff_S3.solution

end
