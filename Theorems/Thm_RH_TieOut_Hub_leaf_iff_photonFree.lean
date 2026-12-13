-- GENERATED statement from intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean@ (whole file; commit , the tie-outs: every statement equivalent to RH or GRH, every door input and open statement that follows, each from RH or GRH) :: RH.TieOut.Hub.leaf_iff_photonFree
-- (intake copy intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean; laid out at the pin as module Plans.Dec13.TieOut = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TieOut_Hub_leaf_iff_photonFree
import Definitions.Def_RH_Thesis_PhotonFree
import Mathlib.NumberTheory.LSeries.RiemannZeta

section

/-- `RiemannHypothesis` gives this side of the equivalence `RH.Hub.leaf_iff_photonFree`; its other side comes from `RiemannHypothesis` through `RH.TieOut.Hub.leaf_iff_mathlibRH`. On the proof path it ties `RH.Hub.leaf_iff_photonFree` to the root's statement. -/
@[blueprint "thm:rh-tieout-hub-leaf-iff-photonfree"]
theorem RH.TieOut.Hub.leaf_iff_photonFree (h : RiemannHypothesis) :
    RH.Thesis.PhotonFree.PhotonFreePositivity := by p2m_exact_reverting @P2MW.S_RH_TieOut_Hub_leaf_iff_photonFree.solution

end
