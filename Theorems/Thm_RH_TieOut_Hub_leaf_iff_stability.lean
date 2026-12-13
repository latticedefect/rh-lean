-- GENERATED statement from intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean@ (whole file; commit , the tie-outs: every statement equivalent to RH or GRH, every door input and open statement that follows, each from RH or GRH) :: RH.TieOut.Hub.leaf_iff_stability
-- (intake copy intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean; laid out at the pin as module Plans.Dec13.TieOut = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TieOut_Hub_leaf_iff_stability
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.NumberTheory.LSeries.RiemannZeta

section

/-- `RiemannHypothesis` gives this side of the equivalence `RH.Hub.leaf_iff_stability`; its other side comes from `RiemannHypothesis` through `RH.TieOut.Hub.leaf_iff_mathlibRH`. On the proof path it ties `RH.Hub.leaf_iff_stability` to the root's statement. -/
@[blueprint "thm:rh-tieout-hub-leaf-iff-stability"]
theorem RH.TieOut.Hub.leaf_iff_stability (h : RiemannHypothesis) :
    RH.Thesis.StabilityHypothesis := by p2m_exact_reverting @P2MW.S_RH_TieOut_Hub_leaf_iff_stability.solution

end
