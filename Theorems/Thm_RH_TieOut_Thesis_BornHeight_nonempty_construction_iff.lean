-- GENERATED statement from intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean@ (whole file; commit , the tie-outs: every statement equivalent to RH or GRH, every door input and open statement that follows, each from RH or GRH) :: RH.TieOut.Thesis.BornHeight.nonempty_construction_iff
-- (intake copy intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean; laid out at the pin as module Plans.Dec13.TieOut = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TieOut_Thesis_BornHeight_nonempty_construction_iff
import Definitions.Def_RH_Thesis_BornHeight
import Mathlib.NumberTheory.LSeries.RiemannZeta

section

/-- `RiemannHypothesis` gives this side of the equivalence `RH.Thesis.BornHeight.nonempty_construction_iff`; its other side comes from `RiemannHypothesis`. On the proof path it ties `RH.Thesis.BornHeight.nonempty_construction_iff` to the root's statement. -/
@[blueprint "thm:rh-tieout-thesis-bornheight-nonempty-construction-iff"]
theorem RH.TieOut.Thesis.BornHeight.nonempty_construction_iff (h : RiemannHypothesis) :
    Nonempty RH.Thesis.BornHeight.Construction := by p2m_exact_reverting @P2MW.S_RH_TieOut_Thesis_BornHeight_nonempty_construction_iff.solution

end
