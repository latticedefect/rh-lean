-- GENERATED statement from intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean@ (whole file; commit , the tie-outs: every statement equivalent to RH or GRH, every door input and open statement that follows, each from RH or GRH) :: RH.TieOut.Door.BoundGivesHeat.riemannHypothesis_of_ramanujanBound.in0
-- (intake copy intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean; laid out at the pin as module Plans.Dec13.TieOut = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TieOut_Door_BoundGivesHeat_riemannHypothesis_of_ramanujanBound_in0
import Definitions.Def_RH_Triangle_Companion
import Mathlib.NumberTheory.LSeries.RiemannZeta

section

/-- `RiemannHypothesis` gives the hypothesis `h` of the door `RH.BoundGivesHeat.riemannHypothesis_of_ramanujanBound`, for the binders before it. On the proof path it ties the door's input to the root's statement. -/
@[blueprint "thm:rh-tieout-door-boundgivesheat-riemannhypothesis-of-ramanujanbound-in0"]
theorem RH.TieOut.Door.BoundGivesHeat.riemannHypothesis_of_ramanujanBound.in0 (h : RiemannHypothesis) :
    RH.Companion.RamanujanBound := by p2m_exact_reverting @P2MW.S_RH_TieOut_Door_BoundGivesHeat_riemannHypothesis_of_ramanujanBound_in0.solution

end
