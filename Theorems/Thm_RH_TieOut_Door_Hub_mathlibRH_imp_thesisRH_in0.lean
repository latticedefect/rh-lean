-- GENERATED statement from intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean@ (whole file; commit , the tie-outs: every statement equivalent to RH or GRH, every door input and open statement that follows, each from RH or GRH) :: RH.TieOut.Door.Hub.mathlibRH_imp_thesisRH.in0
-- (intake copy intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean; laid out at the pin as module Plans.Dec13.TieOut = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TieOut_Door_Hub_mathlibRH_imp_thesisRH_in0
import Mathlib.NumberTheory.LSeries.RiemannZeta

section

/-- `RiemannHypothesis` gives the hypothesis `a` of the door `RH.Hub.mathlibRH_imp_thesisRH`, for the binders before it. On the proof path it ties the door's input to the root's statement. -/
@[blueprint "thm:rh-tieout-door-hub-mathlibrh-imp-thesisrh-in0"]
theorem RH.TieOut.Door.Hub.mathlibRH_imp_thesisRH.in0 (h : RiemannHypothesis) :
    RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_TieOut_Door_Hub_mathlibRH_imp_thesisRH_in0.solution

end
