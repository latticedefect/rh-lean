-- GENERATED statement from intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean@ (whole file; commit , the tie-outs: every statement equivalent to RH or GRH, every door input and open statement that follows, each from RH or GRH) :: RH.TieOut.LineCount.riemannHypothesis_iff_count
-- (intake copy intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean; laid out at the pin as module Plans.Dec13.TieOut = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TieOut_LineCount_riemannHypothesis_iff_count
import Definitions.Def_RH_LineCount_Wire
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

section

/-- `RiemannHypothesis` gives this side of the equivalence `RH.LineCount.riemannHypothesis_iff_count`; its other side comes from `RiemannHypothesis`. On the proof path it ties `RH.LineCount.riemannHypothesis_iff_count` to the root's statement. -/
@[blueprint "thm:rh-tieout-linecount-riemannhypothesis-iff-count"]
theorem RH.TieOut.LineCount.riemannHypothesis_iff_count (h : RiemannHypothesis) :
    ∀ (T : ℝ), RH.LineCount.N₀ T = RH.LineCount.N T := by p2m_exact_reverting @P2MW.S_RH_TieOut_LineCount_riemannHypothesis_iff_count.solution

end
