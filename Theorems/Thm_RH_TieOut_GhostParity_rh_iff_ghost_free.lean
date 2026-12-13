-- GENERATED statement from intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean@ (whole file; commit , the tie-outs: every statement equivalent to RH or GRH, every door input and open statement that follows, each from RH or GRH) :: RH.TieOut.GhostParity.rh_iff_ghost_free
-- (intake copy intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean; laid out at the pin as module Plans.Dec13.TieOut = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TieOut_GhostParity_rh_iff_ghost_free
import Definitions.Def_RH_Thesis_Reflection
import Definitions.Def_RH_Thesis_Zeros
import Mathlib.Data.Complex.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

section

/-- `RiemannHypothesis` gives this side of the equivalence `RH.GhostParity.rh_iff_ghost_free`; its other side comes from `RiemannHypothesis`. On the proof path it ties `RH.GhostParity.rh_iff_ghost_free` to the root's statement. -/
@[blueprint "thm:rh-tieout-ghostparity-rh-iff-ghost-free"]
theorem RH.TieOut.GhostParity.rh_iff_ghost_free (h : RiemannHypothesis) :
    ∀ (s : ℂ), RH.Thesis.IsNontrivialZero s → RH.Thesis.Reflection.reflect s = s := by p2m_exact_reverting @P2MW.S_RH_TieOut_GhostParity_rh_iff_ghost_free.solution

end
