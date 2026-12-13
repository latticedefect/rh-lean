-- GENERATED statement from intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean@ (whole file; commit , the tie-outs: every statement equivalent to RH or GRH, every door input and open statement that follows, each from RH or GRH) :: RH.TieOut.Hammer.WidenHammer.widen_iff_dilation
-- (intake copy intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean; laid out at the pin as module Plans.Dec13.TieOut = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TieOut_Hammer_WidenHammer_widen_iff_dilation
import Definitions.Def_RH_Widen_WidenHammer
import Mathlib.NumberTheory.LSeries.RiemannZeta

section

/-- `RiemannHypothesis` gives this side of the equivalence `RH.Hammer.WidenHammer.widen_iff_dilation`; its other side comes from `RiemannHypothesis` through `RH.TieOut.Stitch.TransferStep.widen_core_iff`. On the proof path it ties `RH.Hammer.WidenHammer.widen_iff_dilation` to the root's statement. -/
@[blueprint "thm:rh-tieout-hammer-widenhammer-widen-iff-dilation"]
theorem RH.TieOut.Hammer.WidenHammer.widen_iff_dilation (h : RiemannHypothesis) :
    ∀ (n : ℕ), 2 ≤ n → RH.Hammer.WidenHammer.DilationStep n := by p2m_exact_reverting @P2MW.S_RH_TieOut_Hammer_WidenHammer_widen_iff_dilation.solution

end
