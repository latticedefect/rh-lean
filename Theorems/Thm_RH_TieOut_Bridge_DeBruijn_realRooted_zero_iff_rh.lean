-- GENERATED statement from intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean@ (whole file; commit , the tie-outs: every statement equivalent to RH or GRH, every door input and open statement that follows, each from RH or GRH) :: RH.TieOut.Bridge.DeBruijn.realRooted_zero_iff_rh
-- (intake copy intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean; laid out at the pin as module Plans.Dec13.TieOut = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TieOut_Bridge_DeBruijn_realRooted_zero_iff_rh
import Definitions.Def_RH_Thesis_Polya
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

section

/-- `RiemannHypothesis` gives this side of the equivalence `RH.Bridge.DeBruijn.realRooted_zero_iff_rh`; its other side comes from `RiemannHypothesis`. On the proof path it ties `RH.Bridge.DeBruijn.realRooted_zero_iff_rh` to the root's statement. -/
@[blueprint "thm:rh-tieout-bridge-debruijn-realrooted-zero-iff-rh"]
theorem RH.TieOut.Bridge.DeBruijn.realRooted_zero_iff_rh (h : RiemannHypothesis) :
    RH.Thesis.Polya.RealRooted 0 := by p2m_exact_reverting @P2MW.S_RH_TieOut_Bridge_DeBruijn_realRooted_zero_iff_rh.solution

end
