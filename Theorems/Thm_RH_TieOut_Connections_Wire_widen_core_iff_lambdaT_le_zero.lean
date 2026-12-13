-- GENERATED statement from intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean@ (whole file; commit , the tie-outs: every statement equivalent to RH or GRH, every door input and open statement that follows, each from RH or GRH) :: RH.TieOut.Connections.Wire.widen_core_iff_lambdaT_le_zero
-- (intake copy intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean; laid out at the pin as module Plans.Dec13.TieOut = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TieOut_Connections_Wire_widen_core_iff_lambdaT_le_zero
import Definitions.Def_RH_Jensen_DeBruijnWired
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

section

/-- `RiemannHypothesis` gives this side of the equivalence `RH.Connections.Wire.widen_core_iff_lambdaT_le_zero`; its other side comes from `RiemannHypothesis` through `RH.TieOut.ConnectLeeYang.widen_core_iff_riemannHypothesis`. On the proof path it ties `RH.Connections.Wire.widen_core_iff_lambdaT_le_zero` to the root's statement. -/
@[blueprint "thm:rh-tieout-connections-wire-widen-core-iff-lambdat-le-zero"]
theorem RH.TieOut.Connections.Wire.widen_core_iff_lambdaT_le_zero (h : RiemannHypothesis) :
    RH.Hammer.DeBruijnWired.RH.Plans.FillM13.LambdaT ≤ 0 := by p2m_exact_reverting @P2MW.S_RH_TieOut_Connections_Wire_widen_core_iff_lambdaT_le_zero.solution

end
