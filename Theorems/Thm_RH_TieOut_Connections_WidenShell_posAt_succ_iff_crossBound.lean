-- GENERATED statement from intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean@ (whole file; commit , the tie-outs: every statement equivalent to RH or GRH, every door input and open statement that follows, each from RH or GRH) :: RH.TieOut.Connections.WidenShell.posAt_succ_iff_crossBound
-- (intake copy intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean; laid out at the pin as module Plans.Dec13.TieOut = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TieOut_Connections_WidenShell_posAt_succ_iff_crossBound
import Definitions.Def_RH_Connections_WidenShell
import Definitions.Def_RH_Thesis_Transfer
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

section

/-- `RiemannHypothesis` gives this side of the equivalence `RH.Connections.WidenShell.posAt_succ_iff_crossBound`; its other side comes from `RiemannHypothesis` through `RH.TieOut.ConnectLeeYang.widen_core_iff_riemannHypothesis`. On the proof path it ties `RH.Connections.WidenShell.posAt_succ_iff_crossBound` to the root's statement. -/
@[blueprint "thm:rh-tieout-connections-widenshell-posat-succ-iff-crossbound"]
theorem RH.TieOut.Connections.WidenShell.posAt_succ_iff_crossBound (h : RiemannHypothesis) :
    ∀ {n : ℕ}, 10 ^ 10 ≤ n → RH.Thesis.Transfer.PFLevel (↑n : ℝ) → RH.Connections.WidenShell.CrossBound n := by p2m_exact_reverting @P2MW.S_RH_TieOut_Connections_WidenShell_posAt_succ_iff_crossBound.solution

end
