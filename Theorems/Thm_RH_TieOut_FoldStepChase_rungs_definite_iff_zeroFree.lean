-- GENERATED statement from intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean@ (whole file; commit , the tie-outs: every statement equivalent to RH or GRH, every door input and open statement that follows, each from RH or GRH) :: RH.TieOut.FoldStepChase.rungs_definite_iff_zeroFree
-- (intake copy intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean; laid out at the pin as module Plans.Dec13.TieOut = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TieOut_FoldStepChase_rungs_definite_iff_zeroFree
import Definitions.Def_FoldStep
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

section

/-- `RiemannHypothesis` gives this side of the equivalence `RH.FoldStepChase.rungs_definite_iff_zeroFree`; its other side comes from `RiemannHypothesis` through `RH.TieOut.Connections.Wire.widen_core_iff_rungDefinite_all`. On the proof path it ties `RH.FoldStepChase.rungs_definite_iff_zeroFree` to the root's statement. -/
@[blueprint "thm:rh-tieout-foldstepchase-rungs-definite-iff-zerofree"]
theorem RH.TieOut.FoldStepChase.rungs_definite_iff_zeroFree (h : RiemannHypothesis) :
    ∀ {θ : ℝ}, 1 / 2 ≤ θ → RH.FoldStepChase.ZeroFreeAbove θ := by p2m_exact_reverting @P2MW.S_RH_TieOut_FoldStepChase_rungs_definite_iff_zeroFree.solution

end
