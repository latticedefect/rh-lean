-- GENERATED statement from intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean@ (whole file; commit , the tie-outs: every statement equivalent to RH or GRH, every door input and open statement that follows, each from RH or GRH) :: RH.TieOut.FoldStepChase.foldStepAt_iff_abscissa
-- (intake copy intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean; laid out at the pin as module Plans.Dec13.TieOut = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TieOut_FoldStepChase_foldStepAt_iff_abscissa
import Definitions.Def_FoldStep
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

section

/-- `RiemannHypothesis` gives this side of the equivalence `RH.FoldStepChase.foldStepAt_iff_abscissa`; its other side comes from `RiemannHypothesis` through `RH.TieOut.FoldOrbits.foldStep_iff_rh`. On the proof path it ties `RH.FoldStepChase.foldStepAt_iff_abscissa` to the root's statement. -/
@[blueprint "thm:rh-tieout-foldstepchase-foldstepat-iff-abscissa"]
theorem RH.TieOut.FoldStepChase.foldStepAt_iff_abscissa (h : RiemannHypothesis) :
    ∀ {D : ℝ},
      2 < D → D ≤ 4 → RH.FoldStepChase.ZeroFreeAbove (D / 4) → ∃ θ < D / 4, RH.FoldStepChase.ZeroFreeAbove θ := by p2m_exact_reverting @P2MW.S_RH_TieOut_FoldStepChase_foldStepAt_iff_abscissa.solution

end
