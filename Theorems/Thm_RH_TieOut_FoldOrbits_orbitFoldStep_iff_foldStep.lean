-- GENERATED statement from intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean@ (whole file; commit , the tie-outs: every statement equivalent to RH or GRH, every door input and open statement that follows, each from RH or GRH) :: RH.TieOut.FoldOrbits.orbitFoldStep_iff_foldStep
-- (intake copy intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean; laid out at the pin as module Plans.Dec13.TieOut = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TieOut_FoldOrbits_orbitFoldStep_iff_foldStep
import Definitions.Def_RH_Triangle_FoldOrbits
import Mathlib.NumberTheory.LSeries.RiemannZeta

section

/-- `RiemannHypothesis` gives this side of the equivalence `RH.FoldOrbits.orbitFoldStep_iff_foldStep`; its other side comes from `RiemannHypothesis` through `RH.TieOut.FoldOrbits.foldStep_iff_rh`. On the proof path it ties `RH.FoldOrbits.orbitFoldStep_iff_foldStep` to the root's statement. -/
@[blueprint "thm:rh-tieout-foldorbits-orbitfoldstep-iff-foldstep"]
theorem RH.TieOut.FoldOrbits.orbitFoldStep_iff_foldStep (h : RiemannHypothesis) :
    RH.FoldOrbits.OrbitFoldStep := by p2m_exact_reverting @P2MW.S_RH_TieOut_FoldOrbits_orbitFoldStep_iff_foldStep.solution

end
