-- GENERATED statement from intake/raw/plans_2026-11-08/fold_step/FoldStep.lean@62cea0a8 (whole file; commit 62cea0a8, the fold step at one rung) :: RH.FoldStepChase.rungs_definite_of_sevenEighths
-- (intake copy intake/raw/plans_2026-11-08/fold_step/FoldStep.lean; laid out at the pin as module Plans.Nov08.FoldStep = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit61 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FoldStepChase_rungs_definite_of_sevenEighths
import Definitions.Def_RH_Triangle_FoldOrbits
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.FoldStepChase

section
open Complex
open RH.FoldOrbits

/-- If `ζ s ≠ 0` for `7/8 < Re s` (the hypothesis `hzf` of the `sevenEighths` statements), every rung in `(7/2, 4]` is
definite. -/
@[blueprint "thm:rh-foldstepchase-rungs-definite-of-seveneighths"]
theorem rungs_definite_of_sevenEighths (hzf : ∀ s : ℂ, 7 / 8 < s.re → riemannZeta s ≠ 0) :
    ∀ D : ℝ, 7 / 2 < D → D ≤ 4 → RungDefinite D := by p2m_exact_reverting @P2MW.S_RH_FoldStepChase_rungs_definite_of_sevenEighths.solution

end

end RH.FoldStepChase
