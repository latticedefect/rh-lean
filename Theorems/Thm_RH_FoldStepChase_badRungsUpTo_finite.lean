-- GENERATED statement from intake/raw/plans_2026-11-08/fold_step/FoldStep.lean@62cea0a8 (whole file; commit 62cea0a8, the fold step at one rung) :: RH.FoldStepChase.badRungsUpTo_finite
-- (intake copy intake/raw/plans_2026-11-08/fold_step/FoldStep.lean; laid out at the pin as module Plans.Nov08.FoldStep = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit61 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FoldStepChase_badRungsUpTo_finite
import Definitions.Def_FoldStep
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs

namespace RH.FoldStepChase

section
open Complex
open RH.FoldOrbits

/-- **Up to any height, only finitely many rungs in `(2, 4]` fail.** -/
@[blueprint "thm:rh-foldstepchase-badrungsupto-finite"]
theorem badRungsUpTo_finite (T : ℝ) : {D : ℝ | 2 < D ∧ D ≤ 4 ∧ ¬ RungDefiniteUpTo D T}.Finite := by p2m_exact_reverting @P2MW.S_RH_FoldStepChase_badRungsUpTo_finite.solution

end

end RH.FoldStepChase
