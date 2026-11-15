-- GENERATED statement from intake/raw/plans_2026-11-08/fold_step/FoldStep.lean@62cea0a8 (whole file; commit 62cea0a8, the fold step at one rung) :: RH.FoldStepChase.foldStep_iff_forall_at
-- (intake copy intake/raw/plans_2026-11-08/fold_step/FoldStep.lean; laid out at the pin as module Plans.Nov08.FoldStep = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit61 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FoldStepChase_foldStep_iff_forall_at
import Definitions.Def_FoldStep
import Definitions.Def_RH_Triangle_FoldOrbits
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.FoldStepChase

section
open Complex
open RH.FoldOrbits

/-- `FoldStep` is `FoldStepAt D` at every rung `2 < D ≤ 4`. -/
@[blueprint "thm:rh-foldstepchase-foldstep-iff-forall-at"]
theorem foldStep_iff_forall_at : FoldStep ↔ ∀ D : ℝ, 2 < D → D ≤ 4 → FoldStepAt D := by p2m_exact_reverting @P2MW.S_RH_FoldStepChase_foldStep_iff_forall_at.solution

end

end RH.FoldStepChase
