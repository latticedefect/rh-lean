-- GENERATED statement from intake/raw/plans_2026-11-08/fold_step/FoldStep.lean@62cea0a8 (whole file; commit 62cea0a8, the fold step at one rung) :: RH.FoldStepChase.foldStepAt_four_iff_uniform
-- (intake copy intake/raw/plans_2026-11-08/fold_step/FoldStep.lean; laid out at the pin as module Plans.Nov08.FoldStep = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit61 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FoldStepChase_foldStepAt_four_iff_uniform
import Definitions.Def_FoldStep
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.FoldStepChase

section
open Complex
open RH.FoldOrbits

/-- **`FoldStepAt 4` is the same step with `ε` chosen before the height**: `FoldStepAt 4` iff there is one `ε > 0` with every rung
in `(4 − ε, 4]` above `2` definite up to every height `T`. Compare `foldStepAt_four_upTo`, where `ε` depends on `T`. -/
@[blueprint "thm:rh-foldstepchase-foldstepat-four-iff-uniform"]
theorem foldStepAt_four_iff_uniform : FoldStepAt 4 ↔
    ∃ ε : ℝ, 0 < ε ∧ ∀ T : ℝ, ∀ D'' : ℝ, 2 < D'' → 4 - ε < D'' → D'' ≤ 4 → RungDefiniteUpTo D'' T := by p2m_exact_reverting @P2MW.S_RH_FoldStepChase_foldStepAt_four_iff_uniform.solution

end

end RH.FoldStepChase
