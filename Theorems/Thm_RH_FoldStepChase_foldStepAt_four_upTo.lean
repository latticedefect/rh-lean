-- GENERATED statement from intake/raw/plans_2026-11-08/fold_step/FoldStep.lean@62cea0a8 (whole file; commit 62cea0a8, the fold step at one rung) :: RH.FoldStepChase.foldStepAt_four_upTo
-- (intake copy intake/raw/plans_2026-11-08/fold_step/FoldStep.lean; laid out at the pin as module Plans.Nov08.FoldStep = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit61 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FoldStepChase_foldStepAt_four_upTo
import Definitions.Def_FoldStep
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.FoldStepChase

section
open Complex
open RH.FoldOrbits

/-- **From the photon rung, the first step holds up to every height**: for every `T` there is `ε > 0` with every rung in
`(4 − ε, 4]` above `2` definite up to height `T`. -/
@[blueprint "thm:rh-foldstepchase-foldstepat-four-upto"]
theorem foldStepAt_four_upTo (T : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ D'' : ℝ, 2 < D'' → 4 - ε < D'' → D'' ≤ 4 → RungDefiniteUpTo D'' T := by p2m_exact_reverting @P2MW.S_RH_FoldStepChase_foldStepAt_four_upTo.solution

end

end RH.FoldStepChase
