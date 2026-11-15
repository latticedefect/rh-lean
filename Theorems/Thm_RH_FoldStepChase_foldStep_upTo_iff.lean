-- GENERATED statement from intake/raw/plans_2026-11-08/fold_step/FoldStep.lean@62cea0a8 (whole file; commit 62cea0a8, the fold step at one rung) :: RH.FoldStepChase.foldStep_upTo_iff
-- (intake copy intake/raw/plans_2026-11-08/fold_step/FoldStep.lean; laid out at the pin as module Plans.Nov08.FoldStep = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit61 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FoldStepChase_foldStep_upTo_iff
import Definitions.Def_FoldStep
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.FoldStepChase

section
open Complex
open RH.FoldOrbits

/-- **The step down is free up to any height**: for `2 < D ≤ 4` and any `T`, some interval `(D − ε, D]` of rungs above `2` is
definite up to height `T` iff rung `D` is. No hypothesis on the rungs above `D` enters. -/
@[blueprint "thm:rh-foldstepchase-foldstep-upto-iff"]
theorem foldStep_upTo_iff {D T : ℝ} (h2 : 2 < D) (h4 : D ≤ 4) :
    (∃ ε : ℝ, 0 < ε ∧ ∀ D'' : ℝ, 2 < D'' → D - ε < D'' → D'' ≤ D → RungDefiniteUpTo D'' T) ↔
      RungDefiniteUpTo D T := by p2m_exact_reverting @P2MW.S_RH_FoldStepChase_foldStep_upTo_iff.solution

end

end RH.FoldStepChase
