-- GENERATED statement from intake/raw/plans_2026-11-08/fold_step/FoldStep.lean@62cea0a8 (whole file; commit 62cea0a8, the fold step at one rung) :: RH.FoldStepChase.rungDefiniteUpTo_of_not_mem
-- (intake copy intake/raw/plans_2026-11-08/fold_step/FoldStep.lean; laid out at the pin as module Plans.Nov08.FoldStep = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit61 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FoldStepChase_rungDefiniteUpTo_of_not_mem
import Definitions.Def_FoldStep
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs

namespace RH.FoldStepChase

section
open Complex
open RH.FoldOrbits

/-- A rung `2 < D ≤ 4` that no box zero reaches is definite up to height `T`. -/
@[blueprint "thm:rh-foldstepchase-rungdefiniteupto-of-not-mem"]
theorem rungDefiniteUpTo_of_not_mem {D T : ℝ} (h2 : 2 < D) (h4 : D ≤ 4) (hD : D ∉ badUpTo T) :
    RungDefiniteUpTo D T := by p2m_exact_reverting @P2MW.S_RH_FoldStepChase_rungDefiniteUpTo_of_not_mem.solution

end

end RH.FoldStepChase
