-- GENERATED statement from intake/raw/plans_2026-11-08/fold_step/FoldStep.lean@62cea0a8 (whole file; commit 62cea0a8, the fold step at one rung) :: RH.FoldStepChase.rungDefinite_iff_forall_upTo
-- (intake copy intake/raw/plans_2026-11-08/fold_step/FoldStep.lean; laid out at the pin as module Plans.Nov08.FoldStep = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit61 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FoldStepChase_rungDefinite_iff_forall_upTo
import Definitions.Def_FoldStep
import Definitions.Def_RH_Triangle_FoldOrbits
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace RH.FoldStepChase

section
open Complex
open RH.FoldOrbits

/-- A rung is definite iff it is definite up to every height. -/
@[blueprint "thm:rh-foldstepchase-rungdefinite-iff-forall-upto"]
theorem rungDefinite_iff_forall_upTo (D : ℝ) : RungDefinite D ↔ ∀ T : ℝ, RungDefiniteUpTo D T := by p2m_exact_reverting @P2MW.S_RH_FoldStepChase_rungDefinite_iff_forall_upTo.solution

end

end RH.FoldStepChase
