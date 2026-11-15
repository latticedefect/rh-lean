-- GENERATED statement from intake/raw/plans_2026-11-08/fold_step/FoldStep.lean@62cea0a8 (whole file; commit 62cea0a8, the fold step at one rung) :: RH.FoldStepChase.above_iff_zeroFree
-- (intake copy intake/raw/plans_2026-11-08/fold_step/FoldStep.lean; laid out at the pin as module Plans.Nov08.FoldStep = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit61 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FoldStepChase_above_iff_zeroFree
import Definitions.Def_FoldStep
import Definitions.Def_RH_Triangle_FoldOrbits
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.FoldStepChase

section
open Complex
open RH.FoldOrbits

/-- The hypothesis of `FoldStepAt D`, `2 < D`: every rung in `(D, 5]` is definite iff `ζ` is zero-free on `Re s > D/4`. -/
@[blueprint "thm:rh-foldstepchase-above-iff-zerofree"]
theorem above_iff_zeroFree {D : ℝ} (h2 : 2 < D) :
    (∀ D' : ℝ, D < D' → D' ≤ 4 + 1 → RungDefinite D') ↔ ZeroFreeAbove (D / 4) := by p2m_exact_reverting @P2MW.S_RH_FoldStepChase_above_iff_zeroFree.solution

end

end RH.FoldStepChase
