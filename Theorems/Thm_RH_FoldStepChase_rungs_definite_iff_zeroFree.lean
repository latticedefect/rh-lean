-- GENERATED statement from intake/raw/plans_2026-11-08/fold_step/FoldStep.lean@62cea0a8 (whole file; commit 62cea0a8, the fold step at one rung) :: RH.FoldStepChase.rungs_definite_iff_zeroFree
-- (intake copy intake/raw/plans_2026-11-08/fold_step/FoldStep.lean; laid out at the pin as module Plans.Nov08.FoldStep = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit61 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FoldStepChase_rungs_definite_iff_zeroFree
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

/-- **Definite rungs are zero-free half-planes.** For `½ ≤ θ`: every rung `D` in `(4θ, 4]` is definite iff `ζ` has no zero on
`Re s > θ`. Rung `D`'s corner line is `Re s = D/4`, so the rungs `(4θ, 4]` sweep the half-plane down to `θ`. -/
@[blueprint "thm:rh-foldstepchase-rungs-definite-iff-zerofree"]
theorem rungs_definite_iff_zeroFree {θ : ℝ} (h1 : 1 / 2 ≤ θ) :
    (∀ D : ℝ, 4 * θ < D → D ≤ 4 → RungDefinite D) ↔ ZeroFreeAbove θ := by p2m_exact_reverting @P2MW.S_RH_FoldStepChase_rungs_definite_iff_zeroFree.solution

end

end RH.FoldStepChase
