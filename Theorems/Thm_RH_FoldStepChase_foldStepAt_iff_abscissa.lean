-- GENERATED statement from intake/raw/plans_2026-11-08/fold_step/FoldStep.lean@62cea0a8 (whole file; commit 62cea0a8, the fold step at one rung) :: RH.FoldStepChase.foldStepAt_iff_abscissa
-- (intake copy intake/raw/plans_2026-11-08/fold_step/FoldStep.lean; laid out at the pin as module Plans.Nov08.FoldStep = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit61 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FoldStepChase_foldStepAt_iff_abscissa
import Definitions.Def_FoldStep
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.FoldStepChase

section
open Complex
open RH.FoldOrbits

/-- **The fold step at rung `D` widens a zero-free half-plane.** For `2 < D ≤ 4`: `FoldStepAt D` iff, whenever `ζ` is zero-free on
`Re s > D/4`, it is zero-free on `Re s > θ` for some `θ < D/4`. -/
@[blueprint "thm:rh-foldstepchase-foldstepat-iff-abscissa"]
theorem foldStepAt_iff_abscissa {D : ℝ} (h2 : 2 < D) (h4 : D ≤ 4) :
    FoldStepAt D ↔ (ZeroFreeAbove (D / 4) → ∃ θ : ℝ, θ < D / 4 ∧ ZeroFreeAbove θ) := by p2m_exact_reverting @P2MW.S_RH_FoldStepChase_foldStepAt_iff_abscissa.solution

end

end RH.FoldStepChase
