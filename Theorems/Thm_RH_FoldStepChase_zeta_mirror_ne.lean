-- GENERATED statement from intake/raw/plans_2026-11-08/fold_step/FoldStep.lean@62cea0a8 (whole file; commit 62cea0a8, the fold step at one rung) :: RH.FoldStepChase.zeta_mirror_ne
-- (intake copy intake/raw/plans_2026-11-08/fold_step/FoldStep.lean; laid out at the pin as module Plans.Nov08.FoldStep = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit61 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FoldStepChase_zeta_mirror_ne
import Definitions.Def_FoldStep
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.FoldStepChase

section
open Complex
open RH.FoldOrbits

/-- If `ζ` is zero-free on `Re s > θ`, `½ ≤ θ`, and `4θ < D ≤ 4`, then `ζ(1 − D/4 + it) ≠ 0`: the mirror factor of rung `D` on its
corner line. -/
@[blueprint "thm:rh-foldstepchase-zeta-mirror-ne"]
theorem zeta_mirror_ne {θ D : ℝ} (hθ : ZeroFreeAbove θ) (h1 : 1 / 2 ≤ θ) (hD : 4 * θ < D) (h4 : D ≤ 4) (t : ℝ) :
    riemannZeta (1 - (D : ℂ) / 4 + t * I) ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_FoldStepChase_zeta_mirror_ne.solution

end

end RH.FoldStepChase
