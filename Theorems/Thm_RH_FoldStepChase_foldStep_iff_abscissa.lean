-- GENERATED statement from intake/raw/plans_2026-11-08/fold_step/FoldStep.lean@62cea0a8 (whole file; commit 62cea0a8, the fold step at one rung) :: RH.FoldStepChase.foldStep_iff_abscissa
-- (intake copy intake/raw/plans_2026-11-08/fold_step/FoldStep.lean; laid out at the pin as module Plans.Nov08.FoldStep = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit61 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FoldStepChase_foldStep_iff_abscissa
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

/-- **`FoldStep` says the zero-free abscissa never stops above `½`**: for every `½ < c ≤ 1`, if `ζ` is zero-free on `Re s > c`, it
is zero-free on some `Re s > θ` with `θ < c`. With `foldStep_iff_rh`, this is RH. -/
@[blueprint "thm:rh-foldstepchase-foldstep-iff-abscissa"]
theorem foldStep_iff_abscissa :
    FoldStep ↔ ∀ c : ℝ, 1 / 2 < c → c ≤ 1 → ZeroFreeAbove c → ∃ θ : ℝ, θ < c ∧ ZeroFreeAbove θ := by p2m_exact_reverting @P2MW.S_RH_FoldStepChase_foldStep_iff_abscissa.solution

end

end RH.FoldStepChase
