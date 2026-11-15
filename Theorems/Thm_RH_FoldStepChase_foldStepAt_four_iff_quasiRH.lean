-- GENERATED statement from intake/raw/plans_2026-11-08/fold_step/FoldStep.lean@62cea0a8 (whole file; commit 62cea0a8, the fold step at one rung) :: RH.FoldStepChase.foldStepAt_four_iff_quasiRH
-- (intake copy intake/raw/plans_2026-11-08/fold_step/FoldStep.lean; laid out at the pin as module Plans.Nov08.FoldStep = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit61 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FoldStepChase_foldStepAt_four_iff_quasiRH
import Definitions.Def_FoldStep
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.FoldStepChase

section
open Complex
open RH.FoldOrbits

/-- **The first fold step is the quasi-Riemann hypothesis**: `FoldStepAt 4` iff `ζ` is zero-free on `Re s > θ` for some `θ < 1`.
Rung `4` is the photon rung; its step down is the first step of `FoldStep`. -/
@[blueprint "thm:rh-foldstepchase-foldstepat-four-iff-quasirh"]
theorem foldStepAt_four_iff_quasiRH : FoldStepAt 4 ↔ ∃ θ : ℝ, θ < 1 ∧ ZeroFreeAbove θ := by p2m_exact_reverting @P2MW.S_RH_FoldStepChase_foldStepAt_four_iff_quasiRH.solution

end

end RH.FoldStepChase
