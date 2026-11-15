-- GENERATED statement from intake/raw/plans_2026-11-08/fold_step/FoldStep.lean@62cea0a8 (whole file; commit 62cea0a8, the fold step at one rung) :: RH.FoldStepChase.rh_iff_abscissa
-- (intake copy intake/raw/plans_2026-11-08/fold_step/FoldStep.lean; laid out at the pin as module Plans.Nov08.FoldStep = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit61 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FoldStepChase_rh_iff_abscissa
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

/-- RH iff the zero-free abscissa never stops above `½`. -/
@[blueprint "thm:rh-foldstepchase-rh-iff-abscissa"]
theorem rh_iff_abscissa :
    RiemannHypothesis ↔ ∀ c : ℝ, 1 / 2 < c → c ≤ 1 → ZeroFreeAbove c → ∃ θ : ℝ, θ < c ∧ ZeroFreeAbove θ := by p2m_exact_reverting @P2MW.S_RH_FoldStepChase_rh_iff_abscissa.solution

end

end RH.FoldStepChase
