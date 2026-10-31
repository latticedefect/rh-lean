-- GENERATED statement from intake/raw/plans_2026-10-31/throat/ThroatGram.lean@9f5eb57 (namespace RH.Thesis.Throat) :: RH.Thesis.Throat.kNeg_le
-- (intake copy intake/raw/plans_2026-10-31/throat/ThroatGram.lean; laid out at the pin as module Plans.Oct31.ThroatGram = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit14 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Throat_kNeg_le
import Definitions.Def_RH_Thesis_Throat
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Thesis.Throat

open RH.Thesis MeasureTheory

@[blueprint "thm:thesis-throat-kneg-le"]
theorem kNeg_le {τ : ℝ} (hτ : 0 ≤ τ) : 0 ≤ kNeg τ ∧ kNeg τ ≤ max (-archKernel 0) 0 := by p2m_exact_reverting @P2MW.S_RH_Thesis_Throat_kNeg_le.solution

end RH.Thesis.Throat
