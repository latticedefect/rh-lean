-- GENERATED statement from intake/raw/plans_2026-10-31/base/BaseCase.lean@71ec505 (namespace RH.Thesis.Base) :: RH.Thesis.Base.photonFree_base
-- (intake copy intake/raw/plans_2026-10-31/base/BaseCase.lean; laid out at the pin as module Plans.Oct31.BaseCase = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit14 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Base_photonFree_base
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Thesis.Base

open RH.Thesis MeasureTheory Real

/-- **The base case: photon-free positivity at every level `1 < x ≤ x₀`.** -/
@[blueprint "thm:thesis-base-photonfree-base"]
theorem photonFree_base : ∃ x₀ : ℝ, 1 < x₀ ∧ ∀ x : ℝ, 1 < x → x ≤ x₀ →
    ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → 0 ≤ weilForm x g := by p2m_exact_reverting @P2MW.S_RH_Thesis_Base_photonFree_base.solution

end RH.Thesis.Base
