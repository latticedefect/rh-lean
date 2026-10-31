-- GENERATED statement from intake/raw/plans_2026-10-31/base/BaseCase.lean@71ec505 (namespace RH.Thesis.Base) :: RH.Thesis.Base.exists_archKernel_pos
-- (intake copy intake/raw/plans_2026-10-31/base/BaseCase.lean; laid out at the pin as module Plans.Oct31.BaseCase = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit14 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Base_exists_archKernel_pos
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Thesis.Base

open RH.Thesis MeasureTheory Real

@[blueprint "thm:thesis-base-exists-archkernel-pos"]
lemma exists_archKernel_pos : ∃ T : ℝ, 0 < T ∧ 0 < archKernel T := by p2m_exact_reverting @P2MW.S_RH_Thesis_Base_exists_archKernel_pos.solution

end RH.Thesis.Base
