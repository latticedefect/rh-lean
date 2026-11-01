-- GENERATED statement from intake/raw/plans_2026-11-01/throat/Throat.lean@ad51a8f (whole file; namespace OAI.Bridge.Throat -> RH.Thesis.Throat; the one-dimensional throat of node/unit24-xi-casimir:intake/raw/plans_2026-11-01/thesis_xi/Throat.lean, origin new-physics/openai-math/lean/OAI/Bridge/Throat.lean, plus its n-dimensional section) :: OAI.Bridge.Throat.dilate_add
-- (intake copy intake/raw/plans_2026-11-01/throat/Throat.lean; laid out at the pin as module Plans.Nov01.Throat = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit25 (Stage 2 spans; namespaces `OAI.Bridge.Throat` -> `RH.Thesis.Throat`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Throat_dilate_add
import Definitions.Def_RH_Thesis_Throat_Dilate
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Thesis.Throat

section
open Real MeasureTheory

/-- `U_x U_y = U_{x+y}`. -/
@[blueprint "thm:thesis-throat-dilate-add"]
theorem dilate_add (x y : ℝ) (f : ℝ → ℝ) : dilate x (dilate y f) = dilate (x + y) f := by p2m_exact_reverting @P2MW.S_RH_Thesis_Throat_dilate_add.solution

end

end RH.Thesis.Throat
