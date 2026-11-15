-- GENERATED statement from intake/raw/plans_2026-11-13/levinson_step/LevinsonStep.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-13/levinson step: LevinsonStep) :: RH.LevinsonStep.statPos_of_sectors
-- (intake copy intake/raw/plans_2026-11-13/levinson_step/LevinsonStep.lean; laid out at the pin as module Plans.Nov13.LevinsonStep = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LevinsonStep_statPos_of_sectors
import Definitions.Def_U63_LevinsonStep
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.LevinsonStep

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction
variable {a b a' b' t : ℝ} {u v : ℝ → ℝ}

/-- **Stationary positivity at one level from its two sectors.** Proof path: the base of the Levinson door is the even
positivity and the odd sector. -/
@[blueprint "thm:rh-levinsonstep-statpos-of-sectors"]
theorem statPos_of_sectors {x : ℝ} (hx : 1 < x) (he : ∀ g : ℝ → ℝ, IsWindow x g → 0 ≤ weilForm x g) (ho : OddPos x) :
    StatPos (Real.log x) := by p2m_exact_reverting @P2MW.S_RH_LevinsonStep_statPos_of_sectors.solution

end

end RH.LevinsonStep
