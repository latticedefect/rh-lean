-- GENERATED statement from intake/raw/plans_2026-11-14/sections/Sections.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-14/sections: Sections) :: RH.Sections.isBigO_exp_neg_mul_sq
-- (intake copy intake/raw/plans_2026-11-14/sections/Sections.lean; laid out at the pin as module Plans.Nov14.Sections = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Sections_isBigO_exp_neg_mul_sq
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Sections

noncomputable section
open MeasureTheory Set Filter Asymptotics Topology
variable {a b σ : ℝ}

/-- `e^{−p u²} = O(1/u)` at infinity. -/
@[blueprint "thm:rh-sections-isbigo-exp-neg-mul-sq"]
lemma isBigO_exp_neg_mul_sq {p : ℝ} (hp : 0 < p) :
    (fun u : ℝ => Real.exp (-p * u ^ 2)) =O[atTop] (fun u : ℝ => u⁻¹) := by p2m_exact_reverting @P2MW.S_RH_Sections_isBigO_exp_neg_mul_sq.solution

end

end RH.Sections
