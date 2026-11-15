-- GENERATED statement from intake/raw/plans_2026-11-14/sections/Sections.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-14/sections: Sections) :: RH.Sections.periodizedReg_eq
-- (intake copy intake/raw/plans_2026-11-14/sections/Sections.lean; laid out at the pin as module Plans.Nov14.Sections = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Sections_periodizedReg_eq
import Definitions.Def_RH_BerryKeating_Theta
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.Instances.AddCircle.Real

namespace RH.Sections

noncomputable section
open MeasureTheory Set Filter Asymptotics Topology RH.BerryKeating RH.BerryKeating.Theta
variable {a b σ : ℝ}

/-- For `u > 0`: `P(u) − 2^{1/4}/(2u) = (2^{1/4}/2)(ϑ(u²) − 1 − 1/u)`. -/
@[blueprint "thm:rh-sections-periodizedreg-eq"]
lemma periodizedReg_eq {u : ℝ} (hu : 0 < u) :
    periodizedReg u = 2 ^ (1 / 4 : ℝ) / 2 * (HurwitzZeta.evenKernel 0 (u ^ 2) - 1 - u⁻¹) := by p2m_exact_reverting @P2MW.S_RH_Sections_periodizedReg_eq.solution

end

end RH.Sections
