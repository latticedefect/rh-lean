-- GENERATED statement from intake/raw/plans_2026-11-14/sections/Sections.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-14/sections: Sections) :: RH.Sections.pointwise_le
-- (intake copy intake/raw/plans_2026-11-14/sections/Sections.lean; laid out at the pin as module Plans.Nov14.Sections = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Sections_pointwise_le
import Definitions.Def_U63_Sections
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Sections

noncomputable section
open MeasureTheory Set Filter Asymptotics Topology RH.Thesis.Throat RH.BerryKeating RH.BerryKeating.Theta
variable {a b σ : ℝ}

/-- The pointwise inequality behind Cauchy–Schwarz: `|y| u^{σ−1} ≤ (t y² w(u) + t⁻¹ u^{2σ−2}/w(u))/2`. -/
@[blueprint "thm:rh-sections-pointwise-le"]
lemma pointwise_le {u t : ℝ} (hu : 0 < u) (ht : 0 < t) (y : ℝ) :
    |y| * u ^ (σ - 1) ≤ (t * (y ^ 2 * wt a b u) + t⁻¹ * dualK a b σ u) / 2 := by p2m_exact_reverting @P2MW.S_RH_Sections_pointwise_le.solution

end

end RH.Sections
