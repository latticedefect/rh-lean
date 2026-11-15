-- GENERATED statement from intake/raw/plans_2026-11-14/sections/SectionsGrassmann.lean@08e372a9 (whole file; commit 08e372a9, plans 2026-11-14/sections: SectionsGrassmann) :: RH.Sections.periodized_mul
-- (intake copy intake/raw/plans_2026-11-14/sections/SectionsGrassmann.lean; laid out at the pin as module Plans.Nov14.SectionsGrassmann = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Sections_periodized_mul
import Definitions.Def_RH_BerryKeating_Theta
import Definitions.Def_RH_Thesis_Throat_Dilate
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Sections

noncomputable section
open MeasureTheory RH.Thesis.Throat RH.BerryKeating RH.BerryKeating.Theta

/-- The Poisson sum at a multiple of the scale is the sum over the multiples: `P₀(q u) = Σ_{q ∣ n} ξ(n u)`. -/
@[blueprint "thm:rh-sections-periodized-mul"]
lemma periodized_mul (q : ℕ) (hq : 0 < q) (u : ℝ) :
    periodized ((q : ℝ) * u) = ∑' n : ℕ, if q ∣ n + 1 then xi (((n : ℝ) + 1) * u) else 0 := by p2m_exact_reverting @P2MW.S_RH_Sections_periodized_mul.solution

end

end RH.Sections
