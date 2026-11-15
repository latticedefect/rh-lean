-- GENERATED statement from intake/raw/plans_2026-11-14/sections/SectionsGrassmann.lean@08e372a9 (whole file; commit 08e372a9, plans 2026-11-14/sections: SectionsGrassmann) :: RH.Sections.grass_periodized
-- (intake copy intake/raw/plans_2026-11-14/sections/SectionsGrassmann.lean; laid out at the pin as module Plans.Nov14.SectionsGrassmann = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Sections_grass_periodized
import Definitions.Def_U63_SectionsGrassmann
import Definitions.Def_RH_BerryKeating_Theta
import Definitions.Def_RH_Thesis_Throat_Dilate
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Sections

noncomputable section
open MeasureTheory RH.Thesis.Throat RH.BerryKeating RH.BerryKeating.Theta

/-- **The Grassmann determinant on the Poisson sum.** For a finite set `S` of primes and `u > 0`:
`Σ_{T ⊆ S} (−1)^{#T} P₀((∏T) u) = Σ_{n ≥ 1, no prime of S divides n} ξ(n u)`.
Proof path: the determinant inverts the Poisson-sum map (whose image is the sections) up to the integers it has not sieved. -/
@[blueprint "thm:rh-sections-grass-periodized"]
theorem grass_periodized (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {u : ℝ} (hu : 0 < u) :
    grass S periodized u = ∑' n : ℕ, if ∀ p ∈ S, ¬ p ∣ n + 1 then xi (((n : ℝ) + 1) * u) else 0 := by p2m_exact_reverting @P2MW.S_RH_Sections_grass_periodized.solution

end

end RH.Sections
