-- GENERATED statement from intake/raw/plans_2026-11-14/sections/SectionsGrassmann.lean@08e372a9 (whole file; commit 08e372a9, plans 2026-11-14/sections: SectionsGrassmann) :: RH.Sections.grass_periodizedReg
-- (intake copy intake/raw/plans_2026-11-14/sections/SectionsGrassmann.lean; laid out at the pin as module Plans.Nov14.SectionsGrassmann = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Sections_grass_periodizedReg
import Definitions.Def_U63_SectionsGrassmann
import Definitions.Def_RH_BerryKeating_Theta
import Definitions.Def_RH_Thesis_Throat_Dilate
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Sections

noncomputable section
open MeasureTheory RH.Thesis.Throat RH.BerryKeating RH.BerryKeating.Theta

/-- **The determinant on the sections' generator:** for a finite set `S` of primes and `u > 0`,
`grass S P (u) − ξ(u) = roughTail S u − (2^{1/4}/(2u)) ∏_{p ∈ S}(1 − 1/p)`: the unsieved tail minus the pole's tail.
Proof path: the two errors of the determinant as an approximation of the ground state by a section. -/
@[blueprint "thm:rh-sections-grass-periodizedreg"]
theorem grass_periodizedReg (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {u : ℝ} (hu : 0 < u) :
    grass S periodizedReg u - xi u = roughTail S u - poleTerm u * ∏ p ∈ S, (1 - ((p : ℝ))⁻¹) := by p2m_exact_reverting @P2MW.S_RH_Sections_grass_periodizedReg.solution

end

end RH.Sections
