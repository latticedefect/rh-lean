-- GENERATED statement from intake/raw/plans_2026-11-14/sections/SectionsGrassmann.lean@08e372a9 (whole file; commit 08e372a9, plans 2026-11-14/sections: SectionsGrassmann) :: RH.Sections.roughTail_le
-- (intake copy intake/raw/plans_2026-11-14/sections/SectionsGrassmann.lean; laid out at the pin as module Plans.Nov14.SectionsGrassmann = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Sections_roughTail_le
import Definitions.Def_U63_SectionsGrassmann
import Definitions.Def_RH_BerryKeating_Theta
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Sections

noncomputable section
open MeasureTheory RH.Thesis.Throat RH.BerryKeating RH.BerryKeating.Theta

/-- If `S` holds every prime `≤ P`, the tail is at most `e^{−(π/2) P² u²} · P₀(u/√2)`: above the scale `1/P` the
determinant returns the ground state up to a Gaussian factor.
Proof path: locates the determinant's error at scales below `1/P`. -/
@[blueprint "thm:rh-sections-roughtail-le"]
theorem roughTail_le (S : Finset ℕ) (P : ℕ) (hP : ∀ p : ℕ, p.Prime → p ≤ P → p ∈ S) {u : ℝ} (hu : 0 < u) :
    roughTail S u ≤ Real.exp (-(Real.pi / 2) * (P : ℝ) ^ 2 * u ^ 2) * periodized (u / Real.sqrt 2) := by p2m_exact_reverting @P2MW.S_RH_Sections_roughTail_le.solution

end

end RH.Sections
