-- GENERATED statement from intake/raw/plans_2026-11-14/sections/SectionsGrassmann.lean@08e372a9 (whole file; commit 08e372a9, plans 2026-11-14/sections: SectionsGrassmann) :: RH.Sections.hasMellin_finset_sum
-- (intake copy intake/raw/plans_2026-11-14/sections/SectionsGrassmann.lean; laid out at the pin as module Plans.Nov14.SectionsGrassmann = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Sections_hasMellin_finset_sum
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.MellinTransform
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Sections

noncomputable section
open MeasureTheory

@[blueprint "thm:rh-sections-hasmellin-finset-sum"]
lemma hasMellin_finset_sum {ι : Type*} (t : Finset ι) (F : ι → ℝ → ℂ) (m : ι → ℂ) {s : ℂ}
    (h : ∀ i ∈ t, HasMellin (F i) s (m i)) : HasMellin (fun u => ∑ i ∈ t, F i u) s (∑ i ∈ t, m i) := by p2m_exact_reverting @P2MW.S_RH_Sections_hasMellin_finset_sum.solution

end

end RH.Sections
