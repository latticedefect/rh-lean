-- GENERATED statement from intake/raw/plans_2026-11-14/sections/SectionsGrassmann.lean@08e372a9 (whole file; commit 08e372a9, plans 2026-11-14/sections: SectionsGrassmann) :: RH.Sections.hasMellin_grass
-- (intake copy intake/raw/plans_2026-11-14/sections/SectionsGrassmann.lean; laid out at the pin as module Plans.Nov14.SectionsGrassmann = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Sections_hasMellin_grass
import Definitions.Def_U63_SectionsGrassmann
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Sections

noncomputable section
open MeasureTheory RH.Thesis.Throat

/-- **The determinant's Mellin transform is the Euler product's inverse factor.** If `f` has Mellin transform `m` at `s`,
then `grass S f` has Mellin transform `∏_{p ∈ S}(1 − p^{−s}) · m` there.
Proof path: on Mellin transforms the Grassmann determinant is the finite Euler product `∏(1 − p^{−s})`. -/
@[blueprint "thm:rh-sections-hasmellin-grass"]
theorem hasMellin_grass (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {f : ℝ → ℝ} {s m : ℂ}
    (hf : HasMellin (fun u => ((f u : ℝ) : ℂ)) s m) :
    HasMellin (fun u => ((grass S f u : ℝ) : ℂ)) s ((∏ p ∈ S, (1 - ((p : ℕ) : ℂ) ^ (-s))) * m) := by p2m_exact_reverting @P2MW.S_RH_Sections_hasMellin_grass.solution

end

end RH.Sections
