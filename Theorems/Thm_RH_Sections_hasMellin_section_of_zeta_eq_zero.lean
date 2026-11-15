-- GENERATED statement from intake/raw/plans_2026-11-14/sections/Sections.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-14/sections: Sections) :: RH.Sections.hasMellin_section_of_zeta_eq_zero
-- (intake copy intake/raw/plans_2026-11-14/sections/Sections.lean; laid out at the pin as module Plans.Nov14.Sections = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Sections_hasMellin_section_of_zeta_eq_zero
import Definitions.Def_U63_Sections
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.MellinTransform
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Sections

noncomputable section
open MeasureTheory Set Filter Asymptotics Topology RH.Thesis.Throat RH.BerryKeating RH.BerryKeating.Theta

/-- At a zero of `ζ` in the critical strip every section has a convergent Mellin transform, equal to `0`.
Proof path: the Mellin evaluation at a zero annihilates the sections, which is what the density door uses. -/
@[blueprint "thm:rh-sections-hasmellin-section-of-zeta-eq-zero"]
theorem hasMellin_section_of_zeta_eq_zero {S : ℝ → ℝ} (hS : S ∈ sections) {s : ℂ} (h0 : 0 < s.re)
    (h1 : s.re < 1) (hz : riemannZeta s = 0) : HasMellin (fun u => ((S u : ℝ) : ℂ)) s 0 := by p2m_exact_reverting @P2MW.S_RH_Sections_hasMellin_section_of_zeta_eq_zero.solution

end

end RH.Sections
