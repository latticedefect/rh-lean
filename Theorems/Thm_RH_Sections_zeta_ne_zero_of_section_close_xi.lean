-- GENERATED statement from intake/raw/plans_2026-11-14/sections/Sections.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-14/sections: Sections) :: RH.Sections.zeta_ne_zero_of_section_close_xi
-- (intake copy intake/raw/plans_2026-11-14/sections/Sections.lean; laid out at the pin as module Plans.Nov14.Sections = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Sections_zeta_ne_zero_of_section_close_xi
import Definitions.Def_U63_Sections
import Definitions.Def_RH_Thesis_Throat_Dilate
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Sections

noncomputable section
open MeasureTheory Set Filter Asymptotics Topology RH.Thesis.Throat RH.BerryKeating RH.BerryKeating.Theta
variable {a b σ : ℝ}

/-- **The certificate form with the ground state.** For `0 < a < Re s < b < 1`: one section `S` with
`(1/(2(σ−a)) + 1/(2(b−σ))) · ‖S − ξ‖² < |2^{1/4} Γℝ(s)/2|²` proves `ζ(s) ≠ 0`.
Proof path: the sections route's finite test at a point; no hypothesis beyond the inequality between two numbers. -/
@[blueprint "thm:rh-sections-zeta-ne-zero-of-section-close-xi"]
theorem zeta_ne_zero_of_section_close_xi {s : ℂ} (ha0 : 0 < a) (ha : a < s.re) (hb : s.re < b) (hb1 : b < 1)
    {S : ℝ → ℝ} (hS : S ∈ sections)
    (hlt : mass a b s.re * normSq a b (fun u => S u - xi u)
      < ‖((2 ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (Complex.Gammaℝ s / 2)‖ ^ 2) : riemannZeta s ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Sections_zeta_ne_zero_of_section_close_xi.solution

end

end RH.Sections
