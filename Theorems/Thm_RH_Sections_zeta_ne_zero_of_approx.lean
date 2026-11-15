-- GENERATED statement from intake/raw/plans_2026-11-14/sections/Sections.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-14/sections: Sections) :: RH.Sections.zeta_ne_zero_of_approx
-- (intake copy intake/raw/plans_2026-11-14/sections/Sections.lean; laid out at the pin as module Plans.Nov14.Sections = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Sections_zeta_ne_zero_of_approx
import Definitions.Def_U63_Sections
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.MellinTransform
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Sections

noncomputable section
open MeasureTheory Set Filter Asymptotics Topology RH.Thesis.Throat RH.BerryKeating RH.BerryKeating.Theta
variable {a b σ : ℝ}

/-- **The density door at a point.** If the sections approximate, in the norm of a strip `(a, b) ⊆ (0, 1)`, a function
whose Mellin transform does not vanish at a point `s` of the strip, then `ζ(s) ≠ 0`.
Proof path: the one-section door with a section close enough. -/
@[blueprint "thm:rh-sections-zeta-ne-zero-of-approx"]
theorem zeta_ne_zero_of_approx {s : ℂ} (ha0 : 0 ≤ a) (ha : a < s.re) (hb : s.re < b) (hb1 : b ≤ 1) {f : ℝ → ℝ}
    (hfm : mellin (fun u => ((f u : ℝ) : ℂ)) s ≠ 0) (happ : Approx a b f) : riemannZeta s ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Sections_zeta_ne_zero_of_approx.solution

end

end RH.Sections
