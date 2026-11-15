-- GENERATED statement from intake/raw/plans_2026-11-14/sections/Sections.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-14/sections: Sections) :: RH.Sections.zeta_ne_zero_of_close
-- (intake copy intake/raw/plans_2026-11-14/sections/Sections.lean; laid out at the pin as module Plans.Nov14.Sections = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Sections_zeta_ne_zero_of_close
import Definitions.Def_U63_Sections
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Normed.Group.Defs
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
variable {a b σ : ℝ}

/-- **The door with one section.** For a strip `(a, b) ⊆ (0, 1)` and a point `s` of it: if some section `S` is so close
to `f` that `(1/(2(σ−a)) + 1/(2(b−σ))) · ‖S − f‖² < |𝓜f(s)|²`, then `ζ(s) ≠ 0`.
Proof path: a zero of `ζ` in the strip is a functional of norm at most the square root of the mass that kills every
section, so its value on `f` is at most that multiple of the distance from `f` to the sections. -/
@[blueprint "thm:rh-sections-zeta-ne-zero-of-close"]
theorem zeta_ne_zero_of_close {s : ℂ} (ha0 : 0 ≤ a) (ha : a < s.re) (hb : s.re < b) (hb1 : b ≤ 1) {f S : ℝ → ℝ}
    (hS : S ∈ sections) (hfin : FiniteNorm a b (fun u => S u - f u))
    (hlt : mass a b s.re * normSq a b (fun u => S u - f u) < ‖mellin (fun u => ((f u : ℝ) : ℂ)) s‖ ^ 2) :
    riemannZeta s ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Sections_zeta_ne_zero_of_close.solution

end

end RH.Sections
