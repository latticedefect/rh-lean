-- GENERATED statement from intake/raw/plans_2026-11-14/sections/Sections.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-14/sections: Sections) :: RH.Sections.riemannHypothesis_of_dist_xi
-- (intake copy intake/raw/plans_2026-11-14/sections/Sections.lean; laid out at the pin as module Plans.Nov14.Sections = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Sections_riemannHypothesis_of_dist_xi
import Definitions.Def_U63_Sections
import Definitions.Def_RH_Thesis_Throat_Dilate
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Defs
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

/-- **The sections door.** If the distance from the Gaussian ground state `ξ` to the sections is `0` in the norm of
every strip `(a, b)` with `1/2 < a < b < 1`, then the Riemann hypothesis holds.
Proof path: the door of the sections route; its one hypothesis is that the cokernel of the sections vanishes on the
strips to the right of the critical line. -/
@[blueprint "thm:rh-sections-riemannhypothesis-of-dist-xi"]
theorem riemannHypothesis_of_dist_xi
    (h : ∀ a b : ℝ, 1 / 2 < a → a < b → b < 1 → ∀ ε : ℝ, 0 < ε →
      ∃ S ∈ sections, normSq a b (fun u => S u - xi u) < ε) : RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_Sections_riemannHypothesis_of_dist_xi.solution

end

end RH.Sections
