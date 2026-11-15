-- GENERATED statement from intake/raw/plans_2026-11-14/sections/Sections.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-14/sections: Sections) :: RH.Sections.riemannHypothesis_of_approx_xi
-- (intake copy intake/raw/plans_2026-11-14/sections/Sections.lean; laid out at the pin as module Plans.Nov14.Sections = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Sections_riemannHypothesis_of_approx_xi
import Definitions.Def_U63_Sections
import Definitions.Def_RH_Thesis_Throat_Dilate
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Sections

noncomputable section
open MeasureTheory Set Filter Asymptotics Topology RH.Thesis.Throat RH.BerryKeating RH.BerryKeating.Theta
variable {a b σ : ℝ}

/-- **The density door with the ground state as target.** If the sections approximate the Gaussian ground state `ξ`
in the norm of every strip `(a, b)` with `1/2 < a < b < 1`, then the Riemann hypothesis holds.
Proof path: the same door with the one target the record already has a Mellin transform for (`2^{1/4} Γℝ(s)/2`). -/
@[blueprint "thm:rh-sections-riemannhypothesis-of-approx-xi"]
theorem riemannHypothesis_of_approx_xi
    (happ : ∀ a b : ℝ, 1 / 2 < a → a < b → b < 1 → Approx a b xi) : RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_Sections_riemannHypothesis_of_approx_xi.solution

end

end RH.Sections
