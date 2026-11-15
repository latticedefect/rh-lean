-- GENERATED statement from intake/raw/plans_2026-11-14/sections/Sections.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-14/sections: Sections) :: RH.Sections.riemannHypothesis_of_approx
-- (intake copy intake/raw/plans_2026-11-14/sections/Sections.lean; laid out at the pin as module Plans.Nov14.Sections = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Sections_riemannHypothesis_of_approx
import Definitions.Def_U63_Sections
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.MellinTransform
import Mathlib.Data.Complex.Basic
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

/-- **The density door.** If one function whose Mellin transform has no zero in `1/2 < Re s < 1` is approximated by the
sections in the norm of every strip `(a, b)` with `1/2 < a < b < 1`, then the Riemann hypothesis holds.
Proof path: the door of the sections route; its hypothesis is the vanishing of the cokernel of the sections on those strips. -/
@[blueprint "thm:rh-sections-riemannhypothesis-of-approx"]
theorem riemannHypothesis_of_approx (f : ℝ → ℝ)
    (hf : ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → mellin (fun u => ((f u : ℝ) : ℂ)) s ≠ 0)
    (happ : ∀ a b : ℝ, 1 / 2 < a → a < b → b < 1 → Approx a b f) : RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_Sections_riemannHypothesis_of_approx.solution

end

end RH.Sections
