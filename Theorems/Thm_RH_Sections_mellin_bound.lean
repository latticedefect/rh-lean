-- GENERATED statement from intake/raw/plans_2026-11-14/sections/Sections.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-14/sections: Sections) :: RH.Sections.mellin_bound
-- (intake copy intake/raw/plans_2026-11-14/sections/Sections.lean; laid out at the pin as module Plans.Nov14.Sections = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Sections_mellin_bound
import Definitions.Def_U63_Sections
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Sections

noncomputable section
open MeasureTheory Set Filter Asymptotics Topology RH.Thesis.Throat RH.BerryKeating RH.BerryKeating.Theta
variable {a b σ : ℝ}

/-- **Mellin evaluation is continuous in the norm of the strip.** For `a < Re s < b` and `f` of finite norm, the Mellin
transform of `f` converges at `s` and `|𝓜f(s)|² ≤ (1/(2(σ−a)) + 1/(2(b−σ))) · ∫₀^∞ f² w`.
Proof path: turns approximation in the norm into convergence of Mellin transforms at a point of the strip. -/
@[blueprint "thm:rh-sections-mellin-bound"]
theorem mellin_bound {s : ℂ} (ha : a < s.re) (hb : s.re < b) {f : ℝ → ℝ} (hf : FiniteNorm a b f) :
    MellinConvergent (fun u => ((f u : ℝ) : ℂ)) s ∧
      ‖mellin (fun u => ((f u : ℝ) : ℂ)) s‖ ^ 2 ≤ mass a b s.re * normSq a b f := by p2m_exact_reverting @P2MW.S_RH_Sections_mellin_bound.solution

end

end RH.Sections
