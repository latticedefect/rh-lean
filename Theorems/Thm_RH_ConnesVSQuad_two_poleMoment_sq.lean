-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/ArchLevy.lean@b64d42b5 (lines 1-39, 50-71, 107-599; commit b64d42b5, plans 2026-11-08/connes quadratic: ArchLevy) :: RH.ConnesVSQuad.two_poleMoment_sq
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/ArchLevy.lean; laid out at the pin as module Plans.Nov08.ConnesQuadArchLevy = config preamble + lines 1-39, 50-71, 107-599 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVSQuad_two_poleMoment_sq
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.ConnesVSQuad

section
open MeasureTheory Filter Topology RH.Thesis

/-- **The pole part as a density on `[0, log x]`**: for a window at level `x > 1`,
`2M₀(g)² = ∫₀ᴸ 2cosh(y/2) · 2A_g(y) dy`. The pole term of `weilForm` is the form of the density `2cosh(y/2)`, the
pole kernel whose Fourier-basis matrix is the hypothesis `RH.ConnesVS.SpecialQ` of `RH.ConnesVS.theorem_6_1`. -/
@[blueprint "thm:rh-connesvsquad-two-polemoment-sq"]
theorem two_poleMoment_sq {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) :
    2 * poleMoment g ^ 2 = ∫ y in (0:ℝ)..Real.log x, 2 * Real.cosh (y / 2) * (2 * autocorr g y) := by p2m_exact_reverting @P2MW.S_RH_ConnesVSQuad_two_poleMoment_sq.solution

end

end RH.ConnesVSQuad
