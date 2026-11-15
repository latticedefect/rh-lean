-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean@bd42e16f (whole file; commit bd42e16f, plans 2026-11-08/connes quadratic: Prop41) :: RH.ConnesVSQuad.convStar_Ub_neg
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean; laid out at the pin as module Plans.Nov08.ConnesQuadProp41 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVSQuad_convStar_Ub_neg
import Definitions.Def_U63_ConnesQuadProp41
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.ConnesVSQuad

section
open MeasureTheory Real Complex

/-- For `0 ≤ y ≤ L`, the full-line convolution `(U_m* ∗ U_n)(−y)` is the integral over `[0, L − y]` of
`L⁻¹ exp(2πim(−y − x)/L + 2πinx/L)`: the supports of `x ↦ U_m(x + y)` and `U_n` meet in `[0, L − y]`.
This is the reflected half of the computation of the matrix of the form in Proposition 4.1. -/
@[blueprint "thm:rh-connesvsquad-convstar-ub-neg"]
theorem convStar_Ub_neg {L y : ℝ} (hL : 0 < L) (hy0 : 0 ≤ y) (hyL : y ≤ L) (m n : ℤ) :
    convStar (Ub L m) (Ub L n) (-y) =
      ∫ x in (0:ℝ)..(L - y), ((1 / L : ℝ) : ℂ) *
        Complex.exp (2 * π * Complex.I * m * (-y - x) / L + 2 * π * Complex.I * n * x / L) := by p2m_exact_reverting @P2MW.S_RH_ConnesVSQuad_convStar_Ub_neg.solution

end

end RH.ConnesVSQuad
