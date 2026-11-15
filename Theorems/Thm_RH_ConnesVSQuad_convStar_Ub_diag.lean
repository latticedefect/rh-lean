-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean@bd42e16f (whole file; commit bd42e16f, plans 2026-11-08/connes quadratic: Prop41) :: RH.ConnesVSQuad.convStar_Ub_diag
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean; laid out at the pin as module Plans.Nov08.ConnesQuadProp41 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVSQuad_convStar_Ub_diag
import Definitions.Def_U63_ConnesQuadProp41
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.ConnesVSQuad

section
open MeasureTheory Real Complex

/-- For `0 ≤ y ≤ L`: `(U_n* ∗ U_n)(y) = (1 − y/L) exp(2πiny/L)`. -/
@[blueprint "thm:rh-connesvsquad-convstar-ub-diag"]
theorem convStar_Ub_diag {L y : ℝ} (hL : 0 < L) (hy0 : 0 ≤ y) (hyL : y ≤ L) (n : ℤ) :
    convStar (Ub L n) (Ub L n) y = ((1 - y / L : ℝ) : ℂ) * Complex.exp (2 * π * Complex.I * n * y / L) := by p2m_exact_reverting @P2MW.S_RH_ConnesVSQuad_convStar_Ub_diag.solution

end

end RH.ConnesVSQuad
