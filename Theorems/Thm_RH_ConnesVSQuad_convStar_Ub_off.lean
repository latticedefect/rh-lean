-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean@bd42e16f (whole file; commit bd42e16f, plans 2026-11-08/connes quadratic: Prop41) :: RH.ConnesVSQuad.convStar_Ub_off
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean; laid out at the pin as module Plans.Nov08.ConnesQuadProp41 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVSQuad_convStar_Ub_off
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

/-- For `0 ≤ y ≤ L` and `m ≠ n`: `(U_m* ∗ U_n)(y) = (exp(2πimy/L) − exp(2πiny/L))/(2πi(n − m))`. -/
@[blueprint "thm:rh-connesvsquad-convstar-ub-off"]
theorem convStar_Ub_off {L y : ℝ} (hL : 0 < L) (hy0 : 0 ≤ y) (hyL : y ≤ L) {m n : ℤ}
    (hmn : m ≠ n) :
    convStar (Ub L m) (Ub L n) y =
      (Complex.exp (2 * π * Complex.I * m * y / L) - Complex.exp (2 * π * Complex.I * n * y / L)) /
        (2 * π * Complex.I * (n - m)) := by p2m_exact_reverting @P2MW.S_RH_ConnesVSQuad_convStar_Ub_off.solution

end

end RH.ConnesVSQuad
