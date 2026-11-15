-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean@bd42e16f (whole file; commit bd42e16f, plans 2026-11-08/connes quadratic: Prop41) :: RH.ConnesVSQuad.qPt_off_psi
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean; laid out at the pin as module Plans.Nov08.ConnesQuadProp41 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVSQuad_qPt_off_psi
import Definitions.Def_U63_ConnesQuadProp41
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.ConnesVSQuad

section
open MeasureTheory Real Complex

/-- **Proposition 4.1, off-diagonal, for `D = δ_y`.** For `0 ≤ y ≤ L` and `m ≠ n`, the point kernel is
the divided difference `(ψ_y(m) − ψ_y(n))/(m − n)`. This is the `off` field of `SpecialQ`. -/
@[blueprint "thm:rh-connesvsquad-qpt-off-psi"]
theorem qPt_off_psi {L y : ℝ} (hL : 0 < L) (hy0 : 0 ≤ y) (hyL : y ≤ L) {m n : ℤ} (hmn : m ≠ n) :
    qPt L y m n = (((psiDirac L y m - psiDirac L y n) / ((m : ℝ) - n) : ℝ) : ℂ) := by p2m_exact_reverting @P2MW.S_RH_ConnesVSQuad_qPt_off_psi.solution

end

end RH.ConnesVSQuad
