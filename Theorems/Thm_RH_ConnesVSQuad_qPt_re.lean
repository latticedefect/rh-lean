-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean@bd42e16f (whole file; commit bd42e16f, plans 2026-11-08/connes quadratic: Prop41) :: RH.ConnesVSQuad.qPt_re
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean; laid out at the pin as module Plans.Nov08.ConnesQuadProp41 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVSQuad_qPt_re
import Definitions.Def_U63_ConnesQuadProp41
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.ConnesVSQuad

section
open MeasureTheory Real Complex

/-- For `0 ≤ y ≤ L` the point kernel is real, so taking its real part loses nothing. -/
@[blueprint "thm:rh-connesvsquad-qpt-re"]
theorem qPt_re {L y : ℝ} (hL : 0 < L) (hy0 : 0 ≤ y) (hyL : y ≤ L) (m n : ℤ) :
    ((qPt L y m n).re : ℂ) = qPt L y m n := by p2m_exact_reverting @P2MW.S_RH_ConnesVSQuad_qPt_re.solution

end

end RH.ConnesVSQuad
