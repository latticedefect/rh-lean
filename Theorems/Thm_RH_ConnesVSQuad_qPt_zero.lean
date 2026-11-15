-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean@bd42e16f (whole file; commit bd42e16f, plans 2026-11-08/connes quadratic: Prop41) :: RH.ConnesVSQuad.qPt_zero
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean; laid out at the pin as module Plans.Nov08.ConnesQuadProp41 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVSQuad_qPt_zero
import Definitions.Def_U63_ConnesQuadProp41
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.ConnesVSQuad

section
open MeasureTheory Real Complex

/-- `D = δ_0` gives twice the inner product: the point kernel at `y = 0` is `2` on the diagonal and `0` off it.
On the path: adding `c δ_0` to `D` adds `2c` to `a` and leaves `b`, the paper's normalisation of the lowest
eigenvalue of `Q`. -/
@[blueprint "thm:rh-connesvsquad-qpt-zero"]
theorem qPt_zero {L : ℝ} (hL : 0 < L) (m n : ℤ) : qPt L 0 m n = if m = n then 2 else 0 := by p2m_exact_reverting @P2MW.S_RH_ConnesVSQuad_qPt_zero.solution

end

end RH.ConnesVSQuad
