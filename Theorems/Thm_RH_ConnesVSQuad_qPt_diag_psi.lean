-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean@bd42e16f (whole file; commit bd42e16f, plans 2026-11-08/connes quadratic: Prop41) :: RH.ConnesVSQuad.qPt_diag_psi
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean; laid out at the pin as module Plans.Nov08.ConnesQuadProp41 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVSQuad_qPt_diag_psi
import Definitions.Def_U63_ConnesQuadProp41
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.ConnesVSQuad

section
open MeasureTheory Real Complex

/-- **Proposition 4.1, diagonal, for `D = δ_y`.** For `0 ≤ y ≤ L`, the point kernel on the diagonal is
`ψ_y'(n)`. This is the `diag` field of `SpecialQ`. -/
@[blueprint "thm:rh-connesvsquad-qpt-diag-psi"]
theorem qPt_diag_psi {L y : ℝ} (hL : 0 < L) (hy0 : 0 ≤ y) (hyL : y ≤ L) (n : ℤ) :
    qPt L y n n = ((deriv (psiDirac L y) n : ℝ) : ℂ) := by p2m_exact_reverting @P2MW.S_RH_ConnesVSQuad_qPt_diag_psi.solution

end

end RH.ConnesVSQuad
