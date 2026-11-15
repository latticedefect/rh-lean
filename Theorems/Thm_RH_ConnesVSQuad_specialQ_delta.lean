-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean@bd42e16f (whole file; commit bd42e16f, plans 2026-11-08/connes quadratic: Prop41) :: RH.ConnesVSQuad.specialQ_delta
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean; laid out at the pin as module Plans.Nov08.ConnesQuadProp41 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVSQuad_specialQ_delta
import Definitions.Def_U63_ConnesQuadProp41
import Definitions.Def_RH_DoorsMisc_ConnesVSFull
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

/-- **Proposition 4.1 for one Dirac mass.** For `y ∈ [0, L]` the matrix `q_{mn} = (U_m* ∗ U_n)(y) + (U_m* ∗ U_n)(−y)`
of `D = δ_y` satisfies `SpecialQ` with `a n = ψ_y'(n)` and `b n = ψ_y(n)`. At `y = 0` this is the `δ₀` part of the
archimedean kernel. -/
@[blueprint "thm:rh-connesvsquad-specialq-delta"]
theorem specialQ_delta {L y : ℝ} (hL : 0 < L) (hy0 : 0 ≤ y) (hyL : y ≤ L) :
    RH.ConnesVS.SpecialQ (fun m n => (qPt L y m n).re) (fun n => deriv (psiDirac L y) n)
      (fun n => psiDirac L y n) := by p2m_exact_reverting @P2MW.S_RH_ConnesVSQuad_specialQ_delta.solution

end

end RH.ConnesVSQuad
