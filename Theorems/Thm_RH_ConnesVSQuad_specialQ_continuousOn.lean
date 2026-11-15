-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean@bd42e16f (whole file; commit bd42e16f, plans 2026-11-08/connes quadratic: Prop41) :: RH.ConnesVSQuad.specialQ_continuousOn
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean; laid out at the pin as module Plans.Nov08.ConnesQuadProp41 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVSQuad_specialQ_continuousOn
import Definitions.Def_U63_ConnesQuadProp41
import Definitions.Def_RH_DoorsMisc_ConnesVSFull
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.ConnesVSQuad

section
open MeasureTheory Real Complex

/-- **Proposition 4.1 for a continuous density.** The case of `specialQ_density` with `D` continuous on `[0, L]`. -/
@[blueprint "thm:rh-connesvsquad-specialq-continuouson"]
theorem specialQ_continuousOn {L : ℝ} (hL : 0 < L) {D : ℝ → ℝ} (hD : ContinuousOn D (Set.Icc 0 L)) :
    RH.ConnesVS.SpecialQ (qDensity L D) (fun n => deriv (psiDensity L D) n)
      (fun n => psiDensity L D n) := by p2m_exact_reverting @P2MW.S_RH_ConnesVSQuad_specialQ_continuousOn.solution

end

end RH.ConnesVSQuad
