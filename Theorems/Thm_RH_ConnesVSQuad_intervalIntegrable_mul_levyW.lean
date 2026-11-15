-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean@bd42e16f (whole file; commit bd42e16f, plans 2026-11-08/connes quadratic: Prop41) :: RH.ConnesVSQuad.intervalIntegrable_mul_levyW
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean; laid out at the pin as module Plans.Nov08.ConnesQuadProp41 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVSQuad_intervalIntegrable_mul_levyW
import Definitions.Def_U63_ConnesQuadProp41
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.ConnesVSQuad

section
open MeasureTheory Real Complex

/-- `y ↦ y w(y)` is integrable on `[0, L]` for the Lévy weight: the hypothesis of `specialQ_FP`. -/
@[blueprint "thm:rh-connesvsquad-intervalintegrable-mul-levyw"]
theorem intervalIntegrable_mul_levyW {L : ℝ} (hL : 0 < L) :
    IntervalIntegrable (fun y => y * levyW y) volume 0 L := by p2m_exact_reverting @P2MW.S_RH_ConnesVSQuad_intervalIntegrable_mul_levyW.solution

end

end RH.ConnesVSQuad
