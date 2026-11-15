-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean@bd42e16f (whole file; commit bd42e16f, plans 2026-11-08/connes quadratic: Prop41) :: RH.ConnesVSQuad.specialQ_FP
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean; laid out at the pin as module Plans.Nov08.ConnesQuadProp41 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVSQuad_specialQ_FP
import Definitions.Def_U63_ConnesQuadProp41
import Definitions.Def_RH_DoorsMisc_ConnesVSFull
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Field.Basic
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

/-- **Proposition 4.1 for a finite part.** If `y ↦ y w(y)` is integrable on `[0, L]`, the matrix of
`FP_w(φ) = ∫₀ᴸ w(y)(φ(0) − φ(y)) dy` satisfies `SpecialQ` with `b n = ψ(n)` and `a n = ψ'(n)` for
`ψ(x) = FP_w(y ↦ ψ_y(x))`. This covers weights `w` that are not integrable at `0`, as the Lévy weight of the
archimedean kernel. -/
@[blueprint "thm:rh-connesvsquad-specialq-fp"]
theorem specialQ_FP {L : ℝ} (hL : 0 < L) {w : ℝ → ℝ}
    (hw : IntervalIntegrable (fun y => y * w y) volume 0 L) :
    RH.ConnesVS.SpecialQ (qFP L w) (fun n => deriv (psiFP L w) n) (fun n => psiFP L w n) := by p2m_exact_reverting @P2MW.S_RH_ConnesVSQuad_specialQ_FP.solution

end

end RH.ConnesVSQuad
