-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean@bd42e16f (whole file; commit bd42e16f, plans 2026-11-08/connes quadratic: Prop41) :: RH.ConnesVSQuad.specialQ_qWeil
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean; laid out at the pin as module Plans.Nov08.ConnesQuadProp41 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVSQuad_specialQ_qWeil
import Definitions.Def_U63_ConnesQuadProp41
import Definitions.Def_RH_DoorsMisc_ConnesVSFull
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.ConnesVSQuad

section
open MeasureTheory Real Complex
open Matrix
open scoped ArithmeticFunction

/-- **Proposition 4.1 for the Weil kernel.** For `x > 1`, `qWeil x` satisfies `SpecialQ` with `b n = ψ(n)` and
`a n = ψ'(n)` for `ψ = psiWeil x`. This is the hypothesis `hq` of `theorem_6_1` for the Weil matrix. -/
@[blueprint "thm:rh-connesvsquad-specialq-qweil"]
theorem specialQ_qWeil {x : ℝ} (hx : 1 < x) :
    RH.ConnesVS.SpecialQ (qWeil x) (fun n => deriv (psiWeil x) n) (fun n => psiWeil x n) := by p2m_exact_reverting @P2MW.S_RH_ConnesVSQuad_specialQ_qWeil.solution

end

end RH.ConnesVSQuad
