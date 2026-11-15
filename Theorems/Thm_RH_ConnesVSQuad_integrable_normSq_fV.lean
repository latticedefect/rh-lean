-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean@bd42e16f (whole file; commit bd42e16f, plans 2026-11-08/connes quadratic: Prop41) :: RH.ConnesVSQuad.integrable_normSq_fV
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean; laid out at the pin as module Plans.Nov08.ConnesQuadProp41 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVSQuad_integrable_normSq_fV
import Definitions.Def_U63_ConnesQuadProp41
import Definitions.Def_RH_DoorsMisc_ConnesVSFull
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.ConnesVSQuad

section
open MeasureTheory Real Complex
open Matrix
open scoped ArithmeticFunction

@[blueprint "thm:rh-connesvsquad-integrable-normsq-fv"]
lemma integrable_normSq_fV {L : ℝ} (hL : 0 < L) {N : ℕ} (v : RH.ConnesVS.Idx N → ℝ) :
    Integrable fun x => ‖fV L v x‖ ^ 2 := by p2m_exact_reverting @P2MW.S_RH_ConnesVSQuad_integrable_normSq_fV.solution

end

end RH.ConnesVSQuad
