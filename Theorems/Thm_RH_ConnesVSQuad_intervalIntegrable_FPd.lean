-- GENERATED statement from intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean@bd42e16f (whole file; commit bd42e16f, plans 2026-11-08/connes quadratic: Prop41) :: RH.ConnesVSQuad.intervalIntegrable_FPd
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean; laid out at the pin as module Plans.Nov08.ConnesQuadProp41 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVSQuad_intervalIntegrable_FPd
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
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

@[blueprint "thm:rh-connesvsquad-intervalintegrable-fpd"]
lemma intervalIntegrable_FPd {L : ℝ} (hL : 0 < L) {w : ℝ → ℝ}
    (hw : IntervalIntegrable (fun y => y * w y) volume 0 L) (x : ℝ) :
    IntervalIntegrable (fun y => w y * (2 * Real.cos (2 * π * x) -
      2 * (1 - y / L) * Real.cos (2 * π * x * (1 - y / L)))) volume 0 L := by p2m_exact_reverting @P2MW.S_RH_ConnesVSQuad_intervalIntegrable_FPd.solution

end

end RH.ConnesVSQuad
