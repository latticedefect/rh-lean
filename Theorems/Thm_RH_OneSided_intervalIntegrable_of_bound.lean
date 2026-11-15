-- GENERATED statement from intake/raw/plans_2026-11-15/one_sided_riesz/PoleReader.lean@ecb784d8 (lines 7-134; commit ecb784d8, the same door for the pole-compensated error) :: RH.OneSided.intervalIntegrable_of_bound
-- (intake copy intake/raw/plans_2026-11-15/one_sided_riesz/PoleReader.lean; laid out at the pin as module Plans.Nov15.PoleReader = config preamble + lines 7-134 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit62 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_OneSided_intervalIntegrable_of_bound
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.OneSided

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ArithmeticFunction

/-- A measurable function bounded on `(a, b]` is interval integrable. -/
@[blueprint "thm:rh-onesided-intervalintegrable-of-bound"]
lemma intervalIntegrable_of_bound {f : ℝ → ℝ} (hf : Measurable f) {a b B : ℝ} (hab : a ≤ b)
    (hB : ∀ u ∈ Ioc a b, |f u| ≤ B) : IntervalIntegrable f volume a b := by p2m_exact_reverting @P2MW.S_RH_OneSided_intervalIntegrable_of_bound.solution

end

end RH.OneSided
