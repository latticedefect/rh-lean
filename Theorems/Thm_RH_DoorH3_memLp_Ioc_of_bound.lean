-- GENERATED statement from intake/raw/plans_2026-11-12/door_h3_level_two/Fourier.lean@18a87634 (whole file; commit 18a87634, plans 2026-11-12/door h3 level two: Fourier) :: RH.DoorH3.memLp_Ioc_of_bound
-- (intake copy intake/raw/plans_2026-11-12/door_h3_level_two/Fourier.lean; laid out at the pin as module Plans.Nov12.Fourier = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorH3_memLp_Ioc_of_bound
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.DoorH3

noncomputable section
open MeasureTheory Complex
open scoped ComplexConjugate

/-- A bounded, a.e.-strongly measurable function is square-integrable on `(a, b]`. -/
@[blueprint "thm:rh-doorh3-memlp-ioc-of-bound"]
lemma memLp_Ioc_of_bound {f : ℝ → ℂ} (hm : AEStronglyMeasurable f volume) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C)
    (a b : ℝ) : MemLp f 2 (volume.restrict (Set.Ioc a b)) := by p2m_exact_reverting @P2MW.S_RH_DoorH3_memLp_Ioc_of_bound.solution

end

end RH.DoorH3
