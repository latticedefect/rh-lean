-- GENERATED definitions from intake/raw/plans_2026-11-08/connes_quadratic/Gaps.lean@bd42e16f (whole file; commit bd42e16f, plans 2026-11-08/connes quadratic: Gaps) :: RH.ConnesVSQuad.volume_eq_haarAddCircle_one, RH.ConnesVSQuad.memLp_liftIoc_one
-- (intake copy intake/raw/plans_2026-11-08/connes_quadratic/Gaps.lean; laid out at the pin as module Plans.Nov08.ConnesQuadGaps = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.ConnesVSQuad

section
open Filter Topology Complex Matrix
open MeasureTheory AddCircle

/-- On `AddCircle 1`, Lebesgue measure is the Haar probability measure. -/
lemma volume_eq_haarAddCircle_one :
    (volume : Measure (AddCircle (1:ℝ))) = haarAddCircle := by
  rw [AddCircle.volume_eq_smul_haarAddCircle]; simp

end

end RH.ConnesVSQuad

namespace RH.ConnesVSQuad

section
open Filter Topology Complex Matrix
open MeasureTheory AddCircle

/-- The lift to `AddCircle 1` of `g ∈ L²(0, 1]` is in `L²` of the Haar measure. -/
lemma memLp_liftIoc_one {g : ℝ → ℂ} (hg : MemLp g 2 (volume.restrict (Set.Ioc 0 1))) :
    MemLp (liftIoc 1 0 g) 2 (haarAddCircle (T := 1)) := by
  have hg' : MemLp g 2 (volume.restrict (Set.Ioc (0:ℝ) (0 + 1))) := by rwa [zero_add]
  exact volume_eq_haarAddCircle_one ▸ hg'.memLp_liftIoc

end

end RH.ConnesVSQuad
