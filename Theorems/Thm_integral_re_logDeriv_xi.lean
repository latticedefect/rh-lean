-- GENERATED statement from intake/raw/plans_2026-11-05/line_count/Wire.lean@801b020e (whole file; commit 801b020e, Lagarias's criterion, the Poisson formula for Re xi'/xi, the zero count, the rungs, NaturalOfMeasure and the explicit-formula wire on public constants) :: integral_re_logDeriv_xi
-- (intake copy intake/raw/plans_2026-11-05/line_count/Wire.lean; laid out at the pin as module Plans.Nov05.Wire = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit39 (Stage 2 spans; namespaces `RH.Plans.Hammer.NaturalOfMeasure` -> `RH.NaturalOfMeasure`, `RH.Plans.Hammer.HodgeOfDensity` -> `RH.HodgeOfDensity`, `RH.Plans.Hammer.DLadderMap` -> `RH.DLadderMap`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_integral_re_logDeriv_xi
import Definitions.Def_RH_LineCount_Wire
import Definitions.Def_RH_Thesis_Hadamard
import Definitions.Def_RH_Thesis_Xi
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Interval.Set.UnorderedInterval
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

section
open RH.Thesis RH.Thesis.Xi Complex Filter Topology

/-- Integrated Poisson formula: on a zero-free vertical segment with sigma in (1/2, 1), the integral of Re xi'/xi over [-T, T] equals the multiplicity-weighted sum of the zeros' Cauchy masses. -/
@[blueprint "thm:integral-re-logderiv-xi"]
theorem integral_re_logDeriv_xi {σ T : ℝ} (hT : 0 < T) (hσ : σ ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (hseg : ∀ τ : ℝ, τ ∈ Set.uIcc (-T) T → xi (σ + τ * I) ≠ 0) :
    ∫ τ in (-T)..T, (logDeriv xi (σ + τ * I)).re =
      ∑' u : XiZeros, (xiDivisor u.val : ℝ) * arcW σ T u.val := by p2m_exact_reverting @P2MW.S_integral_re_logDeriv_xi.solution

end
