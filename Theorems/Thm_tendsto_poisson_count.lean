-- GENERATED statement from intake/raw/plans_2026-11-05/line_count/Wire.lean@801b020e (whole file; commit 801b020e, Lagarias's criterion, the Poisson formula for Re xi'/xi, the zero count, the rungs, NaturalOfMeasure and the explicit-formula wire on public constants) :: tendsto_poisson_count
-- (intake copy intake/raw/plans_2026-11-05/line_count/Wire.lean; laid out at the pin as module Plans.Nov05.Wire = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit39 (Stage 2 spans; namespaces `RH.Plans.Hammer.NaturalOfMeasure` -> `RH.NaturalOfMeasure`, `RH.Plans.Hammer.HodgeOfDensity` -> `RH.HodgeOfDensity`, `RH.Plans.Hammer.DLadderMap` -> `RH.DLadderMap`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_tendsto_poisson_count
import Definitions.Def_RH_LineCount_Wire
import Definitions.Def_RH_Thesis_Hadamard
import Definitions.Def_RH_Thesis_Xi
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

section
open RH.Thesis RH.Thesis.Xi Complex Filter Topology

/-- As sigma decreases to 1/2, the multiplicity-weighted Poisson (Cauchy) masses of the zeros tend to pi times the number of on-line zeros with |gamma| < T, provided no on-line zero has height exactly T. -/
@[blueprint "thm:tendsto-poisson-count"]
theorem tendsto_poisson_count {T : ℝ} (hT : 0 < T)
    (hline : ∀ u : XiZeros, u.val.re = 1 / 2 → |u.val.im| ≠ T) :
    Tendsto (fun σ => ∑' u : XiZeros, (xiDivisor u.val : ℝ) * arcW σ T u.val) (𝓝[>] (1 / 2))
      (𝓝 (Real.pi * ∑' u : XiZeros,
        if u.val.re = 1 / 2 ∧ |u.val.im| < T then (xiDivisor u.val : ℝ) else 0)) := by p2m_exact_reverting @P2MW.S_tendsto_poisson_count.solution

end
