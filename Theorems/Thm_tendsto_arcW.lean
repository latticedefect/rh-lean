-- GENERATED statement from intake/raw/plans_2026-11-05/line_count/Wire.lean@801b020e (whole file; commit 801b020e, Lagarias's criterion, the Poisson formula for Re xi'/xi, the zero count, the rungs, NaturalOfMeasure and the explicit-formula wire on public constants) :: tendsto_arcW
-- (intake copy intake/raw/plans_2026-11-05/line_count/Wire.lean; laid out at the pin as module Plans.Nov05.Wire = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit39 (Stage 2 spans; namespaces `RH.Plans.Hammer.NaturalOfMeasure` -> `RH.NaturalOfMeasure`, `RH.Plans.Hammer.HodgeOfDensity` -> `RH.HodgeOfDensity`, `RH.Plans.Hammer.DLadderMap` -> `RH.DLadderMap`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_tendsto_arcW
import Definitions.Def_RH_LineCount_Wire
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

section
open RH.Thesis RH.Thesis.Xi Complex Filter Topology

/-- As sigma decreases to 1/2, a zero's Cauchy mass tends to pi if on the line with |gamma| < T, 0 if on the line with |gamma| > T, and to its value at 1/2 if off the line. -/
@[blueprint "thm:tendsto-arcw"]
lemma tendsto_arcW {T : ℝ} (hT : 0 < T) (u : ℂ) (hline : u.re = 1 / 2 → |u.im| ≠ T) :
    Tendsto (fun σ => arcW σ T u) (𝓝[>] (1 / 2)) (𝓝 (arcLim T u)) := by p2m_exact_reverting @P2MW.S_tendsto_arcW.solution

end
