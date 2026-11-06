-- GENERATED statement from intake/raw/plans_2026-11-05/line_count/Wire.lean@801b020e (whole file; commit 801b020e, Lagarias's criterion, the Poisson formula for Re xi'/xi, the zero count, the rungs, NaturalOfMeasure and the explicit-formula wire on public constants) :: tendsto_div_nhdsGT_half_neg
-- (intake copy intake/raw/plans_2026-11-05/line_count/Wire.lean; laid out at the pin as module Plans.Nov05.Wire = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit39 (Stage 2 spans; namespaces `RH.Plans.Hammer.NaturalOfMeasure` -> `RH.NaturalOfMeasure`, `RH.Plans.Hammer.HodgeOfDensity` -> `RH.HodgeOfDensity`, `RH.Plans.Hammer.DLadderMap` -> `RH.DLadderMap`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_tendsto_div_nhdsGT_half_neg
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

section
open Complex Filter Topology

/-- `tendsto_div_nhdsGT_half_neg` states that for `c < 0`, `c/(σ − 1/2) → −∞` as `σ → (1/2)⁺`. -/
@[blueprint "thm:tendsto-div-nhdsgt-half-neg"]
lemma tendsto_div_nhdsGT_half_neg {c : ℝ} (hc : c < 0) :
    Tendsto (fun σ : ℝ => c / (σ - 1 / 2)) (𝓝[>] (1 / 2)) atBot := by p2m_exact_reverting @P2MW.S_tendsto_div_nhdsGT_half_neg.solution

end
