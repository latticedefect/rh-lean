-- GENERATED statement from intake/raw/plans_2026-11-05/line_count/Wire.lean@801b020e (whole file; commit 801b020e, Lagarias's criterion, the Poisson formula for Re xi'/xi, the zero count, the rungs, NaturalOfMeasure and the explicit-formula wire on public constants) :: abs_arcW_le_far
-- (intake copy intake/raw/plans_2026-11-05/line_count/Wire.lean; laid out at the pin as module Plans.Nov05.Wire = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit39 (Stage 2 spans; namespaces `RH.Plans.Hammer.NaturalOfMeasure` -> `RH.NaturalOfMeasure`, `RH.Plans.Hammer.HodgeOfDensity` -> `RH.HodgeOfDensity`, `RH.Plans.Hammer.DLadderMap` -> `RH.DLadderMap`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_abs_arcW_le_far
import Definitions.Def_RH_LineCount_Wire
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

section
open RH.Thesis RH.Thesis.Xi Complex Filter Topology

/-- For T > 0, T^2 < gamma^2 and |sigma - beta| ≤ 1, the Cauchy mass satisfies |arcW| ≤ 2T/(gamma^2 - T^2). -/
@[blueprint "thm:abs-arcw-le-far"]
lemma abs_arcW_le_far {σ T : ℝ} (hT : 0 < T) {u : ℂ} (hγ : T ^ 2 < u.im ^ 2) (hw : |σ - u.re| ≤ 1) :
    |arcW σ T u| ≤ 2 * T / (u.im ^ 2 - T ^ 2) := by p2m_exact_reverting @P2MW.S_abs_arcW_le_far.solution

end
