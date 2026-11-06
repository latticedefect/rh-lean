-- GENERATED statement from intake/raw/plans_2026-11-05/line_count/Wire.lean@801b020e (whole file; commit 801b020e, Lagarias's criterion, the Poisson formula for Re xi'/xi, the zero count, the rungs, NaturalOfMeasure and the explicit-formula wire on public constants) :: abs_arcW_le_inv_sq
-- (intake copy intake/raw/plans_2026-11-05/line_count/Wire.lean; laid out at the pin as module Plans.Nov05.Wire = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit39 (Stage 2 spans; namespaces `RH.Plans.Hammer.NaturalOfMeasure` -> `RH.NaturalOfMeasure`, `RH.Plans.Hammer.HodgeOfDensity` -> `RH.HodgeOfDensity`, `RH.Plans.Hammer.DLadderMap` -> `RH.DLadderMap`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_abs_arcW_le_inv_sq
import Definitions.Def_RH_LineCount_Wire
import Definitions.Def_RH_Thesis_Hadamard
import Definitions.Def_RH_Thesis_Xi
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Defs.Filter

section
open RH.Thesis RH.Thesis.Xi Complex Filter Topology

/-- For sigma in (1/2, 1) and every zero, |arcW sigma T rho| is bounded by an explicit constant depending only on T divided by |rho|^2. -/
@[blueprint "thm:abs-arcw-le-inv-sq"]
lemma abs_arcW_le_inv_sq {T : ℝ} (hT : 0 < T) {σ : ℝ} (hσ : σ ∈ Set.Ioo (1 / 2 : ℝ) 1) (u : XiZeros) :
    |arcW σ T u.val| ≤ (6 * T + Real.pi * (1 + (2 * T + 1) ^ 2)) / ‖u.val‖ ^ 2 := by p2m_exact_reverting @P2MW.S_abs_arcW_le_inv_sq.solution

end
