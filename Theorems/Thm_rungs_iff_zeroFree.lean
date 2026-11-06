-- GENERATED statement from intake/raw/plans_2026-11-05/line_count/Wire.lean@801b020e (whole file; commit 801b020e, Lagarias's criterion, the Poisson formula for Re xi'/xi, the zero count, the rungs, NaturalOfMeasure and the explicit-formula wire on public constants) :: rungs_iff_zeroFree
-- (intake copy intake/raw/plans_2026-11-05/line_count/Wire.lean; laid out at the pin as module Plans.Nov05.Wire = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit39 (Stage 2 spans; namespaces `RH.Plans.Hammer.NaturalOfMeasure` -> `RH.NaturalOfMeasure`, `RH.Plans.Hammer.HodgeOfDensity` -> `RH.HodgeOfDensity`, `RH.Plans.Hammer.DLadderMap` -> `RH.DLadderMap`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_rungs_iff_zeroFree
import Definitions.Def_RH_LineCount_Wire
import Definitions.Def_RH_Thesis_Hadamard
import Definitions.Def_RH_Thesis_Xi
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

section
open RH.Thesis RH.Thesis.Xi Complex Filter Topology

/-- `rungs_iff_zeroFree` states that for `2 ≤ D ≤ 4`, `RungDefinite D'` holds for all `D' ∈ (D, 4]` iff every zero `u` of `xi` has `u.val.re ≤ D/4`. -/
@[blueprint "thm:rungs-iff-zerofree"]
theorem rungs_iff_zeroFree {D : ℝ} (h2 : 2 ≤ D) (h4 : D ≤ 4) :
    (∀ D' : ℝ, D < D' → D' ≤ 4 → RungDefinite D') ↔ ∀ u : XiZeros, u.val.re ≤ D / 4 := by p2m_exact_reverting @P2MW.S_rungs_iff_zeroFree.solution

end
