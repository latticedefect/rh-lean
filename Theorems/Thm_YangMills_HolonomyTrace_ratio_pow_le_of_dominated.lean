-- GENERATED statement from intake/raw/plans_2026-11-17/ym_gap_newer/HolonomyTrace.lean@ead650685 (whole file; commit ead650685, plans 2026-11-17/ym gap newer: HolonomyTrace) :: YangMills.HolonomyTrace.ratio_pow_le_of_dominated
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/HolonomyTrace.lean; laid out at the pin as module Plans.Nov17.HolonomyTrace = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_HolonomyTrace_ratio_pow_le_of_dominated
import Definitions.Def_U64_HolonomyTrace
import Definitions.Def_U64_TraceConcentration
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace YangMills.HolonomyTrace

section
open Finset MeasureTheory
open TraceConcentration
variable {α : Type*} [Fintype α] (L : Letters α) {ι : Type*} [Fintype ι] (S : Spectrum ι)

/-- **Every other eigenvalue is small**: `(λ_j/λ₁)ⁿ ≤ 8 z n` for `z n ≤ 1/16`. -/
@[blueprint "thm:yangmills-holonomytrace-ratio-pow-le-of-dominated"]
theorem ratio_pow_le_of_dominated {n K : ℕ} (hz : L.z n ≤ 1 / 16) (h : Dominated L S n K) (j : ι)
    (hj : j ≠ S.top) : (S.lam j / S.lam S.top) ^ n ≤ 8 * L.z n := by p2m_exact_reverting @P2MW.S_YangMills_HolonomyTrace_ratio_pow_le_of_dominated.solution

end

end YangMills.HolonomyTrace
