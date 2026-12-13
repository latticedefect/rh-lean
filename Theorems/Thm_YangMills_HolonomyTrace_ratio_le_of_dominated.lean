-- GENERATED statement from intake/raw/plans_2026-11-17/ym_gap_newer/HolonomyTrace.lean@ead650685 (whole file; commit ead650685, plans 2026-11-17/ym gap newer: HolonomyTrace) :: YangMills.HolonomyTrace.ratio_le_of_dominated
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/HolonomyTrace.lean; laid out at the pin as module Plans.Nov17.HolonomyTrace = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_HolonomyTrace_ratio_le_of_dominated
import Definitions.Def_U64_HolonomyTrace
import Definitions.Def_U64_TraceConcentration
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace YangMills.HolonomyTrace

section
open Finset MeasureTheory
open TraceConcentration
variable {α : Type*} [Fintype α] (L : Letters α) {ι : Type*} [Fintype ι] (S : Spectrum ι)

/-- **A trace dominated by a confined holonomy integral has a gap equal to the lowest letter energy.** If the
letter function is at most `C rⁿ` with `0 < r < 1`, and at every large time period the trace of the spectrum is
dominated by the confined partition function (with some number of windings), then every eigenvalue other than
the largest is at most `r` times it. -/
@[blueprint "thm:yangmills-holonomytrace-ratio-le-of-dominated"]
theorem ratio_le_of_dominated {r C : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hzb : ∀ n, 1 ≤ n → L.z n ≤ C * r ^ n) (n₀ : ℕ) (hdom : ∀ n, n₀ ≤ n → ∃ K, Dominated L S n K)
    (j : ι) (hj : j ≠ S.top) : S.lam j / S.lam S.top ≤ r := by p2m_exact_reverting @P2MW.S_YangMills_HolonomyTrace_ratio_le_of_dominated.solution

end

end YangMills.HolonomyTrace
