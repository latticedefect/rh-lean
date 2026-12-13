-- GENERATED statement from intake/raw/plans_2026-11-17/ym_gap_newer/HolonomyTrace.lean@ead650685 (whole file; commit ead650685, plans 2026-11-17/ym gap newer: HolonomyTrace) :: YangMills.HolonomyTrace.le_of_pow_le
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/HolonomyTrace.lean; laid out at the pin as module Plans.Nov17.HolonomyTrace = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_HolonomyTrace_le_of_pow_le
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace YangMills.HolonomyTrace

section
open Finset MeasureTheory
open TraceConcentration
variable {α : Type*} [Fintype α] (L : Letters α) {ι : Type*} [Fintype ι] (S : Spectrum ι)

/-- If `ρⁿ ≤ C rⁿ` at every large `n`, then `ρ ≤ r`. -/
@[blueprint "thm:yangmills-holonomytrace-le-of-pow-le"]
lemma le_of_pow_le {ρ r C : ℝ} (hr : 0 < r) (n₀ : ℕ) (h : ∀ n, n₀ ≤ n → ρ ^ n ≤ C * r ^ n) : ρ ≤ r := by p2m_exact_reverting @P2MW.S_YangMills_HolonomyTrace_le_of_pow_le.solution

end

end YangMills.HolonomyTrace
