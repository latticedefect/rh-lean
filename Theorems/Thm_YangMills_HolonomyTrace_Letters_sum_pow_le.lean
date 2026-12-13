-- GENERATED statement from intake/raw/plans_2026-11-17/ym_gap_newer/HolonomyTrace.lean@ead650685 (whole file; commit ead650685, plans 2026-11-17/ym gap newer: HolonomyTrace) :: YangMills.HolonomyTrace.Letters.sum_pow_le
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/HolonomyTrace.lean; laid out at the pin as module Plans.Nov17.HolonomyTrace = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_HolonomyTrace_Letters_sum_pow_le
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace YangMills.HolonomyTrace.Letters

section
open Finset MeasureTheory
variable {α : Type*} [Fintype α] (L : Letters α)

/-- A sum of powers of nonnegative numbers is at most the power of the sum. -/
@[blueprint "thm:yangmills-holonomytrace-letters-sum-pow-le"]
lemma sum_pow_le {ι : Type*} (T : Finset ι) (b : ι → ℝ) (hb : ∀ i ∈ T, 0 ≤ b i) (k : ℕ) (hk : 1 ≤ k) :
    ∑ i ∈ T, b i ^ k ≤ (∑ i ∈ T, b i) ^ k := by p2m_exact_reverting @P2MW.S_YangMills_HolonomyTrace_Letters_sum_pow_le.solution

end

end YangMills.HolonomyTrace.Letters
