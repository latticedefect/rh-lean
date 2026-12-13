-- GENERATED statement from intake/raw/plans_2026-11-17/ym_gap_newer/HolonomyTrace.lean@ead650685 (whole file; commit ead650685, plans 2026-11-17/ym gap newer: HolonomyTrace) :: YangMills.HolonomyTrace.ratio_le_max_letter
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/HolonomyTrace.lean; laid out at the pin as module Plans.Nov17.HolonomyTrace = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_HolonomyTrace_ratio_le_max_letter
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

/-- **The gap is the lowest letter energy.** If every letter weight is at most `r < 1`, a spectrum whose trace is
dominated at every large period has `λ_j/λ₁ ≤ r` off the top. -/
@[blueprint "thm:yangmills-holonomytrace-ratio-le-max-letter"]
theorem ratio_le_max_letter {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hx : ∀ a, L.x a ≤ r) (n₀ : ℕ)
    (hdom : ∀ n, n₀ ≤ n → ∃ K, Dominated L S n K) (j : ι) (hj : j ≠ S.top) :
    S.lam j / S.lam S.top ≤ r := by p2m_exact_reverting @P2MW.S_YangMills_HolonomyTrace_ratio_le_max_letter.solution

end

end YangMills.HolonomyTrace
