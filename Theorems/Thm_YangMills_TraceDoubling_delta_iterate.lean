-- GENERATED statement from intake/raw/plans_2026-11-15/ym_krein_pencil/TraceDoubling.lean@465cf2bf7 (whole file; commit 465cf2bf7, plans 2026-11-15/ym krein pencil: TraceDoubling) :: YangMills.TraceDoubling.delta_iterate
-- (intake copy intake/raw/plans_2026-11-15/ym_krein_pencil/TraceDoubling.lean; laid out at the pin as module Plans.Nov15.TraceDoubling = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_TraceDoubling_delta_iterate
import Definitions.Def_U64_TraceDoubling
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace YangMills.TraceDoubling

section
variable (L : ℕ → ℕ → ℝ)
variable {L}

/-- **Repeated doubling.** If the defect at one box is at most `2⁻¹⁰`, it decreases doubly exponentially along the
doublings of the box. -/
@[blueprint "thm:yangmills-tracedoubling-delta-iterate"]
theorem delta_iterate (h : Positivity L) (n w : ℕ) (hΔ : Δ L n w ≤ 1 / 1024) (k : ℕ) :
    Δ L (2 ^ k * n) (2 ^ k * w) ≤ 1 / 64 * (1 / 2 : ℝ) ^ (2 ^ k) := by p2m_exact_reverting @P2MW.S_YangMills_TraceDoubling_delta_iterate.solution

end

end YangMills.TraceDoubling
