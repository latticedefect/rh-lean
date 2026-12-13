-- GENERATED statement from intake/raw/plans_2026-11-15/ym_krein_pencil/TraceDoubling.lean@465cf2bf7 (whole file; commit 465cf2bf7, plans 2026-11-15/ym krein pencil: TraceDoubling) :: YangMills.TraceDoubling.gap_of_delta
-- (intake copy intake/raw/plans_2026-11-15/ym_krein_pencil/TraceDoubling.lean; laid out at the pin as module Plans.Nov15.TraceDoubling = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_TraceDoubling_gap_of_delta
import Definitions.Def_U64_TraceDoubling
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace YangMills.TraceDoubling

section
variable (L : ℕ → ℕ → ℝ)
variable {L}

/-- **The gap at every larger volume.** Let `r w` be the ratio of the second to the first eigenvalue of the
transfer operator at spatial period `w`, with `r w ^ n ≤ 2 p L n w` whenever `p L n w ≤ 1/4`. If the defect of the
square box of side `n` is at most `2⁻¹⁰`, then `r (2ᵏn) ≤ exp(−log 2 / n)` for every `k`. -/
@[blueprint "thm:yangmills-tracedoubling-gap-of-delta"]
theorem gap_of_delta (h : Positivity L) (r : ℕ → ℝ) (hr0 : ∀ w, 0 ≤ r w)
    (hr : ∀ n w, p L n w ≤ 1 / 4 → r w ^ n ≤ 2 * p L n w) (n : ℕ) (hn : 0 < n)
    (hΔ : Δ L n n ≤ 1 / 1024) (k : ℕ) :
    r (2 ^ k * n) ≤ Real.exp (-Real.log 2 / n) := by p2m_exact_reverting @P2MW.S_YangMills_TraceDoubling_gap_of_delta.solution

end

end YangMills.TraceDoubling
