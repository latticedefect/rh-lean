-- GENERATED statement from intake/raw/plans_2026-11-15/ym_krein_pencil/TraceDoubling.lean@465cf2bf7 (whole file; commit 465cf2bf7, plans 2026-11-15/ym krein pencil: TraceDoubling) :: YangMills.TraceDoubling.delta_add_area
-- (intake copy intake/raw/plans_2026-11-15/ym_krein_pencil/TraceDoubling.lean; laid out at the pin as module Plans.Nov15.TraceDoubling = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_TraceDoubling_delta_add_area
import Definitions.Def_U64_TraceDoubling
import Mathlib.Data.Real.Basic

namespace YangMills.TraceDoubling

section
variable (L : ℕ → ℕ → ℝ)

/-- An area term cancels in `Δ`: adding `c · n · w` to `L` does not change it. -/
@[blueprint "thm:yangmills-tracedoubling-delta-add-area"]
lemma delta_add_area (c : ℝ) (n w : ℕ) :
    Δ (fun n w => L n w + c * (n : ℝ) * (w : ℝ)) n w = Δ L n w := by p2m_exact_reverting @P2MW.S_YangMills_TraceDoubling_delta_add_area.solution

end

end YangMills.TraceDoubling
