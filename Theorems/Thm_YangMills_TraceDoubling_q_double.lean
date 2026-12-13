-- GENERATED statement from intake/raw/plans_2026-11-15/ym_krein_pencil/TraceDoubling.lean@465cf2bf7 (whole file; commit 465cf2bf7, plans 2026-11-15/ym krein pencil: TraceDoubling) :: YangMills.TraceDoubling.q_double
-- (intake copy intake/raw/plans_2026-11-15/ym_krein_pencil/TraceDoubling.lean; laid out at the pin as module Plans.Nov15.TraceDoubling = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_TraceDoubling_q_double
import Definitions.Def_U64_TraceDoubling
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace YangMills.TraceDoubling

section
variable (L : ℕ → ℕ → ℝ)

@[blueprint "thm:yangmills-tracedoubling-q-double"]
lemma q_double (n w : ℕ) :
    q L (2 * (2 * n)) w = 2 * q L (2 * n) w - 2 * p L (2 * n) w + p L (2 * n) (2 * w) := by p2m_exact_reverting @P2MW.S_YangMills_TraceDoubling_q_double.solution

end

end YangMills.TraceDoubling
