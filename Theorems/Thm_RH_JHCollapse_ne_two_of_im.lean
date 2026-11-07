-- GENERATED statement from intake/raw/plans_2026-11-05/dimension_collapse/JensenHardyCollapse.lean@60ba0859 (lines 1-2648, 2668-2672, 2730-2788; commit 60ba0859, the Jensen-polynomial / Turan route and Hardy wired into the dimension collapse (lines 2649-2667, the three open declarations, and 2673-2729, the copy of the DimensionCollapse module, are cut)) :: RH.JHCollapse.ne_two_of_im
-- (intake copy intake/raw/plans_2026-11-05/dimension_collapse/JensenHardyCollapse.lean; laid out at the pin as module Plans.Nov05.JensenHardyCollapse = config preamble + lines 1-2648, 2668-2672, 2730-2788 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_JHCollapse_ne_two_of_im
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.JHCollapse

section

/-- If `s.im != 0` then `s != 2`. Proof path: rh_iff_e8Lines (RH is equivalent to E8Lines) — an elementary fact (a number with nonzero imaginary part is not 2) used in wiring Jensen hyperbolicity and Hardy's theorem into the dimension-collapse line statements. -/
@[blueprint "thm:rh-jhcollapse-ne-two-of-im"]
lemma ne_two_of_im {s : ℂ} (h : s.im ≠ 0) : s ≠ 2 := by p2m_exact_reverting @P2MW.S_RH_JHCollapse_ne_two_of_im.solution

end

end RH.JHCollapse
