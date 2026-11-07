-- GENERATED statement from intake/raw/plans_2026-11-01/bridge_port/HalfChain.lean@fadf030c (whole file; commit fadf030c, continuation margin arithmetic and the zero-free-region tool) :: RH.Bridge.Supremum.exists_gt_supremum_sub_of_insert
-- (intake copy intake/raw/plans_2026-11-01/bridge_port/HalfChain.lean; laid out at the pin as module Plans.Nov01.BridgeHalfChain = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Bridge_Supremum_exists_gt_supremum_sub_of_insert
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.SetNotation

namespace RH.Bridge.Supremum

noncomputable section

/-- If insert a S is bounded above, ε > 0 and a ≤ sSup(insert a S) − ε, then some x in S satisfies sSup(insert a S) − ε < x. -/
@[blueprint "thm:rh-bridge-supremum-exists-gt-supremum-sub-of-insert"]
theorem exists_gt_supremum_sub_of_insert {S : Set ℝ} {a ε : ℝ}
    (hbounded : BddAbove (insert a S)) (hε : 0 < ε)
    (ha : a ≤ sSup (insert a S) - ε) :
    ∃ x ∈ S, sSup (insert a S) - ε < x := by p2m_exact_reverting @P2MW.S_RH_Bridge_Supremum_exists_gt_supremum_sub_of_insert.solution

end

end RH.Bridge.Supremum
