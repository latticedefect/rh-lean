-- GENERATED statement from intake/raw/plans_2026-11-01/packing_mine/GeomTail.lean@fb0b6719 (whole file; commit fb0b6719, geometric ratio tail bounds (Apache-2.0 header kept)) :: RH.Thesis.PackingMine.add_two_div_add_one_le_of_le
-- (intake copy intake/raw/plans_2026-11-01/packing_mine/GeomTail.lean; laid out at the pin as module Plans.Nov01.GeomTail = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_PackingMine_add_two_div_add_one_le_of_le
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.Thesis.PackingMine

noncomputable section
open scoped BigOperators Real

/-- If `N ≤ n` then `(n + 2) / (n + 1) ≤ (N + 2) / (N + 1)` in `ℝ`. -/
@[blueprint "thm:thesis-packingmine-add-two-div-add-one-le-of-le"]
lemma add_two_div_add_one_le_of_le {N n : ℕ} (hn : N ≤ n) :
    ((n + 2 : ℝ) / (n + 1 : ℝ)) ≤ ((N + 2 : ℝ) / (N + 1 : ℝ)) := by p2m_exact_reverting @P2MW.S_RH_Thesis_PackingMine_add_two_div_add_one_le_of_le.solution

end

end RH.Thesis.PackingMine
