-- GENERATED statement from intake/raw/plans_2026-10-31/transfer/Transfer.lean@3803807 (namespace RH.Thesis.Transfer) :: RH.Thesis.Transfer.weilForm_eq_of_le
-- (intake copy intake/raw/plans_2026-10-31/transfer/Transfer.lean; laid out at the pin as module Plans.Oct31.Transfer = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit12 (Stage 2 spans; namespaces `EulerProbe` -> `RH.Euler`, `ZetaPoleDoor` -> `RH.DeepRH`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Transfer_weilForm_eq_of_le
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Real.Basic

namespace RH.Thesis.Transfer

open RH.Thesis

/-- **A window of level `y` sees no prime above `y`:** `W_x(g) = W_y(g)` for `y ≤ x`. -/
@[blueprint "thm:thesis-transfer-weilform-eq-of-le"]
lemma weilForm_eq_of_le {x y : ℝ} (hy : 1 < y) (hyx : y ≤ x) {g : ℝ → ℝ} (hg : IsWindow y g) :
    weilForm x g = weilForm y g := by p2m_exact_reverting @P2MW.S_RH_Thesis_Transfer_weilForm_eq_of_le.solution

end RH.Thesis.Transfer
