-- GENERATED statement from intake/raw/plans_2026-10-31/transfer/Transfer.lean@3803807 (namespace RH.Thesis.Transfer) :: RH.Thesis.Transfer.photonFree_of_base_and_transfer
-- (intake copy intake/raw/plans_2026-10-31/transfer/Transfer.lean; laid out at the pin as module Plans.Oct31.Transfer = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit12 (Stage 2 spans; namespaces `EulerProbe` -> `RH.Euler`, `ZetaPoleDoor` -> `RH.DeepRH`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Transfer_photonFree_of_base_and_transfer
import Definitions.Def_RH_Thesis_Transfer
import Definitions.Def_RH_Thesis_PhotonFree
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.Thesis.Transfer

open RH.Thesis RH.Thesis.PhotonFree

/-- **Base + transfer ⇒ photon-free positivity at every level.** -/
@[blueprint "thm:thesis-transfer-photonfree-of-base-and-transfer"]
theorem photonFree_of_base_and_transfer
    (hbase : ∀ x : ℝ, 1 < x → x ≤ 2 → PFLevel x)
    (hstep : ∀ x : ℝ, 2 ≤ x → PFLevel x → ∀ y : ℝ, x ≤ y → y ≤ x + 1 → PFLevel y) :
    PhotonFreePositivity := by p2m_exact_reverting @P2MW.S_RH_Thesis_Transfer_photonFree_of_base_and_transfer.solution

end RH.Thesis.Transfer
