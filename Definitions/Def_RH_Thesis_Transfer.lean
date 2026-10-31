-- GENERATED definitions from intake/raw/plans_2026-10-31/transfer/Transfer.lean@3803807 (namespace RH.Thesis.Transfer) :: RH.Thesis.Transfer.PFLevel
-- (intake copy intake/raw/plans_2026-10-31/transfer/Transfer.lean; laid out at the pin as module Plans.Oct31.Transfer = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit12 (Stage 2 spans; namespaces `EulerProbe` -> `RH.Euler`, `ZetaPoleDoor` -> `RH.DeepRH`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Real.Basic

namespace RH.Thesis.Transfer

open RH.Thesis

/-- Photon-free positivity at one level `x`. -/
def PFLevel (x : ℝ) : Prop :=
  ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → 0 ≤ weilForm x g

end RH.Thesis.Transfer
