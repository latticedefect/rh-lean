-- GENERATED statement from intake/raw/plans_2026-11-01/stitch/WidenCore.lean@17f6482 (whole file; namespaces RH.Stitch.TransferStep and RH.Stitch) :: RH.Stitch.TransferStep.transfer_step_of_widen_core
-- (intake copy intake/raw/plans_2026-11-01/stitch/WidenCore.lean; laid out at the pin as module Plans.Nov01.WidenCore = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit22 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Stitch_TransferStep_transfer_step_of_widen_core
import Definitions.Def_RH_Thesis_Transfer
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.Stitch.TransferStep

section
open RH.Thesis

/-- `transfer_step_of_core` with the core as a hypothesis: the real-variable transfer step. -/
@[blueprint "thm:rh-stitch-transferstep-transfer-step-of-widen-core"]
theorem transfer_step_of_widen_core
    (hcore : ∀ n : ℕ, 2 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
      ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g) :
    ∀ x : ℝ, 2 ≤ x → RH.Thesis.Transfer.PFLevel x →
      ∀ y : ℝ, x ≤ y → y ≤ x + 1 → RH.Thesis.Transfer.PFLevel y := by p2m_exact_reverting @P2MW.S_RH_Stitch_TransferStep_transfer_step_of_widen_core.solution

end

end RH.Stitch.TransferStep
