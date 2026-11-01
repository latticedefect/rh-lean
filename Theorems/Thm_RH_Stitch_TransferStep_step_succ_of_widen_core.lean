-- GENERATED statement from intake/raw/plans_2026-11-01/stitch/WidenCore.lean@17f6482 (whole file; namespaces RH.Stitch.TransferStep and RH.Stitch) :: RH.Stitch.TransferStep.step_succ_of_widen_core
-- (intake copy intake/raw/plans_2026-11-01/stitch/WidenCore.lean; laid out at the pin as module Plans.Nov01.WidenCore = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit22 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Stitch_TransferStep_step_succ_of_widen_core
import Definitions.Def_RH_Thesis_Transfer
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Real.Basic

namespace RH.Stitch.TransferStep

section
open RH.Thesis

/-- `step_succ` with the core as a hypothesis: one integer step. -/
@[blueprint "thm:rh-stitch-transferstep-step-succ-of-widen-core"]
theorem step_succ_of_widen_core
    (hcore : ∀ n : ℕ, 2 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
      ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g)
    (n : ℕ) (hn : 2 ≤ n) (h : RH.Thesis.Transfer.PFLevel (n : ℝ)) :
    RH.Thesis.Transfer.PFLevel ((n : ℝ) + 1) := by p2m_exact_reverting @P2MW.S_RH_Stitch_TransferStep_step_succ_of_widen_core.solution

end

end RH.Stitch.TransferStep
