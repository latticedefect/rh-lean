-- GENERATED statement from intake/raw/plans_2026-11-01/stitch/Stitch.lean@9c842bf (lines 1-1127 and 1163-1199: namespaces RH.Stitch.B2 and RH.Stitch.TransferStep without the hole widen_core and its users step_succ, transfer_step_of_core, RH.Stitch.base/transfer_step/riemann_hypothesis_stitched and the #print lines) :: RH.Stitch.TransferStep.widen_core_of_step
-- (intake copy intake/raw/plans_2026-11-01/stitch/Stitch.lean; laid out at the pin as module Plans.Nov01.Stitch = config preamble + lines 1-1127, 1163-1199 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit22 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Stitch_TransferStep_widen_core_of_step
import Definitions.Def_RH_Thesis_Transfer
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.Stitch.TransferStep

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-- (6) Converse: the step at the integers `x = n`, `y = n + 1` gives `widen_core`. -/
@[blueprint "thm:rh-stitch-transferstep-widen-core-of-step"]
theorem widen_core_of_step
    (hstep : ∀ x : ℝ, 2 ≤ x → RH.Thesis.Transfer.PFLevel x →
      ∀ y : ℝ, x ≤ y → y ≤ x + 1 → RH.Thesis.Transfer.PFLevel y) :
    ∀ n : ℕ, 2 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
      ∀ g : ℝ → ℝ, RH.Thesis.IsWindow ((n : ℝ) + 1) g → RH.Thesis.poleMoment g = 0 →
        0 ≤ RH.Thesis.weilForm (n : ℝ) g := by p2m_exact_reverting @P2MW.S_RH_Stitch_TransferStep_widen_core_of_step.solution

end

end RH.Stitch.TransferStep
