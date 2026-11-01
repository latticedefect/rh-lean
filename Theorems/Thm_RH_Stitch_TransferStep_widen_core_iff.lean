-- GENERATED statement from intake/raw/plans_2026-11-01/stitch/Stitch.lean@9c842bf (lines 1-1127 and 1163-1199: namespaces RH.Stitch.B2 and RH.Stitch.TransferStep without the hole widen_core and its users step_succ, transfer_step_of_core, RH.Stitch.base/transfer_step/riemann_hypothesis_stitched and the #print lines) :: RH.Stitch.TransferStep.widen_core_iff
-- (intake copy intake/raw/plans_2026-11-01/stitch/Stitch.lean; laid out at the pin as module Plans.Nov01.Stitch = config preamble + lines 1-1127, 1163-1199 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit22 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Stitch_TransferStep_widen_core_iff
import Definitions.Def_RH_Thesis_Transfer
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.Stitch.TransferStep

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-- (7b) `widen_core` is equivalent to `PFLevel (n+1)` given `PFLevel n`'s window data: the core is exactly
photon-free positivity at level `n + 1`. -/
@[blueprint "thm:rh-stitch-transferstep-widen-core-iff"]
theorem widen_core_iff {n : ℕ} (hn : 2 ≤ n) :
    (∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g) ↔
      RH.Thesis.Transfer.PFLevel ((n : ℝ) + 1) := by p2m_exact_reverting @P2MW.S_RH_Stitch_TransferStep_widen_core_iff.solution

end

end RH.Stitch.TransferStep
