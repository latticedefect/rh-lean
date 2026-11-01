-- GENERATED statement from intake/raw/plans_2026-11-01/stitch/Stitch.lean@9c842bf (lines 1-1127 and 1163-1199: namespaces RH.Stitch.B2 and RH.Stitch.TransferStep without the hole widen_core and its users step_succ, transfer_step_of_core, RH.Stitch.base/transfer_step/riemann_hypothesis_stitched and the #print lines) :: RH.Stitch.TransferStep.weilForm_succ_eq_of_vonMangoldt_zero
-- (intake copy intake/raw/plans_2026-11-01/stitch/Stitch.lean; laid out at the pin as module Plans.Nov01.Stitch = config preamble + lines 1-1127, 1163-1199 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit22 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Stitch_TransferStep_weilForm_succ_eq_of_vonMangoldt_zero
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

namespace RH.Stitch.TransferStep

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-- (7a) If `Λ (n+1) = 0` the comb does not change for any `g`. -/
@[blueprint "thm:rh-stitch-transferstep-weilform-succ-eq-of-vonmangoldt-zero"]
theorem weilForm_succ_eq_of_vonMangoldt_zero {n : ℕ} (hΛ : Λ (n + 1) = 0) (g : ℝ → ℝ) :
    weilForm ((n : ℝ) + 1) g = weilForm (n : ℝ) g := by p2m_exact_reverting @P2MW.S_RH_Stitch_TransferStep_weilForm_succ_eq_of_vonMangoldt_zero.solution

end

end RH.Stitch.TransferStep
