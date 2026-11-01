-- GENERATED statement from intake/raw/plans_2026-11-01/stitch/Stitch.lean@9c842bf (lines 1-1127 and 1163-1199: namespaces RH.Stitch.B2 and RH.Stitch.TransferStep without the hole widen_core and its users step_succ, transfer_step_of_core, RH.Stitch.base/transfer_step/riemann_hypothesis_stitched and the #print lines) :: RH.Stitch.B2.photonFree_le_two
-- (intake copy intake/raw/plans_2026-11-01/stitch/Stitch.lean; laid out at the pin as module Plans.Nov01.Stitch = config preamble + lines 1-1127, 1163-1199 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit22 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Stitch_B2_photonFree_le_two
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Stitch.B2

section
open MeasureTheory Set Real
open RH.Thesis
open RH.Thesis

/-- **Photon-free positivity at every level `1 < x ≤ 2`.** -/
@[blueprint "thm:rh-stitch-b2-photonfree-le-two"]
theorem photonFree_le_two : ∀ x : ℝ, 1 < x → x ≤ 2 →
    ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → 0 ≤ weilForm x g := by p2m_exact_reverting @P2MW.S_RH_Stitch_B2_photonFree_le_two.solution

end

end RH.Stitch.B2
