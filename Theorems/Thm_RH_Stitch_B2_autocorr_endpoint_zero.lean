-- GENERATED statement from intake/raw/plans_2026-11-01/stitch/Stitch.lean@9c842bf (lines 1-1127 and 1163-1199: namespaces RH.Stitch.B2 and RH.Stitch.TransferStep without the hole widen_core and its users step_succ, transfer_step_of_core, RH.Stitch.base/transfer_step/riemann_hypothesis_stitched and the #print lines) :: RH.Stitch.B2.autocorr_endpoint_zero
-- (intake copy intake/raw/plans_2026-11-01/stitch/Stitch.lean; laid out at the pin as module Plans.Nov01.Stitch = config preamble + lines 1-1127, 1163-1199 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit22 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Stitch_B2_autocorr_endpoint_zero
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Stitch.B2

section
open MeasureTheory Set Real
open RH.Thesis
open RH.Thesis

/-- A window at level `y > 1` has vanishing autocorrelation at the endpoint `log y`. -/
@[blueprint "thm:rh-stitch-b2-autocorr-endpoint-zero"]
theorem autocorr_endpoint_zero {y : ℝ} (hy : 1 < y) {g : ℝ → ℝ} (hg : IsWindow y g) :
    autocorr g (Real.log y) = 0 := by p2m_exact_reverting @P2MW.S_RH_Stitch_B2_autocorr_endpoint_zero.solution

end

end RH.Stitch.B2
