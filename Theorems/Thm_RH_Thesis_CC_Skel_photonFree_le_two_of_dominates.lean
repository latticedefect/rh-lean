-- GENERATED statement from intake/raw/plans_2026-10-31/connes_consani/Skeleton.lean@fec890b (namespace RH.Thesis.CC.Skel) :: RH.Thesis.CC.Skel.photonFree_le_two_of_dominates
-- (intake copy intake/raw/plans_2026-10-31/connes_consani/Skeleton.lean; laid out at the pin as module Plans.Oct31.Skeleton = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit16 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_CC_Skel_photonFree_le_two_of_dominates
import Definitions.Def_RH_Thesis_CC_Skel
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.Thesis.CC.Skel

open RH.Thesis MeasureTheory Real Set
open scoped ArithmeticFunction

/-- Photon-free positivity on `(1, 2]` without `ĝ(0) = 0`, conditional on `SoninDominatesEval`; proved from the open
statements `sonin_trace_identity` (N1) and `eps_form_bound` (N2). -/
@[blueprint "thm:thesis-cc-skel-photonfree-le-two-of-dominates"]
theorem photonFree_le_two_of_dominates (h : SoninDominatesEval) :
    ∀ x : ℝ, 1 < x → x ≤ 2 → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → 0 ≤ weilForm x g := by p2m_exact_reverting @P2MW.S_RH_Thesis_CC_Skel_photonFree_le_two_of_dominates.solution

end RH.Thesis.CC.Skel
