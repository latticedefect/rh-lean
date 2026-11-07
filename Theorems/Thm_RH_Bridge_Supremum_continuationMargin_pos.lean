-- GENERATED statement from intake/raw/plans_2026-11-01/bridge_port/HalfChain.lean@fadf030c (whole file; commit fadf030c, continuation margin arithmetic and the zero-free-region tool) :: RH.Bridge.Supremum.continuationMargin_pos
-- (intake copy intake/raw/plans_2026-11-01/bridge_port/HalfChain.lean; laid out at the pin as module Plans.Nov01.BridgeHalfChain = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Bridge_Supremum_continuationMargin_pos
import Definitions.Def_RH_DoorsMisc_BridgeHalfChain
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.Bridge.Supremum

noncomputable section

/-- If ω < β − 1749914039/2000000000 and 0 < σ, then 0 < min(β − 1749914039/2000000000 − ω, σ). -/
@[blueprint "thm:rh-bridge-supremum-continuationmargin-pos"]
theorem continuationMargin_pos {β ω σ : ℝ}
    (hω : ω < β - 1749914039/2000000000) (hσ : 0 < σ) :
    0 < continuationMargin β ω σ := by p2m_exact_reverting @P2MW.S_RH_Bridge_Supremum_continuationMargin_pos.solution

end

end RH.Bridge.Supremum
