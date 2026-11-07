-- GENERATED statement from intake/raw/plans_2026-11-01/bridge_port/HalfChain.lean@fadf030c (whole file; commit fadf030c, continuation margin arithmetic and the zero-free-region tool) :: RH.Bridge.HalfChain.Supremum.max_signal_exponents_half
-- (intake copy intake/raw/plans_2026-11-01/bridge_port/HalfChain.lean; laid out at the pin as module Plans.Nov01.BridgeHalfChain = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Bridge_HalfChain_Supremum_max_signal_exponents_half
import Definitions.Def_RH_DoorsMisc_BridgeHalfChain
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.Bridge.HalfChain.Supremum

noncomputable section

/-- max(1/2 + c + ω, β + c − σ) = β + c − min(β − 1/2 − ω, σ). -/
@[blueprint "thm:rh-bridge-halfchain-supremum-max-signal-exponents-half"]
theorem max_signal_exponents_half (β ω σ c : ℝ) :
    max (1/2 + c + ω) (β + c - σ) =
      β + c - continuationMargin_half β ω σ := by p2m_exact_reverting @P2MW.S_RH_Bridge_HalfChain_Supremum_max_signal_exponents_half.solution

end

end RH.Bridge.HalfChain.Supremum
