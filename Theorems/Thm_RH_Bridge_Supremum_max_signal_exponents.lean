-- GENERATED statement from intake/raw/plans_2026-11-01/bridge_port/HalfChain.lean@fadf030c (whole file; commit fadf030c, continuation margin arithmetic and the zero-free-region tool) :: RH.Bridge.Supremum.max_signal_exponents
-- (intake copy intake/raw/plans_2026-11-01/bridge_port/HalfChain.lean; laid out at the pin as module Plans.Nov01.BridgeHalfChain = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Bridge_Supremum_max_signal_exponents
import Definitions.Def_RH_DoorsMisc_BridgeHalfChain
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.Bridge.Supremum

noncomputable section

/-- max(1749914039/2000000000 + c + ω, β + c − σ) = β + c − min(β − 1749914039/2000000000 − ω, σ). -/
@[blueprint "thm:rh-bridge-supremum-max-signal-exponents"]
theorem max_signal_exponents (β ω σ c : ℝ) :
    max (1749914039/2000000000 + c + ω) (β + c - σ) =
      β + c - continuationMargin β ω σ := by p2m_exact_reverting @P2MW.S_RH_Bridge_Supremum_max_signal_exponents.solution

end

end RH.Bridge.Supremum
