-- GENERATED statement from intake/raw/plans_2026-11-01/bridge_port/HalfChain.lean@fadf030c (whole file; commit fadf030c, continuation margin arithmetic and the zero-free-region tool) :: RH.Bridge.HalfChain.Continuation.common_signal_bound_with_margin_half
-- (intake copy intake/raw/plans_2026-11-01/bridge_port/HalfChain.lean; laid out at the pin as module Plans.Nov01.BridgeHalfChain = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Bridge_HalfChain_Continuation_common_signal_bound_with_margin_half
import Definitions.Def_RH_DoorsMisc_BridgeHalfChain
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Bridge.HalfChain.Continuation

noncomputable section
open Filter Asymptotics MeasureTheory
open scoped Topology
open RH.Bridge.Continuation

/-- If J = O(x^(1/2 + c + ω)) and J − f = O(x^(β + c − σ)) as x → +∞, then f = O(x^(β + c − min(β − 1/2 − ω, σ))). -/
@[blueprint "thm:rh-bridge-halfchain-continuation-common-signal-bound-with-margin-half"]
theorem common_signal_bound_with_margin_half (J f : ℝ → ℂ) (β ω σ c : ℝ)
    (hJ : J =O[atTop] (fun x : ℝ => x ^ (1/2 + c + ω)))
    (herror : (fun x => J x - f x) =O[atTop]
      (fun x : ℝ => x ^ (β + c - σ))) :
    f =O[atTop] (fun x : ℝ =>
      x ^ (β + c - Supremum.continuationMargin_half β ω σ)) := by p2m_exact_reverting @P2MW.S_RH_Bridge_HalfChain_Continuation_common_signal_bound_with_margin_half.solution

end

end RH.Bridge.HalfChain.Continuation
