-- GENERATED statement from intake/raw/plans_2026-11-01/bridge_port/HalfChain.lean@fadf030c (whole file; commit fadf030c, continuation margin arithmetic and the zero-free-region tool) :: RH.Bridge.Continuation.rpow_isBigO_atTop_of_le
-- (intake copy intake/raw/plans_2026-11-01/bridge_port/HalfChain.lean; laid out at the pin as module Plans.Nov01.BridgeHalfChain = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Bridge_Continuation_rpow_isBigO_atTop_of_le
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Bridge.Continuation

noncomputable section
open Filter Asymptotics MeasureTheory
open scoped Topology

/-- If a ≤ b, then x^a = O(x^b) as x → +∞. -/
@[blueprint "thm:rh-bridge-continuation-rpow-isbigo-attop-of-le"]
theorem rpow_isBigO_atTop_of_le {a b : ℝ} (h : a ≤ b) :
    (fun x : ℝ => x ^ a) =O[atTop] (fun x : ℝ => x ^ b) := by p2m_exact_reverting @P2MW.S_RH_Bridge_Continuation_rpow_isBigO_atTop_of_le.solution

end

end RH.Bridge.Continuation
