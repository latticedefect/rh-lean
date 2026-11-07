-- GENERATED statement from intake/raw/plans_2026-11-01/bridge_port/HalfChain.lean@fadf030c (whole file; commit fadf030c, continuation margin arithmetic and the zero-free-region tool) :: RH.Bridge.Continuation.gaussianMultiplier_analytic
-- (intake copy intake/raw/plans_2026-11-01/bridge_port/HalfChain.lean; laid out at the pin as module Plans.Nov01.BridgeHalfChain = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Bridge_Continuation_gaussianMultiplier_analytic
import Definitions.Def_RH_DoorsMisc_BridgeHalfChain
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Bridge.Continuation

noncomputable section
open Filter Asymptotics MeasureTheory
open scoped Topology

/-- If H is analytic on U, then s ↦ exp((s − 5/6)²)·H s is analytic on U. -/
@[blueprint "thm:rh-bridge-continuation-gaussianmultiplier-analytic"]
theorem gaussianMultiplier_analytic {H : ℂ → ℂ} {U : Set ℂ}
    (hH : AnalyticOnNhd ℂ H U) : AnalyticOnNhd ℂ (gaussianMultiplier H) U := by p2m_exact_reverting @P2MW.S_RH_Bridge_Continuation_gaussianMultiplier_analytic.solution

end

end RH.Bridge.Continuation
