-- GENERATED statement from intake/raw/plans_2026-11-01/bridge_port/HalfChain.lean@fadf030c (whole file; commit fadf030c, continuation margin arithmetic and the zero-free-region tool) :: RH.Bridge.Supremum.seven_eighths_of_uniform_margin
-- (intake copy intake/raw/plans_2026-11-01/bridge_port/HalfChain.lean; laid out at the pin as module Plans.Nov01.BridgeHalfChain = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Bridge_Supremum_seven_eighths_of_uniform_margin
import Definitions.Def_RH_DoorsMisc_BridgeHalfChain
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.SetNotation

namespace RH.Bridge.Supremum

noncomputable section

/-- For a nonempty bounded-above set S of reals, if 1749914039/2000000000 < sSup S implies there are ω < sSup S − 1749914039/2000000000 and σ > 0 with x ≤ sSup S − min(sSup S − 1749914039/2000000000 − ω, σ) for all x in S, then sSup S ≤ 1749914039/2000000000. -/
@[blueprint "thm:rh-bridge-supremum-seven-eighths-of-uniform-margin"]
theorem seven_eighths_of_uniform_margin {S : Set ℝ}
    (hne : S.Nonempty) (hbounded : BddAbove S)
    (hbound : 1749914039/2000000000 < sSup S →
      ∃ ω σ : ℝ, ω < sSup S - 1749914039/2000000000 ∧ 0 < σ ∧
        ∀ x ∈ S, x ≤ sSup S - continuationMargin (sSup S) ω σ) :
    sSup S ≤ 1749914039/2000000000 := by p2m_exact_reverting @P2MW.S_RH_Bridge_Supremum_seven_eighths_of_uniform_margin.solution

end

end RH.Bridge.Supremum
