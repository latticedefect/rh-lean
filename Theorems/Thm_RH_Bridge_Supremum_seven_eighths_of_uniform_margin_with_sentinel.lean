-- GENERATED statement from intake/raw/plans_2026-11-01/bridge_port/HalfChain.lean@fadf030c (whole file; commit fadf030c, continuation margin arithmetic and the zero-free-region tool) :: RH.Bridge.Supremum.seven_eighths_of_uniform_margin_with_sentinel
-- (intake copy intake/raw/plans_2026-11-01/bridge_port/HalfChain.lean; laid out at the pin as module Plans.Nov01.BridgeHalfChain = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Bridge_Supremum_seven_eighths_of_uniform_margin_with_sentinel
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

/-- For S with insert (1/2) S bounded above, if 1749914039/2000000000 < sSup(insert (1/2) S) implies there are ω, σ with 0 < ω, ω < sSup(insert (1/2) S) − 1749914039/2000000000, 0 < σ and x ≤ sSup(insert (1/2) S) − min(sSup(insert (1/2) S) − 1749914039/2000000000 − ω, σ) for all x in S, then sSup(insert (1/2) S) ≤ 1749914039/2000000000. -/
@[blueprint "thm:rh-bridge-supremum-seven-eighths-of-uniform-margin-with-sentinel"]
theorem seven_eighths_of_uniform_margin_with_sentinel {S : Set ℝ}
    (hbounded : BddAbove (insert (1 / 2 : ℝ) S))
    (hbound : 1749914039/2000000000 < sSup (insert (1 / 2 : ℝ) S) →
      ∃ ω σ : ℝ, 0 < ω ∧ ω < sSup (insert (1 / 2 : ℝ) S) - 1749914039/2000000000 ∧
        0 < σ ∧ ∀ x ∈ S, x ≤ sSup (insert (1 / 2 : ℝ) S) -
          continuationMargin (sSup (insert (1 / 2 : ℝ) S)) ω σ) :
    sSup (insert (1 / 2 : ℝ) S) ≤ 1749914039/2000000000 := by p2m_exact_reverting @P2MW.S_RH_Bridge_Supremum_seven_eighths_of_uniform_margin_with_sentinel.solution

end

end RH.Bridge.Supremum
