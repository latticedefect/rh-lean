-- GENERATED statement from intake/raw/plans_2026-11-01/bridge_port/HalfChain.lean@fadf030c (whole file; commit fadf030c, continuation margin arithmetic and the zero-free-region tool) :: RH.Bridge.Supremum.uniform_bound_below_supremum_false
-- (intake copy intake/raw/plans_2026-11-01/bridge_port/HalfChain.lean; laid out at the pin as module Plans.Nov01.BridgeHalfChain = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Bridge_Supremum_uniform_bound_below_supremum_false
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.SetNotation

namespace RH.Bridge.Supremum

noncomputable section

/-- A nonempty bounded-above set of reals S with ε > 0 cannot satisfy x ≤ sSup S − ε for every x in S. -/
@[blueprint "thm:rh-bridge-supremum-uniform-bound-below-supremum-false"]
theorem uniform_bound_below_supremum_false {S : Set ℝ}
    (hne : S.Nonempty) (hbounded : BddAbove S) {ε : ℝ} (hε : 0 < ε)
    (hbound : ∀ x ∈ S, x ≤ sSup S - ε) : False := by p2m_exact_reverting @P2MW.S_RH_Bridge_Supremum_uniform_bound_below_supremum_false.solution

end

end RH.Bridge.Supremum
