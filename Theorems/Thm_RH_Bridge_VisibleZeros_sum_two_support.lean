-- GENERATED statement from intake/raw/plans_2026-11-01/bridge_port/VisibleZeros.lean@fadf030c (whole file; commit fadf030c, a level with no negative plane has no visible off-line zero) :: RH.Bridge.VisibleZeros.sum_two_support
-- (intake copy intake/raw/plans_2026-11-01/bridge_port/VisibleZeros.lean; laid out at the pin as module Plans.Nov01.BridgeVisibleZeros = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Bridge_VisibleZeros_sum_two_support
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.SetLike.Basic

namespace RH.Bridge.VisibleZeros

section
open Complex

/-- If s₀ ≠ s₁ both lie in a finset S and F vanishes on every other point of S, then Σ_{s∈S} F s = F s₀ + F s₁. Proof path: riemannHypothesis_of_symmetricLevels (a symmetric tower of levels implies RH) — the Sylvester-plane linear algebra and zero-sum bookkeeping for visible zeros of a level. -/
@[blueprint "thm:rh-bridge-visiblezeros-sum-two-support"]
lemma sum_two_support {S : Finset ℂ} {s₀ s₁ : ℂ} (h0 : s₀ ∈ S) (h1 : s₁ ∈ S) (hne : s₀ ≠ s₁) (F : ℂ → ℂ)
    (hF : ∀ s ∈ S, s ≠ s₀ → s ≠ s₁ → F s = 0) : ∑ s ∈ S, F s = F s₀ + F s₁ := by p2m_exact_reverting @P2MW.S_RH_Bridge_VisibleZeros_sum_two_support.solution

end

end RH.Bridge.VisibleZeros
