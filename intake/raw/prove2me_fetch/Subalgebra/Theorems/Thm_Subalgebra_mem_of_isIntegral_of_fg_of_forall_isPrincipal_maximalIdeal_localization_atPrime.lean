import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Adjoin.FG
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

theorem Subalgebra.mem_of_isIntegral_of_fg_of_forall_isPrincipal_maximalIdeal_localization_atPrime
    {κ : Type*} [Field κ] {E : Type*} [Field E] [Algebra κ E]
    (M : Subalgebra κ E) (hfg : M.FG)
    (hfrac : ∀ u : E, ∃ d ∈ M, d ≠ 0 ∧ u * d ∈ M)
    (hprin : ∀ (𝔪 : Ideal M) [𝔪.IsMaximal],
      (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪)).IsPrincipal)
    (u : E) (hu : IsIntegral M u) : u ∈ M := by sorry
