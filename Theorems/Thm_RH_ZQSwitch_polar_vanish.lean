-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/SwitchAlgebra.lean@a14b9504 (whole file; commit a14b9504, the finite linear algebra of the Z-in-Q switch: self-annihilating subspaces of hyperbolic planes, polarisation, sign-count bookkeeping, cocycles) :: RH.ZQSwitch.polar_vanish
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/SwitchAlgebra.lean; laid out at the pin as module Plans.Nov07.SwitchAlgebra = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_polar_vanish
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Span.Defs

namespace RH.ZQSwitch

section

/-- If `M` is closed under addition and `f₁ x * f₂ x = 0` on `M`, then the polarisation `f₁ x * f₂ y + f₁ y * f₂ x` vanishes on the span of `M`. -/
@[blueprint "thm:rh-zqswitch-polar-vanish"]
theorem polar_vanish {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f₁ f₂ : V →ₗ[K] K) (M : Set V) (hadd : ∀ x ∈ M, ∀ y ∈ M, x + y ∈ M)
    (h : ∀ x ∈ M, f₁ x * f₂ x = 0) :
    ∀ x ∈ Submodule.span K M, ∀ y ∈ Submodule.span K M,
      f₁ x * f₂ y + f₁ y * f₂ x = 0 := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_polar_vanish.solution

end

end RH.ZQSwitch
