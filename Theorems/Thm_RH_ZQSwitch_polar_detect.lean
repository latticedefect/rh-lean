-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/SwitchAlgebra.lean@a14b9504 (whole file; commit a14b9504, the finite linear algebra of the Z-in-Q switch: self-annihilating subspaces of hyperbolic planes, polarisation, sign-count bookkeeping, cocycles) :: RH.ZQSwitch.polar_detect
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/SwitchAlgebra.lean; laid out at the pin as module Plans.Nov07.SwitchAlgebra = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_polar_detect
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Span.Defs

namespace RH.ZQSwitch

section

/-- Over a field with `2 ≠ 0`, if `M` is closed under addition and each of `f₁, f₂` is nonzero somewhere on the span of `M`, then `f₁ x * f₂ x ≠ 0` for some `x ∈ M`. Two signals, each present somewhere on a span, are seen together at one generator. -/
@[blueprint "thm:rh-zqswitch-polar-detect"]
theorem polar_detect {K V : Type*} [Field K] [NeZero (2:K)] [AddCommGroup V] [Module K V]
    (f₁ f₂ : V →ₗ[K] K) (M : Set V) (hadd : ∀ x ∈ M, ∀ y ∈ M, x + y ∈ M)
    (h1 : ∃ x ∈ Submodule.span K M, f₁ x ≠ 0) (h2 : ∃ y ∈ Submodule.span K M, f₂ y ≠ 0) :
    ∃ x ∈ M, f₁ x * f₂ x ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_polar_detect.solution

end

end RH.ZQSwitch
