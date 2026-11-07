-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/SwitchAlgebra.lean@a14b9504 (whole file; commit a14b9504, the finite linear algebra of the Z-in-Q switch: self-annihilating subspaces of hyperbolic planes, polarisation, sign-count bookkeeping, cocycles) :: RH.ZQSwitch.two_plane_lagrangian
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/SwitchAlgebra.lean; laid out at the pin as module Plans.Nov07.SwitchAlgebra = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_two_plane_lagrangian
import Definitions.Def_RH_ZQSwitch_SwitchAlgebra
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Span.Defs

namespace RH.ZQSwitch

section

/-- Over a field with `2 ≠ 0`, a subspace `U` of `H₊ ⊕ H₋` (the form `twoB`) that is stable under `(x₊, x₋) ↦ (x₊, -x₋)` and equals its own orthogonal is the product of its two slices (its preimages under `inl` and `inr`), and each slice is an axis of its plane: a self-annihilating, sign-stable subspace splits into one axis per sign. -/
@[blueprint "thm:rh-zqswitch-two-plane-lagrangian"]
theorem two_plane_lagrangian {K : Type*} [Field K] [NeZero (2:K)]
    (U : Submodule K ((K × K) × (K × K)))
    (hσ : ∀ x ∈ U, (x.1, -x.2) ∈ U)
    (hU : ∀ v, v ∈ U ↔ ∀ u ∈ U, twoB u v = 0) :
    (U.comap (LinearMap.inl K (K × K) (K × K)) = Submodule.span K {((1:K), (0:K))} ∨
      U.comap (LinearMap.inl K (K × K) (K × K)) = Submodule.span K {((0:K), (1:K))}) ∧
    (U.comap (LinearMap.inr K (K × K) (K × K)) = Submodule.span K {((1:K), (0:K))} ∨
      U.comap (LinearMap.inr K (K × K) (K × K)) = Submodule.span K {((0:K), (1:K))}) ∧
    U = (U.comap (LinearMap.inl K (K × K) (K × K))).prod
        (U.comap (LinearMap.inr K (K × K) (K × K))) := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_two_plane_lagrangian.solution

end

end RH.ZQSwitch
