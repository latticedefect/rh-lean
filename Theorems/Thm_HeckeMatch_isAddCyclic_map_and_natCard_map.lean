-- GENERATED statement from intake/raw/plans_2026-11-07/weil_positivity/HeckeMatch.lean@221d40752 (lines 1-724, 726-869; commit 221d40752, plans 2026-11-07/weil positivity: HeckeMatch) :: HeckeMatch.isAddCyclic_map_and_natCard_map
-- (intake copy intake/raw/plans_2026-11-07/weil_positivity/HeckeMatch.lean; laid out at the pin as module Plans.Nov07.HeckeMatch = config preamble + lines 1-724, 726-869 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_HeckeMatch_isAddCyclic_map_and_natCard_map
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Quaternion
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Vendor.FLT.Definitions.Def_ModularCurve_ClassicalModularPolynomials

namespace HeckeMatch

section
open scoped Quaternion TensorProduct NumberField Pointwise
open QuaternionAlgebra CerednikDrinfeld ModularCurve AlgebraicCurve

/-- The image of a cyclic subgroup of order `N` under a homomorphism whose kernel has prime order `ℓ ∤ N`
is cyclic of order `N`. -/
@[blueprint "thm:heckematch-isaddcyclic-map-and-natcard-map"]
theorem isAddCyclic_map_and_natCard_map {A B : Type*} [AddCommGroup A] [AddCommGroup B] (φ : A →+ B)
    (ℓ N : ℕ) (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N) (hker : Nat.card φ.ker = ℓ)
    (C : AddSubgroup A) (hC : IsAddCyclic C) (hCN : Nat.card C = N) [NeZero N] :
    IsAddCyclic (C.map φ) ∧ Nat.card (C.map φ) = N := by p2m_exact_reverting @P2MW.S_HeckeMatch_isAddCyclic_map_and_natCard_map.solution

end

end HeckeMatch
