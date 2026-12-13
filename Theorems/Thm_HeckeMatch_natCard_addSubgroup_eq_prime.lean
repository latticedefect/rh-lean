-- GENERATED statement from intake/raw/plans_2026-11-07/weil_positivity/HeckeMatch.lean@221d40752 (lines 1-724, 726-869; commit 221d40752, plans 2026-11-07/weil positivity: HeckeMatch) :: HeckeMatch.natCard_addSubgroup_eq_prime
-- (intake copy intake/raw/plans_2026-11-07/weil_positivity/HeckeMatch.lean; laid out at the pin as module Plans.Nov07.HeckeMatch = config preamble + lines 1-724, 726-869 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_HeckeMatch_natCard_addSubgroup_eq_prime
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Vendor.FLT.Definitions.Def_ModularCurve_ClassicalModularPolynomials

namespace HeckeMatch

section
open scoped Quaternion TensorProduct NumberField Pointwise
open QuaternionAlgebra CerednikDrinfeld ModularCurve AlgebraicCurve

/-- An elliptic curve over an algebraically closed field of characteristic prime to `ℓ` has exactly `ℓ + 1`
subgroups of order `ℓ`. -/
@[blueprint "thm:heckematch-natcard-addsubgroup-eq-prime"]
theorem natCard_addSubgroup_eq_prime {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ]
    (W : WeierstrassCurve κ) [W.IsElliptic] (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓκ : (ℓ : κ) ≠ 0) :
    Nat.card {D : AddSubgroup W.toAffine.Point // Nat.card D = ℓ} = ℓ + 1 := by p2m_exact_reverting @P2MW.S_HeckeMatch_natCard_addSubgroup_eq_prime.solution

end

end HeckeMatch
