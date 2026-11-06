-- GENERATED statement from intake/raw/plans_2026-11-06/flt_laws/ClassWeight.lean@8d421c36 (whole file; commit 8d421c36, FLT's classWeight is |Gamma cap xUx^-1|/2 (classWeight_eq)) :: RH.FLTLaws.classWeight_eq
-- (intake copy intake/raw/plans_2026-11-06/flt_laws/ClassWeight.lean; laid out at the pin as module Plans.Nov06.ClassWeight = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit33 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FLTLaws_classWeight_eq
import Definitions.Def_QuaternionAlgebra_ClassSetHecke
import Definitions.Def_Submodule_FiniteAdeleBox
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.PNat.Defs
import Mathlib.Data.PNat.Notation
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Defs
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Vendor.FLT.Definitions.Def_CerednikDrinfeld_ClassSetGraph

namespace RH.FLTLaws

section
open scoped TensorProduct Quaternion Pointwise
open IsDedekindDomain NumberField QuaternionAlgebra Submodule
variable {a b : ℚ}

/-- **FLT's `classWeight` is half the size of the stabiliser `Γ ∩ x U x⁻¹`** (at the representative `x.out`). -/
@[blueprint "thm:rh-fltlaws-classweight-eq"]
theorem classWeight_eq (Λ : Submodule ℤ ℍ[ℚ, a, b]) (h1 : (1 : ℍ[ℚ, a, b]) ∈ Λ)
    (hmul : ∀ x ∈ Λ, ∀ y ∈ Λ, x * y ∈ Λ) (x : ClassSet (finiteIdeleStabilizer Λ)) :
    CerednikDrinfeld.classWeight (finiteIdeleStabilizer Λ) Λ x =
      Nat.toPNat' (Nat.card ((finiteIdeleDiagonal ℍ[ℚ, a, b]).range ⊓
        (finiteIdeleStabilizer Λ).map (MulAut.conj x.out).toMonoidHom : Subgroup ((ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ))ˣ) / 2) := by p2m_exact_reverting @P2MW.S_RH_FLTLaws_classWeight_eq.solution

end

end RH.FLTLaws
