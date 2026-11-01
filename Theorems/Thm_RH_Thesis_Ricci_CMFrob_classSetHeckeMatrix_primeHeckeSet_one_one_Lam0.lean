-- GENERATED statement from intake/raw/plans_2026-11-01/cmfrob/CMFrobFixed.lean@536248b (whole file; namespace RH.Thesis.Ricci.CMFrob) :: RH.Thesis.Ricci.CMFrob.classSetHeckeMatrix_primeHeckeSet_one_one_Lam0
-- (intake copy intake/raw/plans_2026-11-01/cmfrob/CMFrobFixed.lean; laid out at the pin as module Plans.Nov01.CMFrobFixed = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit18 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Ricci_CMFrob_classSetHeckeMatrix_primeHeckeSet_one_one_Lam0
import Definitions.Def_QuaternionAlgebra_ClassSetHecke
import Definitions.Def_RH_Thesis_Ricci_CMOrders
import Definitions.Def_Submodule_FiniteAdeleBox
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Defs
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.TensorProduct.Basic
import Vendor.FLT.Definitions.Def_CerednikDrinfeld_ClassSetGraph
import Vendor.FLT.Definitions.Def_QuaternionAlgebra_EichlerOrder

namespace RH.Thesis.Ricci.CMFrob

section
open scoped Quaternion TensorProduct NumberField Pointwise
open IsDedekindDomain QuaternionAlgebra CerednikDrinfeld
open RH.Thesis.Ricci.CMOrders

/-- **The `([1], [1])` entry of FLT's `p`-Hecke matrix on the class set of `Lam0 k` is `1`** (`p = 3k+2` an odd
prime, the algebra `(-3, -(3k+2))_ℚ` definite and ramified exactly at `p`, `Lam0 k` an Eichler order). -/
@[blueprint "thm:thesis-ricci-cmfrob-classsetheckematrix-primeheckeset-one-one-lam0"]
theorem classSetHeckeMatrix_primeHeckeSet_one_one_Lam0 (k : ℤ) (p : ℕ) (hp : (p : ℤ) = 3 * k + 2) (hpp : p.Prime)
    (hp2 : p ≠ 2) (hdef : IsDefiniteRamifiedExactlyAt (-3) (-(3 * (k : ℚ) + 2)) p) {N : ℕ}
    (hS : IsEichlerOrder (Lam0 k) N) :
    classSetHeckeMatrix (Submodule.finiteIdeleStabilizer (Lam0 k)) (primeHeckeSet (Lam0 k) p)
      (ClassSet.mk (Submodule.finiteIdeleStabilizer (Lam0 k)) 1)
      (ClassSet.mk (Submodule.finiteIdeleStabilizer (Lam0 k)) 1) = 1 := by p2m_exact_reverting @P2MW.S_RH_Thesis_Ricci_CMFrob_classSetHeckeMatrix_primeHeckeSet_one_one_Lam0.solution

end

end RH.Thesis.Ricci.CMFrob
