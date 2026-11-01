-- GENERATED statement from intake/raw/plans_2026-11-01/cmfrob/CMFrobFixed.lean@536248b (whole file; namespace RH.Thesis.Ricci.CMFrob) :: RH.Thesis.Ricci.CMFrob.classSetHeckeMatrix_primeHeckeSet_one_one_eq_one
-- (intake copy intake/raw/plans_2026-11-01/cmfrob/CMFrobFixed.lean; laid out at the pin as module Plans.Nov01.CMFrobFixed = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit18 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Ricci_CMFrob_classSetHeckeMatrix_primeHeckeSet_one_one_eq_one
import Definitions.Def_QuaternionAlgebra_ClassSetHecke
import Definitions.Def_Submodule_FiniteAdeleBox
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Rat.Defs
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

/-- **At the ramified prime, a nonempty `p`-Hecke incidence `[1] → [1]` makes the `([1], [1])` entry of FLT's
class-set Hecke matrix equal to `1`** (for an Eichler order in a definite algebra ramified exactly at `q'`). -/
@[blueprint "thm:thesis-ricci-cmfrob-classsetheckematrix-primeheckeset-one-one-eq-one"]
theorem classSetHeckeMatrix_primeHeckeSet_one_one_eq_one {a b : ℚ} {q' : ℕ} (hq' : q'.Prime)
    (hdef : IsDefiniteRamifiedExactlyAt a b q') {S : Submodule ℤ ℍ[ℚ, a, b]} {N : ℕ} (hS : IsEichlerOrder S N)
    (hinc : Nonempty (HeckeIncidence (Submodule.finiteIdeleStabilizer S) (primeHeckeSet S q') 1
      (ClassSet.mk (Submodule.finiteIdeleStabilizer S) 1))) :
    classSetHeckeMatrix (Submodule.finiteIdeleStabilizer S) (primeHeckeSet S q')
      (ClassSet.mk (Submodule.finiteIdeleStabilizer S) 1) (ClassSet.mk (Submodule.finiteIdeleStabilizer S) 1) = 1 := by p2m_exact_reverting @P2MW.S_RH_Thesis_Ricci_CMFrob_classSetHeckeMatrix_primeHeckeSet_one_one_eq_one.solution

end

end RH.Thesis.Ricci.CMFrob
