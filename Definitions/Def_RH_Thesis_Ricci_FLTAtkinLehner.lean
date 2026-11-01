-- GENERATED definitions from intake/raw/plans_2026-10-31/ricci/FLTAtkinLehner.lean@6299256 (namespace RH.Thesis.Ricci.FLTAtkinLehner; lines 914-1668, Part II; its copies of the FLT files and of CMOrders.lean left out) :: RH.Thesis.Ricci.FLTAtkinLehner.leftIdeal, RH.Thesis.Ricci.FLTAtkinLehner.rightIdeal, RH.Thesis.Ricci.FLTAtkinLehner.Normalises.casesOn, RH.Thesis.Ricci.FLTAtkinLehner.Normalises.left, RH.Thesis.Ricci.FLTAtkinLehner.Normalises.recOn, RH.Thesis.Ricci.FLTAtkinLehner.Normalises.rec, RH.Thesis.Ricci.FLTAtkinLehner.Normalises.right, RH.Thesis.Ricci.FLTAtkinLehner.Normalises.mk, RH.Thesis.Ricci.FLTAtkinLehner.Normalises, RH.Thesis.Ricci.FLTAtkinLehner.jA_mul_jA_mul, RH.Thesis.Ricci.FLTAtkinLehner.jAUnit, RH.Thesis.Ricci.FLTAtkinLehner.jB_mul_jB_mul, RH.Thesis.Ricci.FLTAtkinLehner.jBUnit
-- (intake copy intake/raw/plans_2026-10-31/ricci/FLTAtkinLehner.lean; laid out at the pin as module Plans.Oct31.FLTAtkinLehner = config preamble + lines 914-1668 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit17 (Stage 2 spans; namespaces `CFSG` -> `RH.CFSG`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_Thesis_Ricci_CMOrders
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.CompTypeclasses
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Order.Defs.PartialOrder
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw

namespace RH.Thesis.Ricci.FLTAtkinLehner

section
open scoped Quaternion
open _root_.QuaternionAlgebra RH.Thesis.Ricci.CMOrders
variable {a b : ℚ} {Λ : Submodule ℤ ℍ[ℚ, a, b]}

/-- `j Λ = {j * x | x ∈ Λ}`. -/
def leftIdeal (Λ : Submodule ℤ ℍ[ℚ, a, b]) (j : ℍ[ℚ, a, b]) : Submodule ℤ ℍ[ℚ, a, b] :=
  Λ.map (LinearMap.mulLeft ℤ j)

end

end RH.Thesis.Ricci.FLTAtkinLehner

namespace RH.Thesis.Ricci.FLTAtkinLehner

section
open scoped Quaternion
open _root_.QuaternionAlgebra RH.Thesis.Ricci.CMOrders
variable {a b : ℚ} {Λ : Submodule ℤ ℍ[ℚ, a, b]}

/-- `Λ j = {x * j | x ∈ Λ}`. -/
def rightIdeal (Λ : Submodule ℤ ℍ[ℚ, a, b]) (j : ℍ[ℚ, a, b]) : Submodule ℤ ℍ[ℚ, a, b] :=
  Λ.map (LinearMap.mulRight ℤ j)

end

end RH.Thesis.Ricci.FLTAtkinLehner

namespace RH.Thesis.Ricci.FLTAtkinLehner

section
open scoped Quaternion
open _root_.QuaternionAlgebra RH.Thesis.Ricci.CMOrders
variable {a b : ℚ} {Λ : Submodule ℤ ℍ[ℚ, a, b]}

/-- `j` normalises `Λ`: `j Λ ⊆ Λ j` and `Λ j ⊆ j Λ` (the shape of `jA_normalizes` / `jB_normalizes`). -/
structure Normalises (Λ : Submodule ℤ ℍ[ℚ, a, b]) (j : ℍ[ℚ, a, b]) : Prop where
  left : ∀ x ∈ Λ, ∃ y ∈ Λ, j * x = y * j
  right : ∀ x ∈ Λ, ∃ y ∈ Λ, x * j = j * y

end

end RH.Thesis.Ricci.FLTAtkinLehner

namespace RH.Thesis.Ricci.FLTAtkinLehner

section
open scoped Quaternion
open _root_.QuaternionAlgebra RH.Thesis.Ricci.CMOrders

theorem jA_mul_jA_mul (m : ℤ) (y : BA m) : jA m * (jA m * y) = (-(3 * (m : ℚ) + 2)) • y := by
  ext <;> simp [jA]

end

end RH.Thesis.Ricci.FLTAtkinLehner

namespace RH.Thesis.Ricci.FLTAtkinLehner

section
open scoped Quaternion
open _root_.QuaternionAlgebra RH.Thesis.Ricci.CMOrders

theorem jB_mul_jB_mul (m : ℤ) (y : BB m) : jB m * (jB m * y) = (-(4 * (m : ℚ) + 3)) • y := by
  ext <;> simp [jB]

end

end RH.Thesis.Ricci.FLTAtkinLehner

namespace RH.Thesis.Ricci.FLTAtkinLehner

section
open scoped Quaternion
open _root_.QuaternionAlgebra RH.Thesis.Ricci.CMOrders
open scoped TensorProduct
open IsDedekindDomain NumberField

/-- `j` as a unit of the algebra `(−3, −p)`: its inverse is `−j / p`. -/
def jAUnit (m : ℤ) (hP : 3 * (m : ℚ) + 2 ≠ 0) : (BA m)ˣ where
  val := jA m
  inv := (-(3 * (m : ℚ) + 2)⁻¹) • jA m
  val_inv := by
    have := jA_mul_jA_mul m 1
    rw [mul_one] at this
    rw [mul_smul_comm, this, smul_smul]
    field_simp
    simp
  inv_val := by
    have := jA_mul_jA_mul m 1
    rw [mul_one] at this
    rw [smul_mul_assoc, this, smul_smul]
    field_simp
    simp

end

end RH.Thesis.Ricci.FLTAtkinLehner

namespace RH.Thesis.Ricci.FLTAtkinLehner

section
open scoped Quaternion
open _root_.QuaternionAlgebra RH.Thesis.Ricci.CMOrders
open scoped TensorProduct
open IsDedekindDomain NumberField

/-- `j` as a unit of the algebra `(−1, −p)`: its inverse is `−j / p`. -/
def jBUnit (m : ℤ) (hP : 4 * (m : ℚ) + 3 ≠ 0) : (BB m)ˣ where
  val := jB m
  inv := (-(4 * (m : ℚ) + 3)⁻¹) • jB m
  val_inv := by
    have := jB_mul_jB_mul m 1
    rw [mul_one] at this
    rw [mul_smul_comm, this, smul_smul]
    field_simp
    simp
  inv_val := by
    have := jB_mul_jB_mul m 1
    rw [mul_one] at this
    rw [smul_mul_assoc, this, smul_smul]
    field_simp
    simp

end

end RH.Thesis.Ricci.FLTAtkinLehner
