-- GENERATED definitions from intake/raw/plans_2026-11-06/flt_laws/CosetConditions.lean@8d421c36 (whole file; commit 8d421c36, FLT's Hecke incidence under the forgetful map ClassSet U' -> ClassSet U at l not dividing the level: the coset conditions hsub, hsep, hsurj and heckeIncidence_forget_eichler) :: RH.FLTLaws.finiteAdeleBox_mono, RH.FLTLaws.singleAdele, RH.FLTLaws.localBox_mul_mem, RH.FLTLaws.smul_set_eq_of_maps, RH.FLTLaws.indAdele, RH.FLTLaws.idemS, RH.FLTLaws.stabilizer_le
-- (intake copy intake/raw/plans_2026-11-06/flt_laws/CosetConditions.lean; laid out at the pin as module Plans.Nov06.CosetConditions = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit33 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Definitions.Def_Submodule_FiniteAdeleBox
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.NonUnitalHom
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Action.Units
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Scalar
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Algebra.Group.Subsemigroup.Defs
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.Algebra.Ring.Subsemiring.Defs
import Mathlib.Data.Finite.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Defs
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Notation
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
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
import Mathlib.Topology.Algebra.RestrictedProduct.Basic
import Vendor.FLT.Definitions.Def_Submodule_LocalBox
import Vendor.FLT.Theorems.Thm_Submodule_mem_finiteAdeleBox_iff_forall_finiteAdeleEvalAt_mem_localBox

namespace RH.FLTLaws

section
open scoped TensorProduct Quaternion Pointwise
open IsDedekindDomain NumberField QuaternionAlgebra Submodule
variable {a b : ℚ}

/-- The global box is monotone in the lattice. -/
theorem finiteAdeleBox_mono {D : Type*} [Ring D] [Algebra ℚ D] {Λ Λ' : Submodule ℤ D} (h : Λ' ≤ Λ) :
    finiteAdeleBox Λ' ≤ finiteAdeleBox Λ := by
  apply AddSubgroup.closure_mono
  rintro x ⟨z, hz, c, hc, rfl⟩
  exact ⟨z, h hz, c, hc, rfl⟩

end

end RH.FLTLaws

namespace RH.FLTLaws

section
open scoped TensorProduct Quaternion Pointwise
open IsDedekindDomain NumberField QuaternionAlgebra Submodule
variable {a b : ℚ}

open Classical in
/-- The finite adele with component `c` at `v` and `0` elsewhere. -/
noncomputable def singleAdele (v : HeightOneSpectrum (𝓞 ℚ)) (c : v.adicCompletion ℚ) :
    FiniteAdeleRing (𝓞 ℚ) ℚ :=
  RestrictedProduct.mk (A := fun w : HeightOneSpectrum (𝓞 ℚ) =>
      ((w.adicCompletionIntegers ℚ : ValuationSubring _) : Set (w.adicCompletion ℚ)))
    (Pi.single (M := fun w : HeightOneSpectrum (𝓞 ℚ) => w.adicCompletion ℚ) v c) (by
      refine Filter.eventually_cofinite.mpr ((Set.finite_singleton v).subset ?_)
      intro w hw
      by_contra hne
      apply hw
      show Pi.single (M := fun w : HeightOneSpectrum (𝓞 ℚ) => w.adicCompletion ℚ) v c w ∈
        (w.adicCompletionIntegers ℚ : Set (w.adicCompletion ℚ))
      rw [Pi.single_eq_of_ne hne]
      exact zero_mem (w.adicCompletionIntegers ℚ))

end

end RH.FLTLaws

namespace RH.FLTLaws

section
open scoped TensorProduct Quaternion Pointwise
open IsDedekindDomain NumberField QuaternionAlgebra Submodule
variable {a b : ℚ}

/-- The local box of an order is closed under multiplication. -/
theorem localBox_mul_mem {D : Type*} [Ring D] [Algebra ℚ D] {Λ : Submodule ℤ D}
    (hmul : ∀ x ∈ Λ, ∀ y ∈ Λ, x * y ∈ Λ) {v : HeightOneSpectrum (𝓞 ℚ)} {p q : D ⊗[ℚ] v.adicCompletion ℚ}
    (hp : p ∈ localBox Λ v) (hq : q ∈ localBox Λ v) : p * q ∈ localBox Λ v := by
  induction hp using AddSubgroup.closure_induction with
  | mem p hp =>
    obtain ⟨z, hz, c, hc, rfl⟩ := hp
    induction hq using AddSubgroup.closure_induction with
    | mem q hq =>
      obtain ⟨z', hz', c', hc', rfl⟩ := hq
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      exact AddSubgroup.subset_closure ⟨z * z', hmul z hz z' hz', c * c', mul_mem hc hc', rfl⟩
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | neg a _ ha => rw [mul_neg]; exact neg_mem ha
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | neg a _ ha => rw [neg_mul]; exact neg_mem ha

end

end RH.FLTLaws

namespace RH.FLTLaws

section
open scoped TensorProduct Quaternion Pointwise
open IsDedekindDomain NumberField QuaternionAlgebra Submodule
variable {a b : ℚ}

/-- A unit preserving a set and whose inverse preserves it stabilises it. -/
theorem smul_set_eq_of_maps {M : Type*} [Monoid M] {u : Mˣ} {B : Set M} (h1 : ∀ x ∈ B, (u : M) * x ∈ B)
    (h2 : ∀ x ∈ B, ((u⁻¹ : Mˣ) : M) * x ∈ B) : u • B = B := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩; exact h1 y hy
  · intro hx
    refine ⟨((u⁻¹ : Mˣ) : M) * x, h2 x hx, ?_⟩
    show (u : M) * (((u⁻¹ : Mˣ) : M) * x) = x
    rw [← mul_assoc, Units.mul_inv, one_mul]

end

end RH.FLTLaws

namespace RH.FLTLaws

section
open scoped TensorProduct Quaternion Pointwise
open IsDedekindDomain NumberField QuaternionAlgebra Submodule
variable {a b : ℚ}

open Classical in
/-- The finite adele `1` on `S` and `0` off `S` (an idempotent, integral everywhere). -/
noncomputable def indAdele (S : Set (HeightOneSpectrum (𝓞 ℚ))) : FiniteAdeleRing (𝓞 ℚ) ℚ :=
  RestrictedProduct.mk (A := fun w : HeightOneSpectrum (𝓞 ℚ) =>
      ((w.adicCompletionIntegers ℚ : ValuationSubring _) : Set (w.adicCompletion ℚ)))
    (fun w => if w ∈ S then (1 : w.adicCompletion ℚ) else 0) (Filter.Eventually.of_forall fun w => by
      show (if w ∈ S then (1 : w.adicCompletion ℚ) else 0) ∈ (w.adicCompletionIntegers ℚ : Set (w.adicCompletion ℚ))
      split_ifs
      · exact one_mem (w.adicCompletionIntegers ℚ)
      · exact zero_mem (w.adicCompletionIntegers ℚ))

end

end RH.FLTLaws

namespace RH.FLTLaws

section
open scoped TensorProduct Quaternion Pointwise
open IsDedekindDomain NumberField QuaternionAlgebra Submodule
variable {a b : ℚ}
variable {a b : ℚ}

/-- `P = 1 ⊗ 1_S`. -/
noncomputable def idemS (S : Set (HeightOneSpectrum (𝓞 ℚ))) : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ) := (1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] indAdele S

end

end RH.FLTLaws

namespace RH.FLTLaws

section
open scoped TensorProduct Quaternion Pointwise
open IsDedekindDomain NumberField QuaternionAlgebra Submodule
variable {a b : ℚ}
variable {a b : ℚ}

/-- The Eichler order's stabiliser lies in the maximal order's (`Λ'` contains `1`, `R` is closed under products). -/
theorem stabilizer_le (Λ' R : Submodule ℤ ℍ[ℚ, a, b]) (hle : Λ' ≤ R) (hfg : R.FG)
    (hspan' : Submodule.span ℚ (Λ' : Set ℍ[ℚ, a, b]) = ⊤) (hone' : (1 : ℍ[ℚ, a, b]) ∈ Λ')
    (hmulR : ∀ x ∈ R, ∀ y ∈ R, x * y ∈ R) :
    finiteIdeleStabilizer Λ' ≤ finiteIdeleStabilizer R := by
  intro u hu
  have hspanR : Submodule.span ℚ (R : Set ℍ[ℚ, a, b]) = ⊤ :=
    top_unique (hspan' ▸ Submodule.span_mono hle)
  have splitR := mem_finiteAdeleBox_iff_forall_finiteAdeleEvalAt_mem_localBox R hfg hspanR
  have h1 : (1 : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ finiteAdeleBox Λ' :=
    AddSubgroup.subset_closure ⟨1, hone', 1, fun v => one_mem _, rfl⟩
  have hmem : ∀ w ∈ finiteIdeleStabilizer Λ', (w : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ finiteAdeleBox R := fun w hw => by
    have : (w : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)) * 1 ∈ w • ((finiteAdeleBox Λ' : AddSubgroup _) : Set (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)) := Set.smul_mem_smul_set h1
    rw [(mem_finiteIdeleStabilizer_iff Λ' w).mp hw, mul_one] at this
    exact finiteAdeleBox_mono hle this
  rw [mem_finiteIdeleStabilizer_iff]
  refine smul_set_eq_of_maps (fun x hx => ?_) (fun x hx => ?_)
  · rw [SetLike.mem_coe, splitR]; intro v
    rw [map_mul]
    exact localBox_mul_mem hmulR ((splitR _).mp (hmem u hu) v) ((splitR _).mp (SetLike.mem_coe.mp hx) v)
  · rw [SetLike.mem_coe, splitR]; intro v
    rw [map_mul]
    exact localBox_mul_mem hmulR ((splitR _).mp (hmem _ (inv_mem hu)) v) ((splitR _).mp (SetLike.mem_coe.mp hx) v)

end

end RH.FLTLaws
