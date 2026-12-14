import Vendor.FLT.Definitions.Def_CerednikDrinfeld_ClassSetGraph
import Vendor.Whole.Dec14.OggShtuka.OggAtkinLehner

/-!
# Frobenius is an involution of the supersingular places

The last hypothesis of the shtuka's flip theorems (`RH.OggShtuka.exists_flipOdd_iff`, `Tp_plus_flipOdd_iff`) is that
Frobenius on the supersingular places is an involution. It comes from the rings:

* **On the class set.** If `π` normalises `U` and `π · π` is a global central scalar times an element of `U`, then
  shifting a class twice by `π` gives the class back (`classSetShift_classSetShift`). The FLT tree's
  `IsEichlerOrder.exists_primeHeckeSet_eq_setOf_mul_of_isDefiniteRamifiedExactlyAt` provides such a `π` for the prime
  where the definite algebra ramifies, with `π · π = p · u`. It also shows the class-set Hecke matrix there is the
  shift by `π`.
* **On the places.** A bijection of the class set with the supersingular places that carries the shift to Frobenius
  makes Frobenius an involution (`frob_involution_of_shift`). The record's Čerednik–Drinfeld theorem
  (`CerednikDrinfeld.ssFrobMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet_of_forall_toValuationSubring_eq_comap_moduliPlace`)
  says the Frobenius matrix is the class-set Hecke matrix at `p`. So under its matching the shift is Frobenius
  (`frob_eq_shift_of_matrix`).
-/

set_option autoImplicit false

open scoped TensorProduct Quaternion
open IsDedekindDomain NumberField QuaternionAlgebra CerednikDrinfeld ModularCurve

namespace RH.OggShtuka

/-! ## The shift by a uniformiser squares to the identity on the class set -/

section ClassSet

variable {a b : ℚ}

/-- The diagonal image of a rational scalar is central in the finite ideles. -/
theorem finiteIdeleDiagonal_algebraMap_comm (c : ℚˣ)
    (y : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) :
    Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] (Units.map (algebraMap ℚ ℍ[ℚ, a, b]).toMonoidHom c) * y =
      y * Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] (Units.map (algebraMap ℚ ℍ[ℚ, a, b]).toMonoidHom c) := by
  have hval : ((Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b]
      (Units.map (algebraMap ℚ ℍ[ℚ, a, b]).toMonoidHom c) : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) :
        ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ) =
      algebraMap ℚ (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ) (c : ℚ) := by
    simp [Submodule.finiteIdeleDiagonal, Algebra.TensorProduct.algebraMap_apply]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, hval]
  exact Algebra.commutes _ _

/-- **Shifting twice by a uniformiser is the identity on the class set.** If `π` normalises `U` and `π · π = c · u` for a
rational scalar `c` and `u ∈ U`, then `classSetShift U π` squares to the identity. On the proof path: Frobenius on the
supersingular places, read on the class set, is an involution. -/
theorem classSetShift_classSetShift {U : Subgroup (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ}
    {π : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ} (c : ℚˣ)
    (hnorm : ∀ u, u ∈ U ↔ π * u * π⁻¹ ∈ U)
    (hsq : ∃ u ∈ U, π * π =
      Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] (Units.map (algebraMap ℚ ℍ[ℚ, a, b]).toMonoidHom c) * u)
    (x : ClassSet U) : classSetShift U π (classSetShift U π x) = x := by
  obtain ⟨u, hu, hππ⟩ := hsq
  set D := Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] (Units.map (algebraMap ℚ ℍ[ℚ, a, b]).toMonoidHom c) with hD
  have hDmem : D ∈ (Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b]).range := ⟨_, rfl⟩
  obtain ⟨h, k, hh, hk, hout⟩ :=
    DoubleCoset.mk_out_eq_mul (Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b]).range U (x.out * π)
  have hk' : π⁻¹ * k * π ∈ U := (hnorm _).2 (by simpa [mul_assoc] using hk)
  have hstuff : h * (x.out * π) * k * π = (h * D) * x.out * (u * (π⁻¹ * k * π)) := by
    have e1 : (h * D) * x.out * (u * (π⁻¹ * k * π)) = h * x.out * (D * u) * (π⁻¹ * k * π) := by
      rw [mul_assoc h D, finiteIdeleDiagonal_algebraMap_comm c x.out]
      simp only [mul_assoc]
      rfl
    rw [e1, ← hππ]
    group
  show ClassSet.mk U ((ClassSet.mk U (x.out * π)).out * π) = x
  rw [hout, hstuff]
  conv_rhs => rw [← DoubleCoset.out_eq' _ _ x]
  exact ((DoubleCoset.eq _ _ _ _).2 ⟨h * D, Subgroup.mul_mem _ hh hDmem, u * (π⁻¹ * k * π),
    Subgroup.mul_mem _ hu hk', rfl⟩).symm

end ClassSet

/-! ## From the class set to the supersingular places -/

section Places

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [DecidableEq K] {N : ℕ} [NeZero N]
  {a b : ℚ}

/-- **Frobenius is an involution when it is a shift.** If a bijection `e` of the class set with the supersingular places
carries the shift by `π` to Frobenius, and the shift squares to the identity, then Frobenius on the supersingular places
is an involution `σ`. -/
theorem frob_involution_of_shift (data : ModularPolynomialData p) (hKr : KroneckerCongruence p data)
    {U : Subgroup (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ}
    {π : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ} (e : ClassSet U ≃ ↥(ssPlaces p N K))
    (hint : ∀ c, frobOnPlacesGeomLevel K N data hKr (e c).1 = (e (classSetShift U π c)).1)
    (hsh : ∀ c, classSetShift U π (classSetShift U π c) = c) :
    ∃ σ : Equiv.Perm ↥(ssPlaces p N K),
      (∀ x, frobOnPlacesGeomLevel K N data hKr x.1 = (σ x).1) ∧ ∀ x, σ (σ x) = x := by
  refine ⟨e.symm.trans ((Function.Involutive.toPerm _ hsh).trans e), fun x => ?_, fun x => ?_⟩
  · have := hint (e.symm x)
    rw [Equiv.apply_symm_apply] at this
    rw [this]
    rfl
  · show e (classSetShift U π (e.symm (e (classSetShift U π (e.symm x))))) = x
    rw [Equiv.symm_apply_apply, hsh, Equiv.apply_symm_apply]

open Classical in
/-- **The Čerednik–Drinfeld identity gives the intertwining.** If the Frobenius matrix on the supersingular places, read
through `e`, is the class-set Hecke matrix of `T`, and that matrix is the permutation matrix of the shift by `π`, then
Frobenius sends `e c` to `e (shift c)`. -/
theorem frob_eq_shift_of_matrix (data : ModularPolynomialData p) (hKr : KroneckerCongruence p data)
    {U : Subgroup (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ}
    {T : Set (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ}
    {π : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ} (e : ClassSet U ≃ ↥(ssPlaces p N K))
    (hCD : ∀ i j, ssFrobMatrixC p K N data hKr (e i) (e j) = classSetHeckeMatrix U T i j)
    (hT : classSetHeckeMatrix U T =
      Matrix.of (fun i j : ClassSet U => if classSetShift U π j = i then (1 : ℤ) else 0))
    (c : ClassSet U) :
    frobOnPlacesGeomLevel K N data hKr (e c).1 = (e (classSetShift U π c)).1 := by
  have h := hCD (classSetShift U π c) c
  rw [hT, Matrix.of_apply, if_pos rfl] at h
  simp only [ssFrobMatrixC, Matrix.of_apply] at h
  by_contra hne
  rw [if_neg hne] at h
  exact zero_ne_one h

end Places

end RH.OggShtuka
