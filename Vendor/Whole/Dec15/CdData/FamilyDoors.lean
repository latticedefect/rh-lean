import Vendor.Whole.Dec15.CdData.Families
import Vendor.Whole.Dec14.CdBalance.CdGamma
import Theorems.Thm_RH_Thesis_Ricci_CMFrob_classSetHeckeMatrix_primeHeckeSet_one_one_Lam0
import Theorems.Thm_RH_Thesis_Ricci_CMFrob_classSetHeckeMatrix_primeHeckeSet_one_one_Lam1
import Theorems.Thm_RH_Thesis_Ricci_CMFrob_frobOnPlacesGeomLevel_fixed_Lam0
import Theorems.Thm_RH_Thesis_Ricci_CMFrob_frobOnPlacesGeomLevel_fixed_Lam1
import Definitions.Def_RH_Thesis_Bridge167

/-!
# The family doors: `hdef` discharged

The record's theorems on `Lam1 k ⊆ ℍ[ℚ, −1, −(4k + 3)]` and `Lam0 k ⊆ ℍ[ℚ, −3, −(3k + 2)]` took
`IsDefiniteRamifiedExactlyAt` as a hypothesis. The family theorems (`isDefiniteRamifiedExactlyAt_neg_one_family`,
`_neg_three_family`) discharge it whenever `p = 4k + 3` or `p = 3k + 2` (odd) is prime:

* **Čerednik–Drinfeld's `π` is `j`** (`cd_shift_jB_of_prime`, `cd_shift_jA_of_prime`): at every such prime;
* **the CM fixed point** (`classSetHeckeMatrix_primeHeckeSet_one_one_Lam0_of_prime`, `_Lam1_of_prime`,
  `frobOnPlacesGeomLevel_fixed_Lam0_of_prime`, `_Lam1_of_prime`): the class of `1` is fixed by the level Hecke operator and
  by Frobenius;
* **`167`** (`isDefiniteRamifiedExactlyAt_167`, `bridge167OfNegOne`): `(−1, −167)` at `167`, the input `Order167` and
  `Bridge167` name; a `Bridge167` on an order of `ℍ[ℚ, −1, −167]` needs only its class-set data.
-/

set_option autoImplicit false

noncomputable section

open IsDedekindDomain NumberField QuaternionAlgebra CerednikDrinfeld RH.Thesis.Ricci.CMOrders ModularCurve
open AlgebraicCurve RH.CdBalance
open scoped Quaternion TensorProduct Pointwise

namespace RH.CdData

section Gamma

/-- `cd_shift_jB` with `hdef` discharged by the family theorem: no hypothesis on the algebra. -/
theorem cd_shift_jB_of_prime (m : ℤ) (p : ℕ) [hp : Fact p.Prime] (hpm : (p : ℤ) = 4 * m + 3) :
    ∃ γ : (BB m)ˣ, (γ : BB m) = jB m ∧
      Submodule.finiteIdeleDiagonal (BB m) γ ∈ primeHeckeSet (Lam1 m) p ∧
      ∃ π : (BB m ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ,
        primeHeckeSet (Lam1 m) p = {h | ∃ u ∈ Submodule.finiteIdeleStabilizer (Lam1 m), h = π * u} ∧
        classSetShift (Submodule.finiteIdeleStabilizer (Lam1 m)) (Submodule.finiteIdeleDiagonal (BB m) γ) =
          classSetShift (Submodule.finiteIdeleStabilizer (Lam1 m)) π := by
  have hdef : IsDefiniteRamifiedExactlyAt (-1) (-(4 * (m : ℚ) + 3)) p := by
    rw [show (4 * (m : ℚ) + 3) = (p : ℚ) by exact_mod_cast hpm.symm]
    exact isDefiniteRamifiedExactlyAt_neg_one_family p hp.out (by omega)
  exact cd_shift_jB m p hpm hdef

/-- `cd_shift_jA` with `hdef` discharged by the family theorem: no hypothesis on the algebra. -/
theorem cd_shift_jA_of_prime (m : ℤ) (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (hpm : (p : ℤ) = 3 * m + 2) :
    ∃ γ : (BA m)ˣ, (γ : BA m) = jA m ∧
      Submodule.finiteIdeleDiagonal (BA m) γ ∈ primeHeckeSet (Lam0 m) p ∧
      ∃ π : (BA m ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ,
        primeHeckeSet (Lam0 m) p = {h | ∃ u ∈ Submodule.finiteIdeleStabilizer (Lam0 m), h = π * u} ∧
        classSetShift (Submodule.finiteIdeleStabilizer (Lam0 m)) (Submodule.finiteIdeleDiagonal (BA m) γ) =
          classSetShift (Submodule.finiteIdeleStabilizer (Lam0 m)) π := by
  have hdef : IsDefiniteRamifiedExactlyAt (-3) (-(3 * (m : ℚ) + 2)) p := by
    rw [show (3 * (m : ℚ) + 2) = (p : ℚ) by exact_mod_cast hpm.symm]
    exact isDefiniteRamifiedExactlyAt_neg_three_family p hp.out (by omega) hp2
  exact cd_shift_jA m p hp2 hpm hdef

end Gamma

section CMFrob

/-- `RH.Thesis.Ricci.CMFrob.classSetHeckeMatrix_primeHeckeSet_one_one_Lam0` with `hdef` discharged by the family theorem. -/
theorem classSetHeckeMatrix_primeHeckeSet_one_one_Lam0_of_prime (k : ℤ) (p : ℕ) (hp : (p : ℤ) = 3 * k + 2) (hpp : p.Prime)
    (hp2 : p ≠ 2) {N : ℕ}
    (hS : IsEichlerOrder (Lam0 k) N) :
    classSetHeckeMatrix (Submodule.finiteIdeleStabilizer (Lam0 k)) (primeHeckeSet (Lam0 k) p)
      (ClassSet.mk (Submodule.finiteIdeleStabilizer (Lam0 k)) 1)
      (ClassSet.mk (Submodule.finiteIdeleStabilizer (Lam0 k)) 1) = 1 := by
  have hdef : IsDefiniteRamifiedExactlyAt (-3) (-(3 * (k : ℚ) + 2)) p := by
    rw [show (3 * (k : ℚ) + 2) = (p : ℚ) by exact_mod_cast hp.symm]
    exact isDefiniteRamifiedExactlyAt_neg_three_family p hpp (by omega) hp2
  exact RH.Thesis.Ricci.CMFrob.classSetHeckeMatrix_primeHeckeSet_one_one_Lam0 k p hp hpp hp2 hdef hS

/-- `RH.Thesis.Ricci.CMFrob.classSetHeckeMatrix_primeHeckeSet_one_one_Lam1` with `hdef` discharged by the family theorem. -/
theorem classSetHeckeMatrix_primeHeckeSet_one_one_Lam1_of_prime (k : ℤ) (p : ℕ) (hp : (p : ℤ) = 4 * k + 3) (hpp : p.Prime) {N : ℕ}
    (hS : IsEichlerOrder (Lam1 k) N) :
    classSetHeckeMatrix (Submodule.finiteIdeleStabilizer (Lam1 k)) (primeHeckeSet (Lam1 k) p)
      (ClassSet.mk (Submodule.finiteIdeleStabilizer (Lam1 k)) 1)
      (ClassSet.mk (Submodule.finiteIdeleStabilizer (Lam1 k)) 1) = 1 := by
  have hdef : IsDefiniteRamifiedExactlyAt (-1) (-(4 * (k : ℚ) + 3)) p := by
    rw [show (4 * (k : ℚ) + 3) = (p : ℚ) by exact_mod_cast hp.symm]
    exact isDefiniteRamifiedExactlyAt_neg_one_family p hpp (by omega)
  exact RH.Thesis.Ricci.CMFrob.classSetHeckeMatrix_primeHeckeSet_one_one_Lam1 k p hp hpp hdef hS

set_option synthInstance.maxHeartbeats 1600000 in
set_option maxHeartbeats 4000000 in
/-- `RH.Thesis.Ricci.CMFrob.frobOnPlacesGeomLevel_fixed_Lam0` with `hdef` discharged by the family theorem. -/
theorem frobOnPlacesGeomLevel_fixed_Lam0_of_prime (k : ℤ)
    {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ]
    (q' : ℕ) [Fact q'.Prime] (hq' : (q' : ℤ) = 3 * k + 2) (hq'2 : q' ≠ 2)
    [CharP κ q'] [Algebra (ZMod q') κ] [Algebra.IsAlgebraic (ZMod q') κ]
    (X₁ : WeierstrassCurve κ) [X₁.IsElliptic] (hss : ∀ P : X₁.toAffine.Point, q' • P = 0 → P = 0)
    (Λ₁ : Submodule ℤ (BA k)) (hΛ₁ : IsMaximalOrder Λ₁)
    (θ₁ : ↥(WeierstrassCurve.rationalEndSubring κ X₁) →+* (BA k))
    (hθ₁ : Function.Injective θ₁) (hθ₁Λ : Set.range θ₁ = (Λ₁ : Set (BA k)))
    (N : ℕ) [NeZero N] (hq'N : ¬ q' ∣ N)
    (m : (BA k ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (hm₁ : ((m : (BA k ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : (BA k ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (hmN : ((N : ℕ) : ℚ) • ((m⁻¹ : (BA k ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : (BA k ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (hm : IsMaximalOrder (Submodule.conjByFiniteIdele Λ₁ m))
    (R : Submodule ℤ (BA k)) (hR : R = Λ₁ ⊓ Submodule.conjByFiniteIdele Λ₁ m)
    (hRN : R.toAddSubgroup.relIndex Λ₁.toAddSubgroup = N)
    (e : ClassSet (Submodule.finiteIdeleStabilizer R) ≃ ↥(ssPlaces q' N κ))
    (he : (∀ (x : (BA k ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) (W : WeierstrassCurve κ) [W.IsElliptic]
        (χ : X₁.toAffine.Point →+ W.toAffine.Point), χ ∈ WeierstrassCurve.rationalHomSet κ X₁ W → χ ≠ 0 →
        ∀ d : (BA k)ˣ, θ₁ '' WeierstrassCurve.kernelIdealSet κ X₁ W χ =
          star '' ((d • Submodule.ofFiniteIdele Λ₁ x : Submodule ℤ (BA k)) : Set (BA k)) →
        ∀ (W' : WeierstrassCurve κ) [W'.IsElliptic] (ψ : W.toAffine.Point →+ W'.toAffine.Point),
          ψ ∈ WeierstrassCurve.rationalHomSet κ W W' →
        ∀ (ψ' : W'.toAffine.Point →+ W.toAffine.Point), ψ' ∈ WeierstrassCurve.rationalHomSet κ W' W →
          ψ'.comp ψ = (N : ℕ) • AddMonoidHom.id _ → ψ.comp ψ' = (N : ℕ) • AddMonoidHom.id _ →
        θ₁ '' WeierstrassCurve.kernelIdealSet κ X₁ W' (ψ.comp χ) =
          star '' ((d • Submodule.ofFiniteIdele Λ₁ (x * m) : Submodule ℤ (BA k)) : Set (BA k)) →
        IsAddCyclic ψ.ker → Nat.card ψ.ker = N →
        (e (ClassSet.mk (Submodule.finiteIdeleStabilizer R) x)).1.toValuationSubring =
          (moduliPlace κ N W ψ.ker).toValuationSubring.comap
            (IntermediateField.inclusion (modularFunctionFieldC_le_full κ N)).toRingHom))
    (data : ModularPolynomialData q') (hKr : KroneckerCongruence q' data)
    (hRL : R = Lam0 k) :
    frobOnPlacesGeomLevel κ N data hKr (e (ClassSet.mk (Submodule.finiteIdeleStabilizer R) 1)).1 =
        (e (ClassSet.mk (Submodule.finiteIdeleStabilizer R) 1)).1 ∧
      ssFrobMatrixC q' κ N data hKr (e (ClassSet.mk (Submodule.finiteIdeleStabilizer R) 1))
        (e (ClassSet.mk (Submodule.finiteIdeleStabilizer R) 1)) = 1 := by
  have hdef : IsDefiniteRamifiedExactlyAt (-3) (-(3 * (k : ℚ) + 2)) q' := by
    rw [show (3 * (k : ℚ) + 2) = (q' : ℚ) by exact_mod_cast hq'.symm]
    exact isDefiniteRamifiedExactlyAt_neg_three_family q' Fact.out (by omega) hq'2
  exact RH.Thesis.Ricci.CMFrob.frobOnPlacesGeomLevel_fixed_Lam0 k q' hq' hq'2 X₁ hss hdef Λ₁ hΛ₁ θ₁ hθ₁ hθ₁Λ N hq'N m hm₁ hmN hm R hR hRN e he data hKr hRL

set_option synthInstance.maxHeartbeats 1600000 in
set_option maxHeartbeats 4000000 in
/-- `RH.Thesis.Ricci.CMFrob.frobOnPlacesGeomLevel_fixed_Lam1` with `hdef` discharged by the family theorem. -/
theorem frobOnPlacesGeomLevel_fixed_Lam1_of_prime (k : ℤ)
    {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ]
    (q' : ℕ) [Fact q'.Prime] (hq' : (q' : ℤ) = 4 * k + 3)
    [CharP κ q'] [Algebra (ZMod q') κ] [Algebra.IsAlgebraic (ZMod q') κ]
    (X₁ : WeierstrassCurve κ) [X₁.IsElliptic] (hss : ∀ P : X₁.toAffine.Point, q' • P = 0 → P = 0)
    (Λ₁ : Submodule ℤ (BB k)) (hΛ₁ : IsMaximalOrder Λ₁)
    (θ₁ : ↥(WeierstrassCurve.rationalEndSubring κ X₁) →+* (BB k))
    (hθ₁ : Function.Injective θ₁) (hθ₁Λ : Set.range θ₁ = (Λ₁ : Set (BB k)))
    (N : ℕ) [NeZero N] (hq'N : ¬ q' ∣ N)
    (m : (BB k ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (hm₁ : ((m : (BB k ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : (BB k ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (hmN : ((N : ℕ) : ℚ) • ((m⁻¹ : (BB k ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : (BB k ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (hm : IsMaximalOrder (Submodule.conjByFiniteIdele Λ₁ m))
    (R : Submodule ℤ (BB k)) (hR : R = Λ₁ ⊓ Submodule.conjByFiniteIdele Λ₁ m)
    (hRN : R.toAddSubgroup.relIndex Λ₁.toAddSubgroup = N)
    (e : ClassSet (Submodule.finiteIdeleStabilizer R) ≃ ↥(ssPlaces q' N κ))
    (he : (∀ (x : (BB k ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) (W : WeierstrassCurve κ) [W.IsElliptic]
        (χ : X₁.toAffine.Point →+ W.toAffine.Point), χ ∈ WeierstrassCurve.rationalHomSet κ X₁ W → χ ≠ 0 →
        ∀ d : (BB k)ˣ, θ₁ '' WeierstrassCurve.kernelIdealSet κ X₁ W χ =
          star '' ((d • Submodule.ofFiniteIdele Λ₁ x : Submodule ℤ (BB k)) : Set (BB k)) →
        ∀ (W' : WeierstrassCurve κ) [W'.IsElliptic] (ψ : W.toAffine.Point →+ W'.toAffine.Point),
          ψ ∈ WeierstrassCurve.rationalHomSet κ W W' →
        ∀ (ψ' : W'.toAffine.Point →+ W.toAffine.Point), ψ' ∈ WeierstrassCurve.rationalHomSet κ W' W →
          ψ'.comp ψ = (N : ℕ) • AddMonoidHom.id _ → ψ.comp ψ' = (N : ℕ) • AddMonoidHom.id _ →
        θ₁ '' WeierstrassCurve.kernelIdealSet κ X₁ W' (ψ.comp χ) =
          star '' ((d • Submodule.ofFiniteIdele Λ₁ (x * m) : Submodule ℤ (BB k)) : Set (BB k)) →
        IsAddCyclic ψ.ker → Nat.card ψ.ker = N →
        (e (ClassSet.mk (Submodule.finiteIdeleStabilizer R) x)).1.toValuationSubring =
          (moduliPlace κ N W ψ.ker).toValuationSubring.comap
            (IntermediateField.inclusion (modularFunctionFieldC_le_full κ N)).toRingHom))
    (data : ModularPolynomialData q') (hKr : KroneckerCongruence q' data)
    (hRL : R = Lam1 k) :
    frobOnPlacesGeomLevel κ N data hKr (e (ClassSet.mk (Submodule.finiteIdeleStabilizer R) 1)).1 =
        (e (ClassSet.mk (Submodule.finiteIdeleStabilizer R) 1)).1 ∧
      ssFrobMatrixC q' κ N data hKr (e (ClassSet.mk (Submodule.finiteIdeleStabilizer R) 1))
        (e (ClassSet.mk (Submodule.finiteIdeleStabilizer R) 1)) = 1 := by
  have hdef : IsDefiniteRamifiedExactlyAt (-1) (-(4 * (k : ℚ) + 3)) q' := by
    rw [show (4 * (k : ℚ) + 3) = (q' : ℚ) by exact_mod_cast hq'.symm]
    exact isDefiniteRamifiedExactlyAt_neg_one_family q' Fact.out (by omega)
  exact RH.Thesis.Ricci.CMFrob.frobOnPlacesGeomLevel_fixed_Lam1 k q' hq' X₁ hss hdef Λ₁ hΛ₁ θ₁ hθ₁ hθ₁Λ N hq'N m hm₁ hmN hm R hR hRN e he data hKr hRL

end CMFrob

section At167

open RH.Thesis.Ramanujan167

/-- **`ℍ[ℚ, −1, −167]` is definite and ramified exactly at `167`** (`167 ≡ 3 mod 4`). -/
theorem isDefiniteRamifiedExactlyAt_167 : IsDefiniteRamifiedExactlyAt (-1 : ℚ) (-167) 167 := by
  have := isDefiniteRamifiedExactlyAt_neg_one_family 167 (by norm_num) (by norm_num)
  push_cast at this
  exact this

/-- **`ℍ[ℚ, −3, −167]` is definite and ramified exactly at `167`** (`167 ≡ 2 mod 3`). -/
theorem isDefiniteRamifiedExactlyAt_167_neg_three : IsDefiniteRamifiedExactlyAt (-3 : ℚ) (-167) 167 := by
  have := isDefiniteRamifiedExactlyAt_neg_three_family 167 (by norm_num) (by norm_num) (by norm_num)
  push_cast at this
  exact this

/-- **A `Bridge167` with its `hdef` field discharged**: on an Eichler order of level one of `ℍ[ℚ, −1, −167]`, the
bridge needs only the labelling of the class set by `Fin 15` and the match of the `2`-Hecke matrix with `brandt167`. -/
def bridge167OfNegOne (S : Submodule ℤ ℍ[ℚ, -1, -167]) (hS : IsEichlerOrder S 1)
    (e : ClassSet (Submodule.finiteIdeleStabilizer S) ≃ Fin 15)
    (hT2 : ∀ i j, classSetHeckeMatrix (Submodule.finiteIdeleStabilizer S) (primeHeckeSet S 2) (e.symm i) (e.symm j)
      = brandt167 i j) : RH.Thesis.Bridge167.Bridge167 S :=
  ⟨isDefiniteRamifiedExactlyAt_167, hS, e, hT2⟩

end At167

end RH.CdData
