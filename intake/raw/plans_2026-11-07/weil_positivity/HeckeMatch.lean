import Mathlib
import Vendor.FLT.Definitions.Def_QuaternionAlgebra_EichlerOrder
import Vendor.FLT.Definitions.Def_WeierstrassCurve_RationalEnd
import Vendor.FLT.Definitions.Def_WeierstrassCurve_KernelIdeal
import Vendor.FLT.Definitions.Def_CerednikDrinfeld_ClassSetGraph
import Vendor.FLT.Definitions.Def_ModularCurve_SSDegeneracyHecke
import Vendor.FLT.Definitions.Def_ModularCurve_ModuliPlace
import P2M.Util
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_exists_mem_rationalHomSet_eq_smul_of_forall_smul_eq_zero
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_neg_mem_rationalHomSet
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_add_mem_rationalHomSet
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_nonempty_torsionBy_addEquiv_zmod_prod_of_isAlgClosed
import Vendor.FLT.Theorems.Thm_AddCommGroup_natCard_isAddCyclic_addSubgroup_eq_dedekindPsi_of_addEquiv_torsionBy
import Vendor.FLT.Theorems.Thm_ModularCurve_dedekindPsi_prime
import Vendor.FLT.Theorems.Thm_QuaternionAlgebra_IsOrder_mem_finiteIdeleStabilizer_iff_forall_map_finiteAdeleEvalAt_mem_localBoxUnits
import Vendor.FLT.Theorems.Thm_CerednikDrinfeld_forall_exists_natCard_eq_image_setOf_comp_eq_star_smul_ofFiniteIdele_mul_of_mem_primeHeckeSet
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_exists_quotient_dualPair_kernelIdealSet_comp_eq
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_forall_smul_eq_zero_of_mem_rationalHomSet_of_forall_smul_eq_zero
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_surjective_of_mem_rationalHomSet
import Vendor.FLT.Theorems.Thm_Submodule_ofFiniteIdele_eq_ofFiniteIdele_iff
import Vendor.FLT.P2M.Sol.S_CerednikDrinfeld_forall_exists_natCard_eq_image_setOf_comp_eq_star_smul_ofFiniteIdele_mul_of_mem_primeHeckeSet
import Vendor.FLT.Theorems.Thm_Submodule_finiteAdeleBox_conjByFiniteIdele
import Vendor.FLT.Theorems.Thm_Submodule_mem_finiteAdeleBox_iff_forall_finiteAdeleEvalAt_mem_localBox
import Vendor.FLT.Theorems.Thm_Submodule_localBox_inf
import Vendor.FLT.Theorems.Thm_QuaternionAlgebra_IsOrder_conjByFiniteIdele
import Vendor.FLT.Theorems.Thm_CerednikDrinfeld_exists_kernelIdealSet_realisation_isAddCyclic_ker_of_inf_conjByFiniteIdele
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_comp_mem_rationalHomSet
import Vendor.FLT.P2M.Sol.S_CerednikDrinfeld_ssFrobMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet_of_forall_toValuationSubring_eq_comap_moduliPlace

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
open scoped Quaternion TensorProduct NumberField Pointwise
open QuaternionAlgebra CerednikDrinfeld ModularCurve AlgebraicCurve

namespace HeckeMatch

/-- A rational isogeny `φ : E → V` with kernel `D` and a rational dual `φ'` with `φ' ∘ φ = n`, `φ ∘ φ' = n`. -/
structure IsogQuot {κ : Type} [Field κ] [DecidableEq κ] (E : WeierstrassCurve κ)
    (D : AddSubgroup E.toAffine.Point) (n : ℕ) where
  V : WeierstrassCurve κ
  [ell : V.IsElliptic]
  φ : E.toAffine.Point →+ V.toAffine.Point
  mem : φ ∈ WeierstrassCurve.rationalHomSet κ E V
  φ' : V.toAffine.Point →+ E.toAffine.Point
  mem' : φ' ∈ WeierstrassCurve.rationalHomSet κ V E
  ker_eq : φ.ker = D
  comp_left : φ'.comp φ = n • AddMonoidHom.id _
  comp_right : φ.comp φ' = n • AddMonoidHom.id _

/-- The valuation subring on the level-`N` function field cut out by the moduli place of `(E, C)`. -/
noncomputable def resVS (κ : Type) [Field κ] [DecidableEq κ] (N : ℕ) [NeZero N] (E : WeierstrassCurve κ)
    (C : AddSubgroup E.toAffine.Point) : ValuationSubring (modularFunctionFieldC κ N) :=
  (moduliPlace κ N E C).toValuationSubring.comap
    (IntermediateField.inclusion (modularFunctionFieldC_le_full κ N)).toRingHom

/-- Open geometric input (G): at a supersingular place `x` of level `N` that is the moduli place of `(E, C)`,
the `ℓ`-correspondence column `ssHeckeMatrixC · x` counts the order-`ℓ` subgroups `D` of `E` by the moduli place
of `(E/D, image of C)`. -/
def GeomFibreCount (q' : ℕ) (κ : Type) [Field κ] [DecidableEq κ] (N : ℕ) [NeZero N] (ℓ : ℕ) [NeZero ℓ]
    (hα : (heckeAlphaC κ N ℓ).toRingHom.IsIntegral) (hβ : (heckeBetaC κ N ℓ).toRingHom.IsIntegral) : Prop :=
  ∀ (E : WeierstrassCurve κ) [E.IsElliptic] (C : AddSubgroup E.toAffine.Point), IsAddCyclic C → Nat.card C = N →
    ∀ x : ↥(ssPlaces q' N κ), x.1.toValuationSubring = resVS κ N E C →
    ∀ (Q : (D : {D : AddSubgroup E.toAffine.Point // Nat.card D = ℓ}) → IsogQuot E D.1 ℓ)
      (g : {D : AddSubgroup E.toAffine.Point // Nat.card D = ℓ} → ↥(ssPlaces q' N κ)),
      (∀ D, (g D).1.toValuationSubring = resVS κ N (Q D).V (C.map (Q D).φ)) →
      ∀ y : ↥(ssPlaces q' N κ), ssHeckeMatrixC q' κ N ℓ hα hβ y x = Nat.card {D // g D = y}

/-- Open quaternionic input (Q): for a realisation `(W, χ, d, W', ψ)` of the idele `x`, the cosets `hU`,
`h ∈ primeHeckeSet R ℓ`, are in bijection with the order-`ℓ` subgroups `D` of `W`, compatibly with kernel ideals:
the quotient by `D` realises `x * h`, and its level-`N` pushforward realises `x * h * m`. -/
def QuatCosetMatch {κ : Type} [Field κ] [DecidableEq κ] (X₁ : WeierstrassCurve κ) {a b : ℚ}
    (Λ₁ : Submodule ℤ ℍ[ℚ, a, b]) (θ₁ : ↥(WeierstrassCurve.rationalEndSubring κ X₁) →+* ℍ[ℚ, a, b])
    (N : ℕ) (m : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (R : Submodule ℤ ℍ[ℚ, a, b]) (ℓ : ℕ) : Prop :=
  ∀ (x : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) (W : WeierstrassCurve κ) [W.IsElliptic]
    (χ : X₁.toAffine.Point →+ W.toAffine.Point), χ ∈ WeierstrassCurve.rationalHomSet κ X₁ W → χ ≠ 0 →
    ∀ d : (ℍ[ℚ, a, b])ˣ, θ₁ '' WeierstrassCurve.kernelIdealSet κ X₁ W χ =
      star '' ((d • Submodule.ofFiniteIdele Λ₁ x : Submodule ℤ ℍ[ℚ, a, b]) : Set ℍ[ℚ, a, b]) →
    ∀ (W' : WeierstrassCurve κ) [W'.IsElliptic] (ψ : W.toAffine.Point →+ W'.toAffine.Point),
      ψ ∈ WeierstrassCurve.rationalHomSet κ W W' →
    ∀ (ψ' : W'.toAffine.Point →+ W.toAffine.Point), ψ' ∈ WeierstrassCurve.rationalHomSet κ W' W →
      ψ'.comp ψ = (N : ℕ) • AddMonoidHom.id _ → ψ.comp ψ' = (N : ℕ) • AddMonoidHom.id _ →
    θ₁ '' WeierstrassCurve.kernelIdealSet κ X₁ W' (ψ.comp χ) =
      star '' ((d • Submodule.ofFiniteIdele Λ₁ (x * m) : Submodule ℤ ℍ[ℚ, a, b]) : Set ℍ[ℚ, a, b]) →
    IsAddCyclic ψ.ker → Nat.card ψ.ker = N →
    ∃ (Φ : {c : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ ⧸ Submodule.finiteIdeleStabilizer R //
          ∃ h ∈ primeHeckeSet R ℓ, (h : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ ⧸
            Submodule.finiteIdeleStabilizer R) = c} ≃
        {D : AddSubgroup W.toAffine.Point // Nat.card D = ℓ})
      (Q : (D : {D : AddSubgroup W.toAffine.Point // Nat.card D = ℓ}) → IsogQuot W D.1 ℓ)
      (Q' : (D : {D : AddSubgroup W.toAffine.Point // Nat.card D = ℓ}) → IsogQuot (Q D).V (ψ.ker.map (Q D).φ) N),
      ∀ (h : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) (hh : h ∈ primeHeckeSet R ℓ),
        θ₁ '' WeierstrassCurve.kernelIdealSet κ X₁ (Q (Φ ⟨h, h, hh, rfl⟩)).V ((Q (Φ ⟨h, h, hh, rfl⟩)).φ.comp χ) =
          star '' ((d • Submodule.ofFiniteIdele Λ₁ (x * h) : Submodule ℤ ℍ[ℚ, a, b]) : Set ℍ[ℚ, a, b]) ∧
        θ₁ '' WeierstrassCurve.kernelIdealSet κ X₁ (Q' (Φ ⟨h, h, hh, rfl⟩)).V
            ((Q' (Φ ⟨h, h, hh, rfl⟩)).φ.comp ((Q (Φ ⟨h, h, hh, rfl⟩)).φ.comp χ)) =
          star '' ((d • Submodule.ofFiniteIdele Λ₁ (x * h * m) : Submodule ℤ ℍ[ℚ, a, b]) : Set ℍ[ℚ, a, b])

end HeckeMatch

namespace HeckeMatch

/-- The image of a cyclic subgroup of order `N` under a homomorphism whose kernel has prime order `ℓ ∤ N`
is cyclic of order `N`. -/
theorem isAddCyclic_map_and_natCard_map {A B : Type*} [AddCommGroup A] [AddCommGroup B] (φ : A →+ B)
    (ℓ N : ℕ) (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N) (hker : Nat.card φ.ker = ℓ)
    (C : AddSubgroup A) (hC : IsAddCyclic C) (hCN : Nat.card C = N) [NeZero N] :
    IsAddCyclic (C.map φ) ∧ Nat.card (C.map φ) = N := by
  set f := φ.addSubgroupMap C with hf
  have hsurj : Function.Surjective f := AddMonoidHom.addSubgroupMap_surjective φ C
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro P hP
    have hP' : φ (P : A) = 0 := by
      have := congrArg Subtype.val hP
      simpa [hf] using this
    have hfinC : Finite C := Nat.finite_of_card_ne_zero (by rw [hCN]; exact NeZero.ne N)
    have hfinK : Finite φ.ker := Nat.finite_of_card_ne_zero (by rw [hker]; exact hℓ.ne_zero)
    have h1 : addOrderOf P ∣ N := hCN ▸ addOrderOf_dvd_natCard P
    have h2 : addOrderOf (⟨(P : A), hP'⟩ : φ.ker) ∣ ℓ := hker ▸ addOrderOf_dvd_natCard _
    have h3 : addOrderOf (⟨(P : A), hP'⟩ : φ.ker) = addOrderOf P := by
      rw [AddSubgroup.addOrderOf_mk, ← AddSubgroup.addOrderOf_coe]
    rw [h3] at h2
    have h4 : addOrderOf P = 1 := by
      rcases (Nat.dvd_prime hℓ).mp h2 with h | h
      · exact h
      · exact absurd (h ▸ h1) hℓN
    exact AddMonoid.addOrderOf_eq_one_iff.mp h4
  have hbij : Function.Bijective f := ⟨hinj, hsurj⟩
  refine ⟨isAddCyclic_of_surjective f hsurj, ?_⟩
  rw [← hCN]
  exact (Nat.card_congr (Equiv.ofBijective f hbij)).symm

end HeckeMatch

namespace HeckeMatch

theorem classSet_mk_mul_out {a b : ℚ}
    (U : Subgroup (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (x h : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) :
    ClassSet.mk U (x * (h : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ ⧸ U).out) =
      ClassSet.mk U (x * h) := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U h
  rw [hu, ← mul_assoc]
  exact ClassSet.mk_mul_of_mem _ _ u.2

/-- Counting lemma: through a bijection `Φ` from the `T`-cosets to `S`, the Hecke incidence set at `(x, y)` is
equivalent to the `s ∈ S` whose shifted class `x * (Φ⁻¹ s).out` maps to `f y`. -/
def heckeIncidenceEquiv' {a b : ℚ}
    (U : Subgroup (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (T : Set (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (x : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) (y : ClassSet U)
    {S β : Type*} (Φ : {c : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ ⧸ U //
        ∃ h ∈ T, (h : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ ⧸ U) = c} ≃ S)
    (f : ClassSet U → β) (hf : Function.Injective f) :
    HeckeIncidence U T x y ≃ {s : S // f (ClassSet.mk U (x * (Φ.symm s).1.out)) = f y} where
  toFun c := ⟨Φ ⟨c.1, c.2.choose, c.2.choose_spec.1, c.2.choose_spec.2.1⟩, by
    rw [Equiv.symm_apply_apply]
    obtain ⟨hT, hc, hy⟩ := c.2.choose_spec
    show f (ClassSet.mk U (x * c.1.out)) = f y
    rw [← hc, classSet_mk_mul_out, hy]⟩
  invFun s := ⟨(Φ.symm s.1).1, by
    obtain ⟨h, hT, hc⟩ := (Φ.symm s.1).2
    refine ⟨h, hT, hc, ?_⟩
    apply hf
    rw [← s.2, ← hc, classSet_mk_mul_out]⟩
  left_inv c := by
    apply Subtype.ext
    simp only [Equiv.symm_apply_apply]
  right_inv s := by
    apply Subtype.ext
    simp only
    exact Φ.apply_symm_apply s.1

end HeckeMatch

namespace HeckeMatch

/-- Reduction: the `ℓ ≠ q'` Brandt match follows from the geometric fibre count (G) and the quaternionic coset
match (Q). -/
theorem ssHeckeMatrixC_eq_of_geom_of_quat
    {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ]
    (q' : ℕ) [Fact q'.Prime] [CharP κ q'] [Algebra (ZMod q') κ] [Algebra.IsAlgebraic (ZMod q') κ]
    (X₁ : WeierstrassCurve κ) [X₁.IsElliptic] (hss : ∀ P : X₁.toAffine.Point, q' • P = 0 → P = 0)
    (a b : ℚ) (hdef : IsDefiniteRamifiedExactlyAt a b q')
    (Λ₁ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ₁ : IsMaximalOrder Λ₁)
    (θ₁ : ↥(WeierstrassCurve.rationalEndSubring κ X₁) →+* ℍ[ℚ, a, b])
    (hθ₁ : Function.Injective θ₁) (hθ₁Λ : Set.range θ₁ = (Λ₁ : Set ℍ[ℚ, a, b]))
    (N : ℕ) [NeZero N] (hq'N : ¬ q' ∣ N)
    (m : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (hm₁ : ((m : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (hmN : ((N : ℕ) : ℚ) • ((m⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (hm : IsMaximalOrder (Submodule.conjByFiniteIdele Λ₁ m))
    (R : Submodule ℤ ℍ[ℚ, a, b]) (hR : R = Λ₁ ⊓ Submodule.conjByFiniteIdele Λ₁ m)
    (hRN : R.toAddSubgroup.relIndex Λ₁.toAddSubgroup = N)
    (e : ClassSet (Submodule.finiteIdeleStabilizer R) ≃ ↥(ssPlaces q' N κ))
    (he : (∀ (x : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) (W : WeierstrassCurve κ) [W.IsElliptic]
        (χ : X₁.toAffine.Point →+ W.toAffine.Point), χ ∈ WeierstrassCurve.rationalHomSet κ X₁ W → χ ≠ 0 →
        ∀ d : (ℍ[ℚ, a, b])ˣ, θ₁ '' WeierstrassCurve.kernelIdealSet κ X₁ W χ =
          star '' ((d • Submodule.ofFiniteIdele Λ₁ x : Submodule ℤ ℍ[ℚ, a, b]) : Set ℍ[ℚ, a, b]) →
        ∀ (W' : WeierstrassCurve κ) [W'.IsElliptic] (ψ : W.toAffine.Point →+ W'.toAffine.Point),
          ψ ∈ WeierstrassCurve.rationalHomSet κ W W' →
        ∀ (ψ' : W'.toAffine.Point →+ W.toAffine.Point), ψ' ∈ WeierstrassCurve.rationalHomSet κ W' W →
          ψ'.comp ψ = (N : ℕ) • AddMonoidHom.id _ → ψ.comp ψ' = (N : ℕ) • AddMonoidHom.id _ →
        θ₁ '' WeierstrassCurve.kernelIdealSet κ X₁ W' (ψ.comp χ) =
          star '' ((d • Submodule.ofFiniteIdele Λ₁ (x * m) : Submodule ℤ ℍ[ℚ, a, b]) : Set ℍ[ℚ, a, b]) →
        IsAddCyclic ψ.ker → Nat.card ψ.ker = N →
        (e (ClassSet.mk (Submodule.finiteIdeleStabilizer R) x)).1.toValuationSubring =
          (moduliPlace κ N W ψ.ker).toValuationSubring.comap
            (IntermediateField.inclusion (modularFunctionFieldC_le_full κ N)).toRingHom))
    (ℓ : ℕ) [hℓ : Fact ℓ.Prime] [NeZero ℓ] (hℓq' : ℓ ≠ q') (hℓN : ¬ ℓ ∣ N)
    (hα : (heckeAlphaC κ N ℓ).toRingHom.IsIntegral) (hβ : (heckeBetaC κ N ℓ).toRingHom.IsIntegral)
    (hG : GeomFibreCount q' κ N ℓ hα hβ) (hQ : QuatCosetMatch X₁ Λ₁ θ₁ N m R ℓ)
    (i j : ClassSet (Submodule.finiteIdeleStabilizer R)) :
    ssHeckeMatrixC q' κ N ℓ hα hβ (e i) (e j) =
      classSetHeckeMatrix (Submodule.finiteIdeleStabilizer R) (primeHeckeSet R ℓ) i j := by
  set x := j.out with hxdef
  have hj : ClassSet.mk (Submodule.finiteIdeleStabilizer R) x = j := Quotient.out_eq j
  obtain ⟨W, hWE, χ, hχ, hχ0, d, hreal, W', hW'E, ψ, hψ, ψ', hψ', h1, h2, hreal2, hcyc, hcard⟩ :=
    CerednikDrinfeld.exists_kernelIdealSet_realisation_isAddCyclic_ker_of_inf_conjByFiniteIdele q' X₁ hss a b hdef
      Λ₁ hΛ₁ θ₁ hθ₁ hθ₁Λ N hq'N m hm₁ hmN hm R hR hRN x
  have := hWE
  have := hW'E
  have hex := he x W χ hχ hχ0 d hreal W' ψ hψ ψ' hψ' h1 h2 hreal2 hcyc hcard
  obtain ⟨Φ, Q, Q', hΦ⟩ := hQ x W χ hχ hχ0 d hreal W' ψ hψ ψ' hψ' h1 h2 hreal2 hcyc hcard
  have hq'ℓ : ¬ q' ∣ ℓ := fun h =>
    hℓq' ((Nat.prime_dvd_prime_iff_eq (Fact.out : q'.Prime) hℓ.out).mp h).symm
  let g : {D : AddSubgroup W.toAffine.Point // Nat.card D = ℓ} → ↥(ssPlaces q' N κ) :=
    fun D => e (ClassSet.mk (Submodule.finiteIdeleStabilizer R) (x * (Φ.symm D).1.out))
  have hg : ∀ D, (g D).1.toValuationSubring = resVS κ N (Q D).V (ψ.ker.map (Q D).φ) := by
    intro D
    obtain ⟨h, hh, hc⟩ := (Φ.symm D).2
    have hD : Φ ⟨(h : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ ⧸ Submodule.finiteIdeleStabilizer R), h, hh, rfl⟩ = D := by
      have : (⟨(h : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ ⧸ Submodule.finiteIdeleStabilizer R), h, hh, rfl⟩ :
          {c : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ ⧸ Submodule.finiteIdeleStabilizer R //
            ∃ h ∈ primeHeckeSet R ℓ, (h : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ ⧸ Submodule.finiteIdeleStabilizer R) = c}) =
          Φ.symm D := Subtype.ext hc
      rw [this, Equiv.apply_symm_apply]
    have hgD : g D = e (ClassSet.mk (Submodule.finiteIdeleStabilizer R) (x * h)) := by
      show e (ClassSet.mk (Submodule.finiteIdeleStabilizer R) (x * (Φ.symm D).1.out)) = _
      rw [← hc, classSet_mk_mul_out]
    obtain ⟨hk1, hk2⟩ := hΦ h hh
    rw [hD] at hk1 hk2
    have := (Q D).ell
    have := (Q' D).ell
    have hχD : (Q D).φ.comp χ ∈ WeierstrassCurve.rationalHomSet κ X₁ (Q D).V :=
      WeierstrassCurve.comp_mem_rationalHomSet κ X₁ W (Q D).V hχ (Q D).mem
    have hχD0 : (Q D).φ.comp χ ≠ 0 :=
      P2MW.S_CerednikDrinfeld_ssFrobMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet_of_forall_toValuationSubring_eq_comap_moduliPlace.D3FROBSol.comp_ne_zero_of_dualPair
        q' X₁ W (Q D).V χ hχ hχ0 (Q D).φ (Q D).φ' ℓ hq'ℓ (Q D).comp_left
    have hkerD : Nat.card (Q D).φ.ker = ℓ := by rw [(Q D).ker_eq]; exact D.2
    obtain ⟨hcycD, hcardD⟩ := isAddCyclic_map_and_natCard_map (Q D).φ ℓ N hℓ.out hℓN hkerD ψ.ker hcyc hcard
    rw [← (Q' D).ker_eq] at hcycD hcardD
    have hexD := he (x * h) (Q D).V ((Q D).φ.comp χ) hχD hχD0 d hk1 (Q' D).V (Q' D).φ (Q' D).mem (Q' D).φ'
      (Q' D).mem' (Q' D).comp_left (Q' D).comp_right hk2 hcycD hcardD
    rw [hgD, hexD, (Q' D).ker_eq]
    rfl
  have hxj : (e j).1.toValuationSubring = resVS κ N W ψ.ker := by
    rw [← hj]; exact hex
  rw [hG W ψ.ker hcyc hcard (e j) hxj Q g hg (e i)]
  rw [classSetHeckeMatrix, Matrix.of_apply, heckeKernel]
  congr 1
  exact (Nat.card_congr (heckeIncidenceEquiv' (Submodule.finiteIdeleStabilizer R) (primeHeckeSet R ℓ) x i Φ e e.injective)).symm

end HeckeMatch

namespace HeckeMatch

/-- Universal property of a dual-pair isogeny of degree prime to the characteristic: a rational map killing
`ker ψ` factors rationally through `ψ`. -/
theorem exists_comp_eq_of_dualPair {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ]
    (q' : ℕ) [Fact q'.Prime] [CharP κ q']
    {W W' X : WeierstrassCurve κ} [W.IsElliptic] [W'.IsElliptic] [X.IsElliptic]
    (ψ : W.toAffine.Point →+ W'.toAffine.Point) (hψ : ψ ∈ WeierstrassCurve.rationalHomSet κ W W')
    (ψ' : W'.toAffine.Point →+ W.toAffine.Point) (hψ' : ψ' ∈ WeierstrassCurve.rationalHomSet κ W' W)
    (n : ℕ) [NeZero n] (hq'n : ¬ q' ∣ n) (h1' : ψ'.comp ψ = n • AddMonoidHom.id _)
    (h2 : ψ.comp ψ' = n • AddMonoidHom.id _)
    (σ : W.toAffine.Point →+ X.toAffine.Point) (hσ : σ ∈ WeierstrassCurve.rationalHomSet κ W X)
    (hker : ∀ P ∈ ψ.ker, σ P = 0) :
    ∃ ρ ∈ WeierstrassCurve.rationalHomSet κ W' X, σ = ρ.comp ψ := by
  have hn : ((n : ℕ) : κ) ≠ 0 := fun h => hq'n ((CharP.cast_eq_zero_iff κ q' n).mp h)
  have hσψ' : σ.comp ψ' ∈ WeierstrassCurve.rationalHomSet κ W' X :=
    WeierstrassCurve.comp_mem_rationalHomSet κ W' W X hψ' hσ
  have hk : ∀ P : W'.toAffine.Point, (n : ℤ) • P = 0 → σ.comp ψ' P = 0 := by
    intro P hP
    apply hker
    show ψ (ψ' P) = 0
    have := DFunLike.congr_fun h2 P
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_smul, Pi.smul_apply,
      AddMonoidHom.id_apply] at this
    rw [this, ← natCast_zsmul]
    exact hP
  obtain ⟨ρ, hρ, hρeq⟩ := WeierstrassCurve.exists_mem_rationalHomSet_eq_smul_of_forall_smul_eq_zero κ W' X hn hσψ' hk
  let ρ' : W'.toAffine.Point →+ X.toAffine.Point := ρ
  have hρ' : ρ' ∈ WeierstrassCurve.rationalHomSet κ W' X := hρ
  refine ⟨ρ', hρ', ?_⟩
  by_contra hne
  set f : W.toAffine.Point →+ X.toAffine.Point := ρ'.comp ψ + -σ with hf
  have hfmem : f ∈ WeierstrassCurve.rationalHomSet κ W X :=
    WeierstrassCurve.add_mem_rationalHomSet κ W X (WeierstrassCurve.comp_mem_rationalHomSet κ W W' X hψ hρ')
      (WeierstrassCurve.neg_mem_rationalHomSet κ W X hσ)
  have hf0 : f ≠ 0 := by
    intro h0
    apply hne
    have : ρ'.comp ψ = σ := by
      have h0' : ρ'.comp ψ + -σ = 0 := h0
      exact (add_neg_eq_zero.mp h0')
    exact this.symm
  have hnf : ((n : ℕ) • AddMonoidHom.id X.toAffine.Point).comp f = 0 := by
    ext P
    show (n : ℕ) • (ρ' (ψ P) + -σ P) = 0
    have h1 : σ (ψ' (ψ P)) = (n : ℤ) • ρ' (ψ P) := hρeq (ψ P)
    have h3 : ψ' (ψ P) = (n : ℕ) • P := by simpa using DFunLike.congr_fun h1' P
    rw [h3, map_nsmul, ← natCast_zsmul] at h1
    rw [smul_add, smul_neg, ← natCast_zsmul, ← natCast_zsmul, ← h1, add_neg_cancel]
  exact P2MW.S_CerednikDrinfeld_ssFrobMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet_of_forall_toValuationSubring_eq_comap_moduliPlace.D3FROBSol.comp_ne_zero_of_dualPair
    q' W X X f hfmem hf0 ((n : ℕ) • AddMonoidHom.id X.toAffine.Point) (AddMonoidHom.id X.toAffine.Point) n hq'n
    (by rw [AddMonoidHom.id_comp]) hnf

end HeckeMatch

namespace HeckeMatch

/-- An elliptic curve over an algebraically closed field of characteristic prime to `ℓ` has exactly `ℓ + 1`
subgroups of order `ℓ`. -/
theorem natCard_addSubgroup_eq_prime {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ]
    (W : WeierstrassCurve κ) [W.IsElliptic] (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓκ : (ℓ : κ) ≠ 0) :
    Nat.card {D : AddSubgroup W.toAffine.Point // Nat.card D = ℓ} = ℓ + 1 := by
  haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨eT⟩ := WeierstrassCurve.nonempty_torsionBy_addEquiv_zmod_prod_of_isAlgClosed (K := κ) W hℓκ
  have h := AddCommGroup.natCard_isAddCyclic_addSubgroup_eq_dedekindPsi_of_addEquiv_torsionBy ℓ eT
  rw [ModularCurve.dedekindPsi_prime hℓ] at h
  refine Eq.trans ?_ h
  refine Nat.card_congr (Equiv.subtypeEquivRight fun D => ?_)
  constructor
  · intro hD
    exact ⟨isAddCyclic_of_prime_card hD, hD⟩
  · exact fun h => h.2

theorem star_image_smul_inf {a b : ℚ} (d : (ℍ[ℚ, a, b])ˣ) (A B : Submodule ℤ ℍ[ℚ, a, b]) :
    star '' ((d • (A ⊓ B) : Submodule ℤ ℍ[ℚ, a, b]) : Set ℍ[ℚ, a, b]) =
      star '' ((d • A : Submodule ℤ ℍ[ℚ, a, b]) : Set ℍ[ℚ, a, b]) ∩
        star '' ((d • B : Submodule ℤ ℍ[ℚ, a, b]) : Set ℍ[ℚ, a, b]) := by
  rw [← Set.image_inter star_injective]
  congr 1
  ext w
  simp only [SetLike.mem_coe, Set.mem_inter_iff, Units.smul_def, Submodule.mem_smul_pointwise_iff_exists,
    Submodule.mem_inf]
  constructor
  · rintro ⟨z, ⟨hzA, hzB⟩, rfl⟩
    exact ⟨⟨z, hzA, rfl⟩, ⟨z, hzB, rfl⟩⟩
  · rintro ⟨⟨z, hzA, rfl⟩, ⟨z', hzB, hzz⟩⟩
    have : z' = z := by
      have := congrArg (fun t => ((d⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * t) hzz
      simpa [smul_eq_mul, ← mul_assoc] using this
    exact ⟨z, ⟨hzA, this ▸ hzB⟩, rfl⟩

theorem finiteIdeleStabilizer_le {a b : ℚ} {R Λ : Submodule ℤ ℍ[ℚ, a, b]} (hR : IsOrder R) (hΛ : IsOrder Λ)
    (hle : R ≤ Λ) : Submodule.finiteIdeleStabilizer R ≤ Submodule.finiteIdeleStabilizer Λ := by
  intro u hu
  rw [IsOrder.mem_finiteIdeleStabilizer_iff_forall_map_finiteAdeleEvalAt_mem_localBoxUnits R hR] at hu
  rw [IsOrder.mem_finiteIdeleStabilizer_iff_forall_map_finiteAdeleEvalAt_mem_localBoxUnits Λ hΛ]
  intro v
  obtain ⟨h1, h2⟩ := hu v
  have hmono : (Submodule.localBox R v : Set (ℍ[ℚ, a, b] ⊗[ℚ] v.adicCompletion ℚ)) ⊆ Submodule.localBox Λ v :=
    AddSubgroup.closure_mono (by rintro x ⟨z, hz, c, hc, rfl⟩; exact ⟨z, hle hz, c, hc, rfl⟩)
  exact ⟨hmono h1, hmono h2⟩

end HeckeMatch

namespace HeckeMatch

/-- Reduction of (Q) to four adelic statements `hL1`, `hL3`, `hL4`, `hL5`. -/
theorem quatCosetMatch_of_local
    {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ]
    (q' : ℕ) [Fact q'.Prime] [CharP κ q'] [Algebra (ZMod q') κ] [Algebra.IsAlgebraic (ZMod q') κ]
    (X₁ : WeierstrassCurve κ) [X₁.IsElliptic] (hss : ∀ P : X₁.toAffine.Point, q' • P = 0 → P = 0)
    (a b : ℚ) (hdef : IsDefiniteRamifiedExactlyAt a b q')
    (Λ₁ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ₁ : IsMaximalOrder Λ₁)
    (θ₁ : ↥(WeierstrassCurve.rationalEndSubring κ X₁) →+* ℍ[ℚ, a, b])
    (hθ₁ : Function.Injective θ₁) (hθ₁Λ : Set.range θ₁ = (Λ₁ : Set ℍ[ℚ, a, b]))
    (N : ℕ) [NeZero N] (hq'N : ¬ q' ∣ N)
    (m : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (R : Submodule ℤ ℍ[ℚ, a, b]) (hRo : IsOrder R) (hRΛ : R ≤ Λ₁)
    (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (hℓq' : ℓ ≠ q') (hℓN : ¬ ℓ ∣ N)
    (hL1 : primeHeckeSet R ℓ ⊆ primeHeckeSet Λ₁ ℓ)
    (hL3 : ∀ h₁ ∈ primeHeckeSet R ℓ, ∀ h₂ ∈ primeHeckeSet R ℓ,
      h₁⁻¹ * h₂ ∈ Submodule.finiteIdeleStabilizer Λ₁ → h₁⁻¹ * h₂ ∈ Submodule.finiteIdeleStabilizer R)
    (hL4 : ∃ s : Fin (ℓ + 1) → (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ,
      (∀ i, s i ∈ primeHeckeSet R ℓ) ∧ Function.Injective (fun i => (s i :
        (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ ⧸ Submodule.finiteIdeleStabilizer R)))
    (hL5 : ∀ x : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ, ∀ h ∈ primeHeckeSet R ℓ,
      Submodule.ofFiniteIdele Λ₁ (x * h * m) = Submodule.ofFiniteIdele Λ₁ (x * h) ⊓ Submodule.ofFiniteIdele Λ₁ (x * m)) :
    QuatCosetMatch X₁ Λ₁ θ₁ N m R ℓ := by
  intro x W _ χ hχ hχ0 d hreal W' _ ψ hψ ψ' hψ' h1 h2 hreal2 hcyc hcard
  have hℓκ : ((ℓ : ℕ) : κ) ≠ 0 := fun h =>
    hℓq' ((Nat.prime_dvd_prime_iff_eq (Fact.out : q'.Prime) hℓ.out).mp ((CharP.cast_eq_zero_iff κ q' ℓ).mp h)).symm
  have hssW : ∀ P : W.toAffine.Point, q' • P = 0 → P = 0 :=
    WeierstrassCurve.forall_smul_eq_zero_of_mem_rationalHomSet_of_forall_smul_eq_zero q' X₁ hss W χ hχ hχ0
  have hχs : Function.Surjective χ := WeierstrassCurve.surjective_of_mem_rationalHomSet κ hχ hχ0
  have hfinD : ∀ D : {D : AddSubgroup W.toAffine.Point // Nat.card D = ℓ}, (D.1 : Set W.toAffine.Point).Finite := by
    intro D
    have : Finite D.1 := Nat.finite_of_card_ne_zero (by rw [D.2]; exact hℓ.out.ne_zero)
    exact Set.toFinite _
  have hQex := fun D : {D : AddSubgroup W.toAffine.Point // Nat.card D = ℓ} =>
    WeierstrassCurve.exists_quotient_dualPair_kernelIdealSet_comp_eq q' X₁ W hssW χ D.1 (hfinD D)
  choose V hVE φ hφ φ' hφ' hker hUP hc1 hc2 hKI using hQex
  let Q : (D : {D : AddSubgroup W.toAffine.Point // Nat.card D = ℓ}) → IsogQuot W D.1 ℓ := fun D =>
    { V := V D, ell := hVE D, φ := φ D, mem := hφ D, φ' := φ' D, mem' := hφ' D, ker_eq := hker D,
      comp_left := (hc1 D).trans (congrArg (· • AddMonoidHom.id _) D.2)
      comp_right := (hc2 D).trans (congrArg (· • AddMonoidHom.id _) D.2) }
  have hq'ℓ : ¬ q' ∣ ℓ := fun h =>
    hℓq' ((Nat.prime_dvd_prime_iff_eq (Fact.out : q'.Prime) hℓ.out).mp h).symm
  haveI : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  have hφχ : ∀ D, (φ D).comp χ ∈ WeierstrassCurve.rationalHomSet κ X₁ (V D) := fun D =>
    WeierstrassCurve.comp_mem_rationalHomSet κ X₁ W (V D) hχ (hφ D)
  have hφχ0 : ∀ D, (φ D).comp χ ≠ 0 := fun D => by
    haveI := hVE D
    exact P2MW.S_CerednikDrinfeld_ssFrobMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet_of_forall_toValuationSubring_eq_comap_moduliPlace.D3FROBSol.comp_ne_zero_of_dualPair
      q' X₁ W (V D) χ hχ hχ0 (Q D).φ (Q D).φ' ℓ hq'ℓ (Q D).comp_left
  have hcardM : ∀ D, Nat.card (ψ.ker.map (φ D)) = N := fun D => by
    have hk : Nat.card (Q D).φ.ker = ℓ := by rw [(Q D).ker_eq]; exact D.2
    exact (isAddCyclic_map_and_natCard_map (Q D).φ ℓ N hℓ.out hℓN hk ψ.ker hcyc hcard).2
  have hQ'ex := fun D : {D : AddSubgroup W.toAffine.Point // Nat.card D = ℓ} =>
    haveI := hVE D
    have hssV : ∀ P : (V D).toAffine.Point, q' • P = 0 → P = 0 :=
      WeierstrassCurve.forall_smul_eq_zero_of_mem_rationalHomSet_of_forall_smul_eq_zero q' X₁ hss (V D)
        ((φ D).comp χ) (hφχ D) (hφχ0 D)
    have hfinM : ((ψ.ker.map (φ D) : AddSubgroup ((V D).baseChange κ).toAffine.Point) :
        Set ((V D).baseChange κ).toAffine.Point).Finite := by
      have : Finite (ψ.ker.map (φ D)) := Nat.finite_of_card_ne_zero (by rw [hcardM D]; exact NeZero.ne N)
      exact Set.toFinite _
    WeierstrassCurve.exists_quotient_dualPair_kernelIdealSet_comp_eq q' X₁ (V D) hssV ((φ D).comp χ)
      (ψ.ker.map (φ D)) hfinM
  choose V₂ hV₂E φ₂ hφ₂ φ₂' hφ₂' hker₂ hUP₂ hc1₂ hc2₂ hKI₂ using hQ'ex
  let Q' : (D : {D : AddSubgroup W.toAffine.Point // Nat.card D = ℓ}) → IsogQuot (Q D).V (ψ.ker.map (Q D).φ) N :=
    fun D =>
    { V := V₂ D, ell := hV₂E D, φ := φ₂ D, mem := hφ₂ D, φ' := φ₂' D, mem' := hφ₂' D, ker_eq := hker₂ D,
      comp_left := (hc1₂ D).trans (congrArg (· • AddMonoidHom.id _) (hcardM D))
      comp_right := (hc2₂ D).trans (congrArg (· • AddMonoidHom.id _) (hcardM D)) }
  -- Deuring: each `h ∈ primeHeckeSet R ℓ` gives an order-`ℓ` subgroup realising `x * h`.
  have hDeu := fun (h : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) (hh : h ∈ primeHeckeSet R ℓ) =>
    CerednikDrinfeld.forall_exists_natCard_eq_image_setOf_comp_eq_star_smul_ofFiniteIdele_mul_of_mem_primeHeckeSet
      q' X₁ hss a b hdef Λ₁ hΛ₁ θ₁ hθ₁ hθ₁Λ d ℓ hℓ.out hℓq' x h (hL1 hh) W χ hχ hχ0 hreal
  choose C hCfin hCcard hCK using hDeu
  have hΛo : IsOrder Λ₁ := hΛ₁.isOrder
  -- `ofFiniteIdele Λ₁ (x * ·)` is constant on `stab R`-cosets.
  have hLcoset : ∀ h h' : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ,
      (h : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ ⧸ Submodule.finiteIdeleStabilizer R) = h' →
      Submodule.ofFiniteIdele Λ₁ (x * h) = Submodule.ofFiniteIdele Λ₁ (x * h') := by
    intro h h' hhh
    rw [Submodule.ofFiniteIdele_eq_ofFiniteIdele_iff Λ₁ hΛo.fg hΛo.spanTop]
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    exact finiteIdeleStabilizer_le hRo hΛo hRΛ (QuotientGroup.eq.mp hhh)
  let Φ₀ : {c : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ ⧸ Submodule.finiteIdeleStabilizer R //
          ∃ h ∈ primeHeckeSet R ℓ, (h : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ ⧸
            Submodule.finiteIdeleStabilizer R) = c} → {D : AddSubgroup W.toAffine.Point // Nat.card D = ℓ} :=
    fun c => ⟨C c.2.choose c.2.choose_spec.1, hCcard _ _⟩
  have hΦ₀inj : Function.Injective Φ₀ := by
    intro c₁ c₂ heq
    obtain ⟨hh₁, hc₁⟩ := c₁.2.choose_spec
    obtain ⟨hh₂, hc₂⟩ := c₂.2.choose_spec
    have hC : C c₁.2.choose hh₁ = C c₂.2.choose hh₂ := congrArg Subtype.val heq
    have hK1 := hCK c₁.2.choose hh₁
    rw [hC] at hK1
    have hst := hK1.symm.trans (hCK c₂.2.choose hh₂)
    have hL : Submodule.ofFiniteIdele Λ₁ (x * c₁.2.choose) = Submodule.ofFiniteIdele Λ₁ (x * c₂.2.choose) :=
      MulAction.injective d (SetLike.coe_injective ((Set.image_injective.mpr star_injective) hst))
    rw [Submodule.ofFiniteIdele_eq_ofFiniteIdele_iff Λ₁ hΛo.fg hΛo.spanTop, mul_inv_rev, mul_assoc,
      inv_mul_cancel_left] at hL
    have hRst := hL3 _ hh₁ _ hh₂ hL
    apply Subtype.ext
    rw [← hc₁, ← hc₂]
    exact QuotientGroup.eq.mpr hRst
  have hΦ₀bij : Function.Bijective Φ₀ := by
    haveI : Finite {D : AddSubgroup W.toAffine.Point // Nat.card D = ℓ} :=
      Nat.finite_of_card_ne_zero (by rw [natCard_addSubgroup_eq_prime W ℓ hℓ.out hℓκ]; omega)
    refine hΦ₀inj.bijective_of_nat_card_le ?_
    rw [natCard_addSubgroup_eq_prime W ℓ hℓ.out hℓκ]
    haveI := Finite.of_injective Φ₀ hΦ₀inj
    obtain ⟨s, hsT, hsinj⟩ := hL4
    have hf : Function.Injective (fun i : Fin (ℓ + 1) =>
        (⟨_, s i, hsT i, rfl⟩ : {c : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ ⧸
          Submodule.finiteIdeleStabilizer R // ∃ h ∈ primeHeckeSet R ℓ,
            (h : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ ⧸
              Submodule.finiteIdeleStabilizer R) = c})) :=
      fun i j hij => hsinj (congrArg Subtype.val hij)
    simpa using Nat.card_le_card_of_injective _ hf
  -- the annihilator of `ker ψ` is the kernel ideal of `ψ ∘ χ` (universal property of `ψ`)
  have hKψ : {e : ↥(WeierstrassCurve.rationalEndSubring κ X₁) | ∃ σ ∈ WeierstrassCurve.rationalHomSet κ W X₁,
      (∀ P ∈ ψ.ker, σ P = 0) ∧ (e : AddMonoid.End (X₁.baseChange κ).toAffine.Point) = σ.comp χ} =
      WeierstrassCurve.kernelIdealSet κ X₁ W' (ψ.comp χ) := by
    ext e
    constructor
    · rintro ⟨σ, hσ, hσk, he⟩
      obtain ⟨ρ, hρ, hρeq⟩ := exists_comp_eq_of_dualPair q' ψ hψ ψ' hψ' N hq'N h1 h2 σ hσ hσk
      exact ⟨ρ, hρ, by rw [he, hρeq]; rfl⟩
    · rintro ⟨ρ, hρ, he⟩
      refine ⟨ρ.comp ψ, WeierstrassCurve.comp_mem_rationalHomSet κ W W' X₁ hψ hρ, fun P hP => ?_, by rw [he]; rfl⟩
      show ρ (ψ P) = 0
      rw [AddMonoidHom.mem_ker.mp hP]; exact map_zero ρ
  refine ⟨Equiv.ofBijective Φ₀ hΦ₀bij, Q, Q', fun h hh => ?_⟩
  rw [Equiv.ofBijective_apply]
  set c : {c : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ ⧸ Submodule.finiteIdeleStabilizer R //
          ∃ h ∈ primeHeckeSet R ℓ, (h : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ ⧸
            Submodule.finiteIdeleStabilizer R) = c} := ⟨_, h, hh, rfl⟩ with hcdef
  set D := Φ₀ c with hDdef
  have hK1 : θ₁ '' {e : ↥(WeierstrassCurve.rationalEndSubring κ X₁) |
      ∃ σ ∈ WeierstrassCurve.rationalHomSet κ W X₁, (∀ P ∈ D.1, σ P = 0) ∧
        (e : AddMonoid.End (X₁.baseChange κ).toAffine.Point) = σ.comp χ} =
      star '' ((d • Submodule.ofFiniteIdele Λ₁ (x * h) : Submodule ℤ ℍ[ℚ, a, b]) : Set ℍ[ℚ, a, b]) := by
    rw [← hLcoset _ _ c.2.choose_spec.2]
    exact hCK c.2.choose c.2.choose_spec.1
  have hKD : WeierstrassCurve.kernelIdealSet κ X₁ (V₂ D) ((φ₂ D).comp ((φ D).comp χ)) =
      {e : ↥(WeierstrassCurve.rationalEndSubring κ X₁) |
        ∃ σ ∈ WeierstrassCurve.rationalHomSet κ W X₁, (∀ P ∈ D.1, σ P = 0) ∧
          (e : AddMonoid.End (X₁.baseChange κ).toAffine.Point) = σ.comp χ} ∩
      {e : ↥(WeierstrassCurve.rationalEndSubring κ X₁) | ∃ σ ∈ WeierstrassCurve.rationalHomSet κ W X₁,
        (∀ P ∈ ψ.ker, σ P = 0) ∧ (e : AddMonoid.End (X₁.baseChange κ).toAffine.Point) = σ.comp χ} := by
    rw [hKI₂ D]
    haveI := hVE D
    ext e
    constructor
    · rintro ⟨τ, hτ, hτk, he⟩
      have hτφ := WeierstrassCurve.comp_mem_rationalHomSet κ W (V D) X₁ (hφ D) hτ
      refine ⟨⟨τ.comp (φ D), hτφ, fun P hP => ?_, by rw [he]; rfl⟩,
        ⟨τ.comp (φ D), hτφ, fun P hP => ?_, by rw [he]; rfl⟩⟩
      · have hPk : P ∈ (φ D).ker := by rw [hker D]; exact hP
        have : (φ D) P = 0 := AddMonoidHom.mem_ker.mp hPk
        show τ ((φ D) P) = 0
        rw [this]; exact map_zero τ
      · exact hτk _ ⟨P, hP, rfl⟩
    · rintro ⟨⟨σ₁, hσ₁, hσ₁k, he₁⟩, ⟨σ₂, hσ₂, hσ₂k, he₂⟩⟩
      have hσ : σ₁ = σ₂ := (AddMonoidHom.cancel_right hχs).mp (he₁.symm.trans he₂)
      obtain ⟨τ, hτ, hτeq⟩ := hUP D X₁ σ₁ hσ₁ hσ₁k
      refine ⟨τ, hτ, ?_, by rw [he₁, hτeq]; rfl⟩
      rintro _ ⟨P, hP, rfl⟩
      have := DFunLike.congr_fun hτeq P
      simp only [AddMonoidHom.coe_comp, Function.comp_apply] at this
      rw [← this, hσ]
      exact hσ₂k P hP
  refine ⟨?_, ?_⟩
  · show θ₁ '' WeierstrassCurve.kernelIdealSet κ X₁ (V D) ((φ D).comp χ) = _
    rw [hKI D]
    exact hK1
  · show θ₁ '' WeierstrassCurve.kernelIdealSet κ X₁ (V₂ D) ((φ₂ D).comp ((φ D).comp χ)) = _
    rw [hKD, Set.image_inter hθ₁, hK1, hKψ, hreal2, hL5 x h hh, star_image_smul_inf]

end HeckeMatch

namespace HeckeMatch

open P2MW.S_CerednikDrinfeld_forall_exists_natCard_eq_image_setOf_comp_eq_star_smul_ofFiniteIdele_mul_of_mem_primeHeckeSet.Ws3.StepDictBody
  (mul_mem_finiteAdeleBox mem_ofFiniteIdele_iff' mem_finiteAdeleBox_of_mem_finiteIdeleStabilizer)

theorem mem_of_coprime_smul_mem {A : Type*} [AddCommGroup A] [Module ℚ A] (B : AddSubgroup A) {ℓ N : ℕ}
    (hcop : Nat.Coprime ℓ N) {y : A} (h1 : (ℓ : ℚ) • y ∈ B) (h2 : (N : ℚ) • y ∈ B) : y ∈ B := by
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcop
  have hy : y = u • ((ℓ : ℚ) • y) + v • ((N : ℚ) • y) := by
    rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, smul_smul, smul_smul, ← add_smul]
    have : ((u : ℚ) * ℓ + v * N) = 1 := by exact_mod_cast huv
    rw [this, one_smul]
  rw [hy]
  exact add_mem (AddSubgroup.zsmul_mem _ h1 u) (AddSubgroup.zsmul_mem _ h2 v)

variable {a b : ℚ}

theorem mem_finiteAdeleBox_inf_conj_iff (Λ₁ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ₁ : IsOrder Λ₁)
    (m : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (y : ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ) :
    y ∈ Submodule.finiteAdeleBox (Λ₁ ⊓ Submodule.conjByFiniteIdele Λ₁ m) ↔
      y ∈ Submodule.finiteAdeleBox Λ₁ ∧
        ((m⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) :
          ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ) * y * m ∈ Submodule.finiteAdeleBox Λ₁ := by
  have hc : IsOrder (Submodule.conjByFiniteIdele Λ₁ m) := IsOrder.conjByFiniteIdele Λ₁ hΛ₁ m
  have hi := hΛ₁.inf hc
  rw [Submodule.mem_finiteAdeleBox_iff_forall_finiteAdeleEvalAt_mem_localBox _ hi.fg hi.spanTop]
  simp_rw [Submodule.localBox_inf Λ₁ _ hΛ₁.fg hΛ₁.spanTop hc.fg hc.spanTop, AddSubgroup.mem_inf]
  rw [forall_and, ← Submodule.mem_finiteAdeleBox_iff_forall_finiteAdeleEvalAt_mem_localBox _ hΛ₁.fg hΛ₁.spanTop,
    ← Submodule.mem_finiteAdeleBox_iff_forall_finiteAdeleEvalAt_mem_localBox _ hc.fg hc.spanTop,
    Submodule.finiteAdeleBox_conjByFiniteIdele Λ₁ hΛ₁.fg hΛ₁.spanTop m]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨t, ht, rfl⟩
    simpa [mul_assoc] using ht
  · intro h
    exact ⟨_, h, by simp [mul_assoc]⟩

theorem mem_finiteIdeleStabilizer_iff_of_isOrder (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsOrder Λ)
    (u : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) :
    u ∈ Submodule.finiteIdeleStabilizer Λ ↔
      (u : ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ) ∈ Submodule.finiteAdeleBox Λ ∧
        ((u⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) :
          ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ) ∈ Submodule.finiteAdeleBox Λ := by
  constructor
  · intro hu
    exact ⟨mem_finiteAdeleBox_of_mem_finiteIdeleStabilizer hΛ hu,
      mem_finiteAdeleBox_of_mem_finiteIdeleStabilizer hΛ (inv_mem hu)⟩
  · rintro ⟨h1, h2⟩
    rw [Submodule.mem_finiteIdeleStabilizer_iff]
    ext y
    rw [Set.mem_smul_set]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact mul_mem_finiteAdeleBox hΛ h1 ht
    · intro hy
      exact ⟨_, mul_mem_finiteAdeleBox hΛ h2 hy, by rw [Units.smul_def, smul_eq_mul, Units.mul_inv_cancel_left]⟩

end HeckeMatch

namespace HeckeMatch

open P2MW.S_CerednikDrinfeld_forall_exists_natCard_eq_image_setOf_comp_eq_star_smul_ofFiniteIdele_mul_of_mem_primeHeckeSet.Ws3.StepDictBody
  (mul_mem_finiteAdeleBox mem_ofFiniteIdele_iff' mem_finiteAdeleBox_of_mem_finiteIdeleStabilizer)

variable {a b : ℚ}

/-- (L1) For `ℓ ∤ N`, the `ℓ`-Hecke set of the Eichler order `R = Λ₁ ⊓ m Λ₁ m⁻¹` lies in that of `Λ₁`. -/
theorem primeHeckeSet_subset_of_coprime (Λ₁ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ₁ : IsOrder Λ₁) (N : ℕ)
    (m : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (hm₁ : ((m : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (hmN : ((N : ℕ) : ℚ) • ((m⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (R : Submodule ℤ ℍ[ℚ, a, b]) (hR : R = Λ₁ ⊓ Submodule.conjByFiniteIdele Λ₁ m)
    (ℓ : ℕ) (hcop : Nat.Coprime ℓ N) (hℓ : ℓ ≠ 0) :
    primeHeckeSet R ℓ ⊆ primeHeckeSet Λ₁ ℓ := by
  subst hR
  rintro h ⟨hh1, hh2, hh3, hh4⟩
  rw [mem_finiteAdeleBox_inf_conj_iff Λ₁ hΛ₁] at hh1 hh2 hh3 hh4
  refine ⟨hh1.1, hh2.1, fun H => hh3 ⟨H, ?_⟩, fun H => hh4 ⟨H, ?_⟩⟩
  · apply mem_of_coprime_smul_mem _ hcop
    · have := hh2.2
      rwa [mul_smul_comm, smul_mul_assoc] at this
    · have := mul_mem_finiteAdeleBox hΛ₁ (mul_mem_finiteAdeleBox hΛ₁ hmN H) hm₁
      rwa [smul_mul_assoc, smul_mul_assoc] at this
  · apply mem_of_coprime_smul_mem _ hcop
    · have := hh1.2
      have hℓQ : (ℓ : ℚ) ≠ 0 := by exact_mod_cast hℓ
      rwa [mul_smul_comm, smul_mul_assoc, smul_smul, mul_inv_cancel₀ hℓQ, one_smul]
    · have := mul_mem_finiteAdeleBox hΛ₁ (mul_mem_finiteAdeleBox hΛ₁ hmN H) hm₁
      rwa [smul_mul_assoc, smul_mul_assoc] at this

/-- (L3) For `ℓ ∤ N` and `h₁, h₂` in the `ℓ`-Hecke set of `R`, `h₁⁻¹ h₂ ∈ stab Λ₁` forces `h₁⁻¹ h₂ ∈ stab R`. -/
theorem mem_stab_of_primeHeckeSet (Λ₁ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ₁ : IsOrder Λ₁) (N : ℕ)
    (m : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (hm₁ : ((m : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (hmN : ((N : ℕ) : ℚ) • ((m⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (R : Submodule ℤ ℍ[ℚ, a, b]) (hR : R = Λ₁ ⊓ Submodule.conjByFiniteIdele Λ₁ m)
    (ℓ : ℕ) (hcop : Nat.Coprime ℓ N) :
    ∀ h₁ ∈ primeHeckeSet R ℓ, ∀ h₂ ∈ primeHeckeSet R ℓ,
      h₁⁻¹ * h₂ ∈ Submodule.finiteIdeleStabilizer Λ₁ → h₁⁻¹ * h₂ ∈ Submodule.finiteIdeleStabilizer R := by
  subst hR
  have hc : IsOrder (Submodule.conjByFiniteIdele Λ₁ m) := IsOrder.conjByFiniteIdele Λ₁ hΛ₁ m
  have hRo := hΛ₁.inf hc
  rintro h₁ ⟨hh₁1, hh₁2, -, -⟩ h₂ ⟨hh₂1, hh₂2, -, -⟩ hu
  rw [mem_finiteAdeleBox_inf_conj_iff Λ₁ hΛ₁] at hh₁1 hh₁2 hh₂1 hh₂2
  rw [mem_finiteIdeleStabilizer_iff_of_isOrder _ hΛ₁] at hu
  rw [mem_finiteIdeleStabilizer_iff_of_isOrder _ hRo, mem_finiteAdeleBox_inf_conj_iff Λ₁ hΛ₁,
    mem_finiteAdeleBox_inf_conj_iff Λ₁ hΛ₁]
  refine ⟨⟨hu.1, ?_⟩, ⟨hu.2, ?_⟩⟩
  · apply mem_of_coprime_smul_mem _ hcop
    · have := mul_mem_finiteAdeleBox hΛ₁ hh₁2.2 hh₂1.2
      convert this using 1
      simp only [Units.val_mul, mul_assoc, Units.mul_inv_cancel_left, smul_mul_assoc, mul_smul_comm]
    · have := mul_mem_finiteAdeleBox hΛ₁ (mul_mem_finiteAdeleBox hΛ₁ hmN hu.1) hm₁
      rwa [smul_mul_assoc, smul_mul_assoc] at this
  · apply mem_of_coprime_smul_mem _ hcop
    · have := mul_mem_finiteAdeleBox hΛ₁ hh₂2.2 hh₁1.2
      convert this using 1
      simp only [mul_inv_rev, inv_inv, Units.val_mul, mul_assoc, Units.mul_inv_cancel_left, smul_mul_assoc,
        mul_smul_comm]
    · have := mul_mem_finiteAdeleBox hΛ₁ (mul_mem_finiteAdeleBox hΛ₁ hmN hu.2) hm₁
      rwa [smul_mul_assoc, smul_mul_assoc] at this

/-- (L5) For `ℓ ∤ N` and `h` in the `ℓ`-Hecke set of `R`: `L(x h m) = L(x h) ⊓ L(x m)`. -/
theorem ofFiniteIdele_mul_mul_eq_inf (Λ₁ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ₁ : IsOrder Λ₁) (N : ℕ)
    (m : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (hm₁ : ((m : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (hmN : ((N : ℕ) : ℚ) • ((m⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (R : Submodule ℤ ℍ[ℚ, a, b]) (hR : R = Λ₁ ⊓ Submodule.conjByFiniteIdele Λ₁ m)
    (ℓ : ℕ) (hcop : Nat.Coprime ℓ N) :
    ∀ x : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ, ∀ h ∈ primeHeckeSet R ℓ,
      Submodule.ofFiniteIdele Λ₁ (x * h * m) =
        Submodule.ofFiniteIdele Λ₁ (x * h) ⊓ Submodule.ofFiniteIdele Λ₁ (x * m) := by
  subst hR
  rintro x h ⟨hh1, hh2, -, -⟩
  rw [mem_finiteAdeleBox_inf_conj_iff Λ₁ hΛ₁] at hh1 hh2
  ext z
  rw [Submodule.mem_inf, mem_ofFiniteIdele_iff', mem_ofFiniteIdele_iff', mem_ofFiniteIdele_iff']
  constructor
  · intro H
    refine ⟨?_, ?_⟩
    · have := mul_mem_finiteAdeleBox hΛ₁ hm₁ H
      convert this using 1
      simp only [mul_inv_rev, Units.val_mul, mul_assoc, Units.mul_inv_cancel_left]
    · have := mul_mem_finiteAdeleBox hΛ₁ hh1.2 H
      convert this using 1
      simp only [mul_inv_rev, Units.val_mul, mul_assoc, Units.mul_inv_cancel_left]
  · rintro ⟨H1, H2⟩
    apply mem_of_coprime_smul_mem _ hcop
    · have := mul_mem_finiteAdeleBox hΛ₁ hh2.2 H2
      convert this using 1
      simp only [mul_inv_rev, Units.val_mul, mul_assoc, Units.mul_inv_cancel_left, smul_mul_assoc, mul_smul_comm]
    · have := mul_mem_finiteAdeleBox hΛ₁ hmN H1
      convert this using 1
      simp only [mul_inv_rev, Units.val_mul, mul_assoc, smul_mul_assoc, mul_smul_comm]

end HeckeMatch

namespace HeckeMatch

/-- OPEN (L4): for `ℓ ≠ q'` prime with `ℓ ∤ N`, the `ℓ`-Hecke set of the Eichler order `R = Λ₁ ⊓ m Λ₁ m⁻¹`
contains `ℓ + 1` elements in pairwise distinct left cosets of `stab R` (locally at `ℓ`: the matrices
`[[ℓ, t], [0, 1]]`, `0 ≤ t < ℓ`, and `[[1, 0], [0, ℓ]]` in a splitting `Λ₁ ⊗ ℤ_ℓ ≅ M₂(ℤ_ℓ)`, and `1` elsewhere). -/
theorem exists_primeHeckeSet_injective_cosets {a b : ℚ} (q' : ℕ) [Fact q'.Prime] (hdef : IsDefiniteRamifiedExactlyAt a b q')
    (Λ₁ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ₁ : IsMaximalOrder Λ₁) (N : ℕ) [NeZero N]
    (m : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (hm₁ : ((m : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (hmN : ((N : ℕ) : ℚ) • ((m⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (R : Submodule ℤ ℍ[ℚ, a, b]) (hR : R = Λ₁ ⊓ Submodule.conjByFiniteIdele Λ₁ m)
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓq' : ℓ ≠ q') (hℓN : ¬ ℓ ∣ N) :
    ∃ s : Fin (ℓ + 1) → (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ,
      (∀ i, s i ∈ primeHeckeSet R ℓ) ∧ Function.Injective (fun i => (s i :
        (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ ⧸ Submodule.finiteIdeleStabilizer R)) := by
  sorry

/-- OPEN (G): the geometric fibre count of `GeomFibreCount`. -/
theorem geomFibreCount {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ]
    (q' : ℕ) [Fact q'.Prime] [CharP κ q'] [Algebra (ZMod q') κ] [Algebra.IsAlgebraic (ZMod q') κ]
    (N : ℕ) [NeZero N] (hq'N : ¬ q' ∣ N) (ℓ : ℕ) [Fact ℓ.Prime] [NeZero ℓ] (hℓq' : ℓ ≠ q') (hℓN : ¬ ℓ ∣ N)
    (hα : (heckeAlphaC κ N ℓ).toRingHom.IsIntegral) (hβ : (heckeBetaC κ N ℓ).toRingHom.IsIntegral) :
    GeomFibreCount q' κ N ℓ hα hβ := by
  sorry

/-- (Q) from the proved local lemmas (L1), (L3), (L5) and the coset input (L4) as a hypothesis. -/
theorem quatCosetMatch_of_cosets
    {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ]
    (q' : ℕ) [Fact q'.Prime] [CharP κ q'] [Algebra (ZMod q') κ] [Algebra.IsAlgebraic (ZMod q') κ]
    (X₁ : WeierstrassCurve κ) [X₁.IsElliptic] (hss : ∀ P : X₁.toAffine.Point, q' • P = 0 → P = 0)
    (a b : ℚ) (hdef : IsDefiniteRamifiedExactlyAt a b q')
    (Λ₁ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ₁ : IsMaximalOrder Λ₁)
    (θ₁ : ↥(WeierstrassCurve.rationalEndSubring κ X₁) →+* ℍ[ℚ, a, b])
    (hθ₁ : Function.Injective θ₁) (hθ₁Λ : Set.range θ₁ = (Λ₁ : Set ℍ[ℚ, a, b]))
    (N : ℕ) [NeZero N] (hq'N : ¬ q' ∣ N)
    (m : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (hm₁ : ((m : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (hmN : ((N : ℕ) : ℚ) • ((m⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (R : Submodule ℤ ℍ[ℚ, a, b]) (hR : R = Λ₁ ⊓ Submodule.conjByFiniteIdele Λ₁ m)
    (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (hℓq' : ℓ ≠ q') (hℓN : ¬ ℓ ∣ N)
    (hL4 : ∃ s : Fin (ℓ + 1) → (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ,
      (∀ i, s i ∈ primeHeckeSet R ℓ) ∧ Function.Injective (fun i => (s i :
        (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ ⧸ Submodule.finiteIdeleStabilizer R))) :
    QuatCosetMatch X₁ Λ₁ θ₁ N m R ℓ := by
  have hΛo : IsOrder Λ₁ := hΛ₁.isOrder
  have hcop : Nat.Coprime ℓ N := (Nat.Prime.coprime_iff_not_dvd hℓ.out).mpr hℓN
  have hRo : IsOrder R := hR ▸ hΛo.inf (IsOrder.conjByFiniteIdele Λ₁ hΛo m)
  have hRΛ : R ≤ Λ₁ := hR ▸ inf_le_left
  exact quatCosetMatch_of_local q' X₁ hss a b hdef Λ₁ hΛ₁ θ₁ hθ₁ hθ₁Λ N hq'N m R hRo hRΛ ℓ hℓq' hℓN
    (primeHeckeSet_subset_of_coprime Λ₁ hΛo N m hm₁ hmN R hR ℓ hcop hℓ.out.ne_zero)
    (mem_stab_of_primeHeckeSet Λ₁ hΛo N m hm₁ hmN R hR ℓ hcop) hL4
    (ofFiniteIdele_mul_mul_eq_inf Λ₁ hΛo N m hm₁ hmN R hR ℓ hcop)

/-- The `ℓ ≠ q'` match, conditional on exactly the two open inputs (L4) and (G). -/
theorem ssHeckeMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet_of_cosets_of_geom
    {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ]
    (q' : ℕ) [Fact q'.Prime] [CharP κ q'] [Algebra (ZMod q') κ] [Algebra.IsAlgebraic (ZMod q') κ]
    (X₁ : WeierstrassCurve κ) [X₁.IsElliptic] (hss : ∀ P : X₁.toAffine.Point, q' • P = 0 → P = 0)
    (a b : ℚ) (hdef : IsDefiniteRamifiedExactlyAt a b q')
    (Λ₁ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ₁ : IsMaximalOrder Λ₁)
    (θ₁ : ↥(WeierstrassCurve.rationalEndSubring κ X₁) →+* ℍ[ℚ, a, b])
    (hθ₁ : Function.Injective θ₁) (hθ₁Λ : Set.range θ₁ = (Λ₁ : Set ℍ[ℚ, a, b]))
    (N : ℕ) [NeZero N] (hq'N : ¬ q' ∣ N)
    (m : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (hm₁ : ((m : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (hmN : ((N : ℕ) : ℚ) • ((m⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (hm : IsMaximalOrder (Submodule.conjByFiniteIdele Λ₁ m))
    (R : Submodule ℤ ℍ[ℚ, a, b]) (hR : R = Λ₁ ⊓ Submodule.conjByFiniteIdele Λ₁ m)
    (hRN : R.toAddSubgroup.relIndex Λ₁.toAddSubgroup = N)
    (e : ClassSet (Submodule.finiteIdeleStabilizer R) ≃ ↥(ssPlaces q' N κ))
    (he : (∀ (x : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) (W : WeierstrassCurve κ) [W.IsElliptic]
        (χ : X₁.toAffine.Point →+ W.toAffine.Point), χ ∈ WeierstrassCurve.rationalHomSet κ X₁ W → χ ≠ 0 →
        ∀ d : (ℍ[ℚ, a, b])ˣ, θ₁ '' WeierstrassCurve.kernelIdealSet κ X₁ W χ =
          star '' ((d • Submodule.ofFiniteIdele Λ₁ x : Submodule ℤ ℍ[ℚ, a, b]) : Set ℍ[ℚ, a, b]) →
        ∀ (W' : WeierstrassCurve κ) [W'.IsElliptic] (ψ : W.toAffine.Point →+ W'.toAffine.Point),
          ψ ∈ WeierstrassCurve.rationalHomSet κ W W' →
        ∀ (ψ' : W'.toAffine.Point →+ W.toAffine.Point), ψ' ∈ WeierstrassCurve.rationalHomSet κ W' W →
          ψ'.comp ψ = (N : ℕ) • AddMonoidHom.id _ → ψ.comp ψ' = (N : ℕ) • AddMonoidHom.id _ →
        θ₁ '' WeierstrassCurve.kernelIdealSet κ X₁ W' (ψ.comp χ) =
          star '' ((d • Submodule.ofFiniteIdele Λ₁ (x * m) : Submodule ℤ ℍ[ℚ, a, b]) : Set ℍ[ℚ, a, b]) →
        IsAddCyclic ψ.ker → Nat.card ψ.ker = N →
        (e (ClassSet.mk (Submodule.finiteIdeleStabilizer R) x)).1.toValuationSubring =
          (moduliPlace κ N W ψ.ker).toValuationSubring.comap
            (IntermediateField.inclusion (modularFunctionFieldC_le_full κ N)).toRingHom))
    (ℓ : ℕ) [Fact ℓ.Prime] [NeZero ℓ] (hℓq' : ℓ ≠ q') (hℓN : ¬ ℓ ∣ N)
    (hα : (heckeAlphaC κ N ℓ).toRingHom.IsIntegral) (hβ : (heckeBetaC κ N ℓ).toRingHom.IsIntegral)
    (hL4 : ∃ s : Fin (ℓ + 1) → (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ,
      (∀ i, s i ∈ primeHeckeSet R ℓ) ∧ Function.Injective (fun i => (s i :
        (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ ⧸ Submodule.finiteIdeleStabilizer R)))
    (hG : GeomFibreCount q' κ N ℓ hα hβ)
    (i j : ClassSet (Submodule.finiteIdeleStabilizer R)) :
    ssHeckeMatrixC q' κ N ℓ hα hβ (e i) (e j) =
      classSetHeckeMatrix (Submodule.finiteIdeleStabilizer R) (primeHeckeSet R ℓ) i j :=
  ssHeckeMatrixC_eq_of_geom_of_quat q' X₁ hss a b hdef Λ₁ hΛ₁ θ₁ hθ₁ hθ₁Λ N hq'N m hm₁ hmN hm R hR hRN e he ℓ
    hℓq' hℓN hα hβ hG
    (quatCosetMatch_of_cosets q' X₁ hss a b hdef Λ₁ hΛ₁ θ₁ hθ₁ hθ₁Λ N hq'N m hm₁ hmN R hR ℓ hℓq' hℓN hL4) i j

/-- TARGET: the `ℓ ≠ q'` analogue of the sealed `q'` theorem (inherits the two open lemmas). -/
theorem ssHeckeMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet
    {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ]
    (q' : ℕ) [Fact q'.Prime] [CharP κ q'] [Algebra (ZMod q') κ] [Algebra.IsAlgebraic (ZMod q') κ]
    (X₁ : WeierstrassCurve κ) [X₁.IsElliptic] (hss : ∀ P : X₁.toAffine.Point, q' • P = 0 → P = 0)
    (a b : ℚ) (hdef : IsDefiniteRamifiedExactlyAt a b q')
    (Λ₁ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ₁ : IsMaximalOrder Λ₁)
    (θ₁ : ↥(WeierstrassCurve.rationalEndSubring κ X₁) →+* ℍ[ℚ, a, b])
    (hθ₁ : Function.Injective θ₁) (hθ₁Λ : Set.range θ₁ = (Λ₁ : Set ℍ[ℚ, a, b]))
    (N : ℕ) [NeZero N] (hq'N : ¬ q' ∣ N)
    (m : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (hm₁ : ((m : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (hmN : ((N : ℕ) : ℚ) • ((m⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (hm : IsMaximalOrder (Submodule.conjByFiniteIdele Λ₁ m))
    (R : Submodule ℤ ℍ[ℚ, a, b]) (hR : R = Λ₁ ⊓ Submodule.conjByFiniteIdele Λ₁ m)
    (hRN : R.toAddSubgroup.relIndex Λ₁.toAddSubgroup = N)
    (e : ClassSet (Submodule.finiteIdeleStabilizer R) ≃ ↥(ssPlaces q' N κ))
    (he : (∀ (x : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) (W : WeierstrassCurve κ) [W.IsElliptic]
        (χ : X₁.toAffine.Point →+ W.toAffine.Point), χ ∈ WeierstrassCurve.rationalHomSet κ X₁ W → χ ≠ 0 →
        ∀ d : (ℍ[ℚ, a, b])ˣ, θ₁ '' WeierstrassCurve.kernelIdealSet κ X₁ W χ =
          star '' ((d • Submodule.ofFiniteIdele Λ₁ x : Submodule ℤ ℍ[ℚ, a, b]) : Set ℍ[ℚ, a, b]) →
        ∀ (W' : WeierstrassCurve κ) [W'.IsElliptic] (ψ : W.toAffine.Point →+ W'.toAffine.Point),
          ψ ∈ WeierstrassCurve.rationalHomSet κ W W' →
        ∀ (ψ' : W'.toAffine.Point →+ W.toAffine.Point), ψ' ∈ WeierstrassCurve.rationalHomSet κ W' W →
          ψ'.comp ψ = (N : ℕ) • AddMonoidHom.id _ → ψ.comp ψ' = (N : ℕ) • AddMonoidHom.id _ →
        θ₁ '' WeierstrassCurve.kernelIdealSet κ X₁ W' (ψ.comp χ) =
          star '' ((d • Submodule.ofFiniteIdele Λ₁ (x * m) : Submodule ℤ ℍ[ℚ, a, b]) : Set ℍ[ℚ, a, b]) →
        IsAddCyclic ψ.ker → Nat.card ψ.ker = N →
        (e (ClassSet.mk (Submodule.finiteIdeleStabilizer R) x)).1.toValuationSubring =
          (moduliPlace κ N W ψ.ker).toValuationSubring.comap
            (IntermediateField.inclusion (modularFunctionFieldC_le_full κ N)).toRingHom))
    (ℓ : ℕ) [Fact ℓ.Prime] [NeZero ℓ] (hℓq' : ℓ ≠ q') (hℓN : ¬ ℓ ∣ N)
    (hα : (heckeAlphaC κ N ℓ).toRingHom.IsIntegral) (hβ : (heckeBetaC κ N ℓ).toRingHom.IsIntegral)
    (i j : ClassSet (Submodule.finiteIdeleStabilizer R)) :
    ssHeckeMatrixC q' κ N ℓ hα hβ (e i) (e j) =
      classSetHeckeMatrix (Submodule.finiteIdeleStabilizer R) (primeHeckeSet R ℓ) i j :=
  ssHeckeMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet_of_cosets_of_geom q' X₁ hss a b hdef Λ₁ hΛ₁ θ₁ hθ₁ hθ₁Λ N
    hq'N m hm₁ hmN hm R hR hRN e he ℓ hℓq' hℓN hα hβ
    (exists_primeHeckeSet_injective_cosets q' hdef Λ₁ hΛ₁ N m hm₁ hmN R hR ℓ (Fact.out) hℓq' hℓN)
    (geomFibreCount q' N hq'N ℓ hℓq' hℓN hα hβ) i j

end HeckeMatch

#print axioms HeckeMatch.ssHeckeMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet_of_cosets_of_geom
#print axioms HeckeMatch.ssHeckeMatrixC_eq_of_geom_of_quat
#print axioms HeckeMatch.quatCosetMatch_of_local
#print axioms HeckeMatch.quatCosetMatch_of_cosets
#print axioms HeckeMatch.primeHeckeSet_subset_of_coprime
#print axioms HeckeMatch.mem_stab_of_primeHeckeSet
#print axioms HeckeMatch.ofFiniteIdele_mul_mul_eq_inf
#print axioms HeckeMatch.exists_comp_eq_of_dualPair
#print axioms HeckeMatch.natCard_addSubgroup_eq_prime
#print axioms HeckeMatch.isAddCyclic_map_and_natCard_map
#print axioms HeckeMatch.heckeIncidenceEquiv'
#print axioms HeckeMatch.classSet_mk_mul_out
#print axioms HeckeMatch.star_image_smul_inf
#print axioms HeckeMatch.finiteIdeleStabilizer_le
#print axioms HeckeMatch.mem_finiteAdeleBox_inf_conj_iff
#print axioms HeckeMatch.mem_finiteIdeleStabilizer_iff_of_isOrder
#print axioms HeckeMatch.mem_of_coprime_smul_mem
#print axioms HeckeMatch.exists_primeHeckeSet_injective_cosets
#print axioms HeckeMatch.geomFibreCount
#print axioms HeckeMatch.ssHeckeMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet
