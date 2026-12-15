import Vendor.FLT.Theorems.Thm_ModularCurve_isModuliPlaceOf_nonempty
import Vendor.FLT.Theorems.Thm_AlgebraicCurve_Place_evalAt_congr
import Vendor.FLT.Theorems.Thm_AlgebraicCurve_Place_evalAt_algebraMap
import Vendor.FLT.Definitions.Def_ModularCurve_ModuliPlace
import Vendor.FLT.Definitions.Def_ModularCurve_SupersingularNodePlaces
import Vendor.FLT.Definitions.Def_ModularCurve_SupersingularModuli

/-!
# The level-one moduli place of a supersingular curve is a supersingular place

For an elliptic curve `W` over an algebraically closed `κ` and the trivial subgroup `C` of its points, the FLT tree's
`moduliPlace κ 1 W C` is a place of the full level-one function field. Its restriction to `κ(j)`, the function field of
`X₀(1)` (`modularFunctionFieldC κ 1`), is a place `V` with:

* `V(j) = W.j`;
* `V` rational and affine;
* when `W.j` is supersingular, `V` lies in the FLT tree's `ssPlaces q' 1 κ` (`exists_ssPlace_of_moduliPlace_one`).

The pieces:

* **restriction along a comap** (`comapHom`, `mem_maximalIdeal_of_eq_comap`): an element of a comap of a valuation ring
  whose image is a nonunit is a nonunit;
* **the moduli place is a moduli place of `(W, 0)`** (`isModuliPlaceOf_moduliPlaceOfPoint_one`,
  `isModuliPlaceOf_moduliPlace_one`): by the FLT tree's `isModuliPlaceOf_nonempty`;
* **its test datum** (FLT's `ModuliTestDatum`): `j − W.j` lies in the maximal ideal, and the residue field is `κ`.

This is the place side of the moduli-place form of the Čerednik–Drinfeld matching at level one.
-/

set_option autoImplicit false

noncomputable section

open AlgebraicCurve ModularCurve IsLocalRing

namespace RH.CdData

section Comap

variable {F Ω : Type*} [Field F] [Field Ω]

/-- The comap of a valuation subring maps into it. -/
def comapHom (A : ValuationSubring Ω) (φ : F →+* Ω) : A.comap φ →+* A where
  toFun b := ⟨φ b, b.2⟩
  map_one' := Subtype.ext (map_one φ)
  map_mul' x y := Subtype.ext (map_mul φ (x : F) (y : F))
  map_zero' := Subtype.ext (map_zero φ)
  map_add' x y := Subtype.ext (map_add φ (x : F) (y : F))

/-- **Nonunits pull back**: if `B = A.comap φ` and `φ a` is a nonunit of `A`, then `a` is a nonunit of `B`. -/
theorem mem_maximalIdeal_of_eq_comap (A : ValuationSubring Ω) (B : ValuationSubring F) (φ : F →+* Ω)
    (hB : B = A.comap φ) (a : F) (ha : a ∈ B) (hφa : φ a ∈ A)
    (hmax : (⟨φ a, hφa⟩ : A) ∈ maximalIdeal A) : (⟨a, ha⟩ : B) ∈ maximalIdeal B := by
  subst hB
  rw [mem_maximalIdeal, mem_nonunits_iff] at hmax ⊢
  exact fun hu => hmax (hu.map (comapHom A φ))

/-- A nonzero element of a valuation subring is nonzero there. -/
theorem mk_ne_zero (A : ValuationSubring F) {a : F} (ha : a ∈ A) (h0 : a ≠ 0) : (⟨a, ha⟩ : A) ≠ 0 :=
  fun h => h0 (by simpa using congrArg Subtype.val h)

end Comap

section LevelOne

variable {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ]

/-- At level one, `moduliPlaceOfPoint` is a moduli place of its point. -/
theorem isModuliPlaceOf_moduliPlaceOfPoint_one (x : ModuliPoint 1 κ) :
    IsModuliPlaceOf κ 1 x (moduliPlaceOfPoint κ 1 x) := by
  have h := isModuliPlaceOf_nonempty κ 1 (by simp) x
  unfold moduliPlaceOfPoint
  rw [dif_pos h]
  exact h.choose_spec

/-- **The level-one moduli place of `(W, C)`, `C` trivial, is a moduli place of a point with `j = W.j`.** -/
theorem isModuliPlaceOf_moduliPlace_one (W : WeierstrassCurve κ) [hW : W.IsElliptic]
    (C : AddSubgroup W.toAffine.Point) (hC : Nat.card C = 1) :
    ∃ x : ModuliPoint 1 κ, x.j = W.j ∧ IsModuliPlaceOf κ 1 x (moduliPlace κ 1 W C) := by
  have hgen : W.IsElliptic ∧ ∃ g : W.toAffine.Point, addOrderOf g = 1 ∧ AddSubgroup.zmultiples g = C :=
    ⟨hW, 0, addOrderOf_zero, by rw [AddSubgroup.zmultiples_zero_eq_bot, AddSubgroup.eq_bot_of_card_eq C hC]⟩
  unfold moduliPlace
  rw [dif_pos hgen]
  exact ⟨Quot.mk _ ⟨W, hgen.1, hgen.2.choose, hgen.2.choose_spec.1⟩, rfl,
    isModuliPlaceOf_moduliPlaceOfPoint_one _⟩

/-- **The level-one moduli place of a supersingular curve is a supersingular place.** For `W` with supersingular `j`
and `C` trivial, the restriction `V` of `moduliPlace κ 1 W C` to `κ(j)` lies in `ssPlaces q' 1 κ`, and `V(j) = W.j`. -/
theorem exists_ssPlace_of_moduliPlace_one (q' : ℕ) (W : WeierstrassCurve κ) [W.IsElliptic]
    (hss : W.j ∈ ssJSet q' κ) (C : AddSubgroup W.toAffine.Point) (hC : Nat.card C = 1) :
    ∃ V ∈ ssPlaces q' 1 κ,
      V.toValuationSubring = (moduliPlace κ 1 W C).toValuationSubring.comap
        (IntermediateField.inclusion (modularFunctionFieldC_le_full κ 1)).toRingHom ∧
      V.evalAt (jGeomGen κ 1) = W.j := by
  classical
  obtain ⟨x, hxj, Ω, _, _, _, D, hD⟩ := isModuliPlaceOf_moduliPlace_one W C hC
  generalize hvdef : moduliPlace κ 1 W C = v at hD ⊢
  set ι := IntermediateField.inclusion (modularFunctionFieldC_le_full κ 1) with hιdef
  set t : modularFunctionFieldC κ 1 := jGeomGen κ 1 - algebraMap κ _ W.j with htdef
  have hιj : ι (jGeomGen κ 1) = jModElt κ (jqModC_mem_full κ 1) := Subtype.ext rfl
  have hιjN : ι (jNGeomGen κ 1) = jModElt κ (jqModC_mem_full κ 1) := Subtype.ext (jqNModC_one κ)
  clear_value ι
  have hιt : ι t = jModElt κ (jqModC_mem_full κ 1) - algebraMap κ _ x.j := by
    rw [htdef, map_sub, hιj, AlgHom.commutes, hxj]
  clear_value t
  have hembt : D.emb (ι t) =
      ((D.curve.j - algebraMap κ D.W.toValuationSubring x.j : D.W.toValuationSubring) : Ω) := by
    rw [hιt]
    exact D.emb_jModElt_sub
  have hφt : D.emb.toRingHom (ι t) ∈ D.W.toValuationSubring := by
    show D.emb (ι t) ∈ D.W.toValuationSubring
    rw [hembt]
    exact Subtype.mem _
  have ht_mem : ι t ∈ v.toValuationSubring := by
    rw [hD]
    exact hφt
  have ht_max : (⟨ι t, ht_mem⟩ : v.toValuationSubring) ∈ maximalIdeal v.toValuationSubring := by
    refine mem_maximalIdeal_of_eq_comap D.W.toValuationSubring v.toValuationSubring D.emb.toRingHom hD (ι t)
      ht_mem hφt ?_
    have he : (⟨D.emb.toRingHom (ι t), hφt⟩ : D.W.toValuationSubring) =
        D.curve.j - algebraMap κ D.W.toValuationSubring x.j := Subtype.ext hembt
    rw [he]
    exact D.j_sub_mem_maximalIdeal
  have ht0 : ι t ≠ 0 := by
    rw [hιt]
    exact jModElt_sub_algebraMap_ne_zero κ 1 x.j
  have hord : 0 < v.ord (ι t) :=
    ComapPlace.ord_pos_of_mem_maximalIdeal v (a := ⟨ι t, ht_mem⟩) ht_max (mk_ne_zero _ ht_mem ht0)
  have hφ : ∀ c : κ, ι.toRingHom (algebraMap κ _ c) = algebraMap κ _ c := ι.commutes
  have t0 : t ≠ 0 := fun h => ht0 (by rw [h, map_zero])
  have hex : ∃ f : modularFunctionFieldC κ 1, f ≠ 0 ∧ 0 < v.ord (ι.toRingHom f) := ⟨t, t0, hord⟩
  set V := ComapPlace.place hφ hex with hVdef
  have hV : V.toValuationSubring = v.toValuationSubring.comap ι.toRingHom := rfl
  set ψ := D.emb.toRingHom.comp ι.toRingHom with hψdef
  have hVψ : V.toValuationSubring = D.W.toValuationSubring.comap ψ := by
    rw [hV, hD, ValuationSubring.comap_comap]
  have memV : ∀ f, f ∈ V.toValuationSubring ↔ ψ f ∈ D.W.toValuationSubring := by
    intro f
    rw [hVψ]
    rfl
  have hjmem : jGeomGen κ 1 ∈ V.toValuationSubring := by
    rw [memV]
    show D.emb (ι (jGeomGen κ 1)) ∈ D.W.toValuationSubring
    rw [hιj, D.emb_jModElt]
    exact Subtype.mem _
  have hVt : 0 < V.ord t := ComapPlace.ord_place_pos hex hφ t0 hord
  have heval : V.evalAt (jGeomGen κ 1) = W.j := by
    have halg : algebraMap κ _ W.j ∈ V.toValuationSubring := V.algebraMap_mem' W.j
    rw [V.evalAt_congr hjmem halg (Or.inr (htdef ▸ hVt)), V.evalAt_algebraMap]
  have hjNmem : jNGeomGen κ 1 ∈ V.toValuationSubring := by
    rw [memV]
    show D.emb (ι (jNGeomGen κ 1)) ∈ D.W.toValuationSubring
    rw [hιjN, D.emb_jModElt]
    exact Subtype.mem _
  -- `V` is rational: its residue field is `κ`, through the test datum's `res`
  have hrat : V.IsRational := by
    intro r
    obtain ⟨f, rfl⟩ := IsLocalRing.residue_surjective r
    have hf : ψ f ∈ D.W.toValuationSubring := (memV f.1).mp f.2
    refine ⟨D.res (residue D.W.toValuationSubring ⟨ψ f, hf⟩), ?_⟩
    set c := D.res (residue D.W.toValuationSubring ⟨ψ f, hf⟩) with hcdef
    have hψc : ψ (algebraMap κ _ c) = algebraMap κ Ω c := by
      show D.emb (ι (algebraMap κ _ c)) = _
      rw [ι.commutes, D.emb.commutes]
    have hdiffW : ψ ((f : modularFunctionFieldC κ 1) - algebraMap κ _ c) ∈ D.W.toValuationSubring := by
      rw [map_sub, hψc]
      exact sub_mem hf (D.W.algebraMap_mem' c)
    have hmaxW : (⟨ψ ((f : modularFunctionFieldC κ 1) - algebraMap κ _ c), hdiffW⟩ : D.W.toValuationSubring) ∈
        maximalIdeal D.W.toValuationSubring := by
      have he : (⟨ψ ((f : modularFunctionFieldC κ 1) - algebraMap κ _ c), hdiffW⟩ : D.W.toValuationSubring) =
          ⟨ψ f, hf⟩ - algebraMap κ D.W.toValuationSubring c := by
        apply Subtype.ext
        show ψ ((f : modularFunctionFieldC κ 1) - algebraMap κ _ c) =
          ψ f - ((algebraMap κ D.W.toValuationSubring c : D.W.toValuationSubring) : Ω)
        rw [map_sub, hψc]
        rfl
      rw [he, ← residue_eq_zero_iff, map_sub]
      apply D.res_injective
      rw [map_sub, map_zero, D.res_residue_algebraMap, sub_self]
    have hmemV : ((f : modularFunctionFieldC κ 1) - algebraMap κ _ c) ∈ V.toValuationSubring :=
      (memV _).mpr hdiffW
    have hmaxV := mem_maximalIdeal_of_eq_comap D.W.toValuationSubring V.toValuationSubring ψ hVψ _ hmemV hdiffW hmaxW
    have hEq : (⟨(f : modularFunctionFieldC κ 1) - algebraMap κ _ c, hmemV⟩ : V.toValuationSubring) =
        f - algebraMap κ V.toValuationSubring c := Subtype.ext rfl
    rw [hEq, ← residue_eq_zero_iff, map_sub, sub_eq_zero] at hmaxV
    rw [hmaxV]
    rfl
  exact ⟨V, ⟨hrat, ⟨hjmem, hjNmem⟩, by rw [heval]; exact hss⟩, hV, heval⟩

end LevelOne

end RH.CdData
