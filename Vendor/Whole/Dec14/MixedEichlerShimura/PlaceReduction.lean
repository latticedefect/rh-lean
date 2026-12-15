import Vendor.Whole.Dec14.MixedEichlerShimura.CharZeroModel
import Vendor.FLT.Definitions.Def_ModularCurve_QExpReductionModL

/-!
# FLT's place reduction on the `j`-line sends `j = a` to `j = ā`

The FLT tree reduces places of the characteristic-`0` model of `X₀(1)` to places of the `j`-line mod `ℓ` by a map `r`
characterized only on divisors of integral functions (`IsLaurentPlaceReduction`). Applied to `j − a` with `a` integral,
it forces `r(j = a) = (j = ā)`: the right side `div(j̄ − ā)` is positive at `j = ā`, so some place over it has
`ord(j − a) > 0`, and that place is `j = a`.
-/

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

noncomputable section

namespace RH.MixedEichlerShimura

open ModularCurve AlgebraicCurve IsLocalRing

section OrdSign

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F)

/-- An element of the valuation ring of a place whose inverse is not in it has positive order. -/
theorem ord_pos_of_mem_of_inv_not_mem {f : F} (hf : f ∈ v.toValuationSubring)
    (hinv : f⁻¹ ∉ v.toValuationSubring) : 0 < v.ord f := by
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact hinv (by simp)
  have h1 := v.ord_nonneg_of_mem hf
  have h2 : ¬ 0 ≤ v.ord f⁻¹ := fun h => hinv (v.mem_of_ord_nonneg (inv_ne_zero hf0) h)
  rw [Place.ord_inv] at h2
  omega

/-- An element of positive order lies in the valuation ring and its inverse does not. -/
theorem mem_and_inv_not_mem_of_ord_pos {f : F} (h : 0 < v.ord f) :
    f ∈ v.toValuationSubring ∧ f⁻¹ ∉ v.toValuationSubring := by
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp [Place.ord_zero] at h
  refine ⟨v.mem_of_ord_nonneg hf0 h.le, fun hm => ?_⟩
  have := v.ord_nonneg_of_mem hm
  rw [Place.ord_inv] at this
  omega

end OrdSign

section Reduction

variable {L : Type*} [Field L] [Algebra ℚ L] (A : ValuationSubring L)

/-- **FLT's place reduction sends the place `j = a` to the place `j = ā`.** For a place reduction `r` from the
characteristic-`0` model of `X₀(1)` over `L` to the `j`-line over the residue field of `A`, and `a ∈ A`,
`r (j = a) = (j = ā)`. On the proof path it identifies FLT's reduction of places with the specialization of `j`-values
(`specializeModuli`), piece (c) of `PlaceCongruence` at level `1`. -/
theorem reduction_placeOfJ [HasPrincipalDivisors L (laurentBaseChange L (modularFunctionFieldFull 1))]
    (r : Place L (laurentBaseChange L (modularFunctionFieldFull 1)) →
      Place (ResidueField A) (modularFunctionFieldC (ResidueField A) 1))
    (hr : IsLaurentPlaceReduction A (residue A) (modularFunctionFieldFull 1)
      (modularFunctionFieldC (ResidueField A) 1) r) (a : A) :
    r (placeOfJ L (a : L)) = charLGeomPlaceOfPoint (ResidueField A) (residue A a) := by
  classical
  set κ := ResidueField A
  set Q := charLGeomPlaceOfPoint κ (residue A a) with hQ
  set y : LaurentSeries A := jqModC A - HahnSeries.single 0 a with hydef
  have hyL : coeffMap A.subtype y = ((jBar L - algebraMap L _ (a : L) :
      laurentBaseChange L (modularFunctionFieldFull 1)) : LaurentSeries L) := by
    rw [hydef, map_sub, coeffMap_jqModC, coeffMap_single]
    show jqModC L - HahnSeries.single 0 (a : L) = coeffEmb L jq - algebraMap L (LaurentSeries L) (a : L)
    rw [algebraMap_laurentSeries_eq_single, coeffEmb, ← jqModC_rat, coeffMap_jqModC]
  have hyk' : coeffMap (residue A) y = ((jElt κ - algebraMap κ _ (residue A a) :
      modularFunctionFieldC κ 1) : LaurentSeries κ) := by
    rw [hydef, map_sub, coeffMap_jqModC, coeffMap_single]
    show jqModC κ - HahnSeries.single 0 (residue A a) = jqModC κ - algebraMap κ (LaurentSeries κ) (residue A a)
    rw [algebraMap_laurentSeries_eq_single]
  have hy : coeffMap A.subtype y ∈ laurentBaseChange L (modularFunctionFieldFull 1) := by
    rw [hyL]
    exact SetLike.coe_mem _
  have hyk : coeffMap (residue A) y ∈ modularFunctionFieldC κ 1 := by
    rw [hyk']
    exact SetLike.coe_mem _
  have hyk0 : coeffMap (residue A) y ≠ 0 := by
    rw [hyk']
    intro h
    have h2 : jqModC κ = algebraMap κ (LaurentSeries κ) (residue A a) := by
      have := congrArg Subtype.val (sub_eq_zero.1 (Subtype.ext h))
      simpa using this
    exact transcendental_jqModC κ (h2 ▸ isAlgebraic_algebraMap (residue A a))
  have hfeq : (⟨coeffMap A.subtype y, hy⟩ : laurentBaseChange L (modularFunctionFieldFull 1)) =
      jBar L - algebraMap L _ (a : L) := Subtype.ext hyL
  have hgeq : (⟨coeffMap (residue A) y, hyk⟩ : modularFunctionFieldC κ 1) =
      jElt κ - algebraMap κ _ (residue A a) := Subtype.ext hyk'
  have hf0 : (⟨coeffMap A.subtype y, hy⟩ : laurentBaseChange L (modularFunctionFieldFull 1)) ≠ 0 := by
    intro h
    apply hyk0
    have h1 : jBar L - algebraMap L _ (a : L) = 0 := hfeq ▸ h
    have h2 : jqModC L = algebraMap L (LaurentSeries L) (a : L) := by
      have := congrArg Subtype.val (sub_eq_zero.1 h1)
      simpa [coeffEmb, ← jqModC_rat, coeffMap_jqModC] using this
    exact absurd (h2 ▸ isAlgebraic_algebraMap (a : L)) (transcendental_jqModC L)
  obtain ⟨D, hD, -⟩ := HasPrincipalDivisors.exists_divisor (K := L) _ hf0
  have hclause := hr.2 y hy hyk hyk0 D hD Q
  have hpos : 0 < Q.ord ⟨coeffMap (residue A) y, hyk⟩ := by
    rw [hgeq]
    exact ord_pos_of_mem_of_inv_not_mem Q
      (sub_mem (jElt_mem_charLGeomPlaceOfPoint κ _) (Q.algebraMap_mem' _)) (inv_jElt_sub_not_mem κ _)
  rw [← hclause] at hpos
  obtain ⟨P, hrP, hDP⟩ : ∃ P, r P = Q ∧ 0 < D P := by
    by_contra hno
    push Not at hno
    have hle : (Finsupp.mapDomain r D) Q ≤ 0 := by
      rw [Finsupp.mapDomain, Finsupp.sum_apply]
      apply Finset.sum_nonpos
      intro P _
      dsimp only
      rw [Finsupp.single_apply]
      split_ifs with h
      · exact hno P h
      · exact le_rfl
    omega
  rw [hD, hfeq] at hDP
  obtain ⟨hmem, hinv⟩ := mem_and_inv_not_mem_of_ord_pos P hDP
  have hP : P = placeOfJ L (a : L) := by
    apply eq_placeOfJ L P (a : L) _ hinv
    have := add_mem hmem (P.algebraMap_mem' (a : L))
    simpa using this
  rw [← hP, hrP]

end Reduction

end RH.MixedEichlerShimura
