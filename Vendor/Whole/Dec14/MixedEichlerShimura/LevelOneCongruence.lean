import Vendor.FLT.Definitions.Def_AlgebraicCurve_RatFuncPlaces
import Vendor.FLT.Definitions.Def_ModularCurve_SpecializeModuli
import Vendor.FLT.Definitions.Def_ModularCurve_CharLFrobeniusGeomLevel
import Vendor.Whole.Dec14.MixedEichlerShimura.KroneckerRoots

/-!
# The congruence relation on the `j`-line, in the FLT tree's places

A place of `K(X)` whose valuation ring contains `X` and in which `X − b` is not a unit is the place `X = b`
(`RationalFunctionField.placeOfPoint`). On the `j`-line mod `ℓ` this identifies the Frobenius image of the place `j = a`
with the place `j = a^ℓ`, which is what the congruence relation needs from places.
-/

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

noncomputable section

namespace RH.MixedEichlerShimura

open AlgebraicCurve Polynomial IsDedekindDomain

section Overring

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- A place whose valuation ring contains the valuation ring of another place is that place: the valuation ring of a
place is a discrete valuation ring, whose only valuation overrings are itself and the whole field. On the proof path it
identifies a place on the `j`-line from the value of `j`. -/
theorem place_eq_of_le {v w : Place K F} (h : v.toValuationSubring ≤ w.toValuationSubring) : v = w := by
  ext1
  set A := v.toValuationSubring
  have hB : A.ofPrime (A.idealOfLE w.toValuationSubring h) = w.toValuationSubring := A.ofPrime_idealOfLE _ h
  rcases eq_or_ne (A.idealOfLE w.toValuationSubring h) ⊥ with h0 | h0
  · exfalso
    apply w.ne_top'
    rw [← hB]
    simp only [h0]
    exact A.ofPrime_bot
  · have hmax : (A.idealOfLE w.toValuationSubring h).IsMaximal :=
      Ideal.IsPrime.isMaximal inferInstance h0
    have heq : A.idealOfLE w.toValuationSubring h = IsLocalRing.maximalIdeal A :=
      IsLocalRing.eq_maximalIdeal hmax
    rw [← hB]
    simp only [heq]
    exact A.ofPrime_top.symm

end Overring

section RatFuncPlaces

variable {K : Type*} [Field K]

/-- In a valuation ring of `K(X)` containing `K` and `X`, every polynomial lies in the ring. -/
theorem polynomial_mem (V : ValuationSubring (RatFunc K)) (hK : ∀ a : K, algebraMap K (RatFunc K) a ∈ V)
    (hX : (RatFunc.X : RatFunc K) ∈ V) (f : K[X]) : algebraMap K[X] (RatFunc K) f ∈ V := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simpa using add_mem hp hq
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    exact mul_mem (by simpa using hK c) (pow_mem hX n)

/-- In a valuation ring `V` of `K(X)` containing `K` and `X`, with `X − b` not a unit, a polynomial not vanishing at
`b` has valuation `1`. -/
theorem valuation_polynomial_eq_one (V : ValuationSubring (RatFunc K))
    (hK : ∀ a : K, algebraMap K (RatFunc K) a ∈ V) (hX : (RatFunc.X : RatFunc K) ∈ V) (b : K)
    (hb : V.valuation (RatFunc.X - algebraMap K (RatFunc K) b) < 1) (f : K[X]) (hf : f.eval b ≠ 0) :
    V.valuation (algebraMap K[X] (RatFunc K) f) = 1 := by
  have hc : V.valuation (algebraMap K[X] (RatFunc K) (C (f.eval b))) = 1 := by
    have hmem : algebraMap K[X] (RatFunc K) (C (f.eval b)) ∈ V := polynomial_mem V hK hX _
    have hmem' : algebraMap K[X] (RatFunc K) (C (f.eval b)⁻¹) ∈ V := polynomial_mem V hK hX _
    have hu : IsUnit (⟨_, hmem⟩ : V) :=
      IsUnit.of_mul_eq_one (a := (⟨_, hmem⟩ : V)) ⟨_, hmem'⟩ (by
        ext
        simp only [MulMemClass.mk_mul_mk, OneMemClass.coe_one]
        rw [← map_mul, ← C_mul, mul_inv_cancel₀ hf, C_1, map_one])
    exact (V.valuation_eq_one_iff ⟨_, hmem⟩).1 hu
  have ht : V.valuation (algebraMap K[X] (RatFunc K) ((X - C b) * (f /ₘ (X - C b)))) < 1 := by
    rw [map_mul, map_mul, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    exact mul_lt_one_of_lt_of_le hb (V.valuation_le_one ⟨_, polynomial_mem V hK hX _⟩)
  have hdec : f = C (f.eval b) + (X - C b) * (f /ₘ (X - C b)) := by
    rw [← modByMonic_X_sub_C_eq_C_eval, modByMonic_add_div f (X - C b)]
  conv_lhs => rw [hdec]
  rw [map_add, add_comm, Valuation.map_add_eq_of_lt_right _ (by rw [hc]; exact ht)]
  exact hc

/-- **A place of `K(X)` is determined by the value of `X`.** If `X` lies in the valuation ring of a place `v` and `X − b`
is not a unit there, then `v` is the place `X = b`. On the proof path it identifies the Frobenius image and the
Frobenius preimage of a place on the `j`-line. -/
theorem eq_placeOfPoint (v : Place K (RatFunc K)) (b : K)
    (hX : (RatFunc.X : RatFunc K) ∈ v.toValuationSubring)
    (hb : v.toValuationSubring.valuation (RatFunc.X - algebraMap K (RatFunc K) b) < 1) :
    v = RationalFunctionField.placeOfPoint K b := by
  symm
  apply place_eq_of_le
  intro x hx
  set V := v.toValuationSubring with hVdef
  have hK : ∀ a : K, algebraMap K (RatFunc K) a ∈ V := v.algebraMap_mem'
  set w := RationalFunctionField.heightOneSpectrumOfIrreducible K (irreducible_X_sub_C b) with hwdef
  have hx' : w.valuation (RatFunc K) x ≤ 1 := by
    rw [RationalFunctionField.placeOfPoint_eq_ofHeightOneSpectrum, Place.ofHeightOneSpectrum_toValuationSubring,
      Valuation.mem_valuationSubring_iff] at hx
    exact hx
  have hxnd : x * algebraMap K[X] (RatFunc K) x.denom = algebraMap K[X] (RatFunc K) x.num := by
    have hne : algebraMap K[X] (RatFunc K) x.denom ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).2 x.denom_ne_zero
    exact ((div_eq_iff hne).1 (RatFunc.num_div_denom x)).symm
  have hden : x.denom.eval b ≠ 0 := by
    intro h0
    have hdvd : (X - C b) ∣ x.denom := dvd_iff_isRoot.2 h0
    have hnum : ¬ (X - C b) ∣ x.num := fun hn =>
      not_isUnit_X_sub_C b ((RatFunc.isCoprime_num_denom x).isUnit_of_dvd' hn hdvd)
    have h1 : w.valuation (RatFunc K) (algebraMap K[X] (RatFunc K) x.denom) < 1 := by
      rw [HeightOneSpectrum.valuation_lt_one_iff_dvd, hwdef,
        RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal,
        Ideal.span_singleton_dvd_span_singleton_iff_dvd]
      exact hdvd
    have h2 : w.valuation (RatFunc K) (algebraMap K[X] (RatFunc K) x.num) = 1 := by
      refine le_antisymm (w.valuation_le_one _) (not_lt.1 fun h => hnum ?_)
      rw [HeightOneSpectrum.valuation_lt_one_iff_dvd, hwdef,
        RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal,
        Ideal.span_singleton_dvd_span_singleton_iff_dvd] at h
      exact h
    have h3 := congrArg (w.valuation (RatFunc K)) hxnd
    rw [map_mul, h2] at h3
    rw [mul_comm] at h3
    exact absurd h3 (ne_of_lt (mul_lt_one_of_lt_of_le h1 hx'))
  have hd1 : V.valuation (algebraMap K[X] (RatFunc K) x.denom) = 1 :=
    valuation_polynomial_eq_one V hK hX b hb _ hden
  have hdV : (algebraMap K[X] (RatFunc K) x.denom)⁻¹ ∈ V := by
    rw [← V.valuation_le_one_iff, map_inv₀, hd1, inv_one]
  rw [← RatFunc.num_div_denom x, div_eq_mul_inv]
  exact mul_mem (polynomial_mem V hK hX _) hdV

end RatFuncPlaces

section JLine

open ModularCurve

variable (κ : Type*) [Field κ]

/-- The coordinate `j` of the `j`-line over `κ`, as an element of its function field `modularFunctionFieldC κ 1`. -/
abbrev jElt : modularFunctionFieldC κ 1 := ⟨jqModC κ, jqModC_mem κ 1⟩

/-- The FLT tree's identification of `κ(X)` with the `j`-line sends `X` to `j`. -/
theorem ratFuncEquivCharLOneC_X : ratFuncEquivCharLOneC κ RatFunc.X = jElt κ := by
  apply Subtype.ext
  simp [ratFuncEquivCharLOneC, RatFunc.algEquivOfTranscendental_X]

/-- On the `j`-line, membership in the place `j = a` is membership of the preimage in the place `X = a`. -/
theorem mem_charLGeomPlaceOfPoint_iff (a : κ) (x : modularFunctionFieldC κ 1) :
    x ∈ (charLGeomPlaceOfPoint κ a).toValuationSubring ↔
      (ratFuncEquivCharLOneC κ).symm x ∈ (RationalFunctionField.placeOfPoint κ a).toValuationSubring := by
  simp [charLGeomPlaceOfPoint, charLGeomPlaceEquiv, Place.congrEquiv_apply,
    Place.congrRingEquiv_toValuationSubring]

/-- `j` is integral at the place `j = a`. -/
theorem jElt_mem_charLGeomPlaceOfPoint (a : κ) : jElt κ ∈ (charLGeomPlaceOfPoint κ a).toValuationSubring := by
  rw [mem_charLGeomPlaceOfPoint_iff, ← ratFuncEquivCharLOneC_X, AlgEquiv.symm_apply_apply,
    RationalFunctionField.placeOfPoint_eq_ofHeightOneSpectrum, Place.ofHeightOneSpectrum_toValuationSubring,
    Valuation.mem_valuationSubring_iff, ← RatFunc.algebraMap_X]
  exact HeightOneSpectrum.valuation_le_one _ _

/-- `j − a` is not a unit at the place `j = a`. -/
theorem inv_jElt_sub_not_mem (a : κ) :
    (jElt κ - algebraMap κ _ a)⁻¹ ∉ (charLGeomPlaceOfPoint κ a).toValuationSubring := by
  set w := RationalFunctionField.heightOneSpectrumOfIrreducible κ (irreducible_X_sub_C a) with hwdef
  have hx : RatFunc.X - algebraMap κ (RatFunc κ) a = algebraMap κ[X] (RatFunc κ) (X - C a) := by
    rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    rfl
  have hlt : w.valuation (RatFunc κ) (RatFunc.X - algebraMap κ (RatFunc κ) a) < 1 := by
    rw [hx, HeightOneSpectrum.valuation_lt_one_iff_dvd, hwdef,
      RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal]
  have hpos : 0 < w.valuation (RatFunc κ) (RatFunc.X - algebraMap κ (RatFunc κ) a) := by
    rw [hx]
    exact zero_lt_iff.2 ((Valuation.ne_zero_iff _).2
      ((map_ne_zero_iff _ (IsFractionRing.injective κ[X] (RatFunc κ))).2 (X_sub_C_ne_zero a)))
  rw [mem_charLGeomPlaceOfPoint_iff, map_inv₀, map_sub, ← ratFuncEquivCharLOneC_X, AlgEquiv.symm_apply_apply,
    AlgEquiv.commutes, RationalFunctionField.placeOfPoint_eq_ofHeightOneSpectrum,
    Place.ofHeightOneSpectrum_toValuationSubring, Valuation.mem_valuationSubring_iff, map_inv₀, not_le,
    one_lt_inv₀ hpos]
  exact hlt

/-- **A place of the `j`-line is determined by the value of `j`.** If `j` is integral at `w` and `j − a` is not a unit
there, `w` is the place `j = a`. On the proof path it identifies Frobenius and Verschiebung on places. -/
theorem eq_charLGeomPlaceOfPoint (w : Place κ (modularFunctionFieldC κ 1)) (a : κ)
    (hj : jElt κ ∈ w.toValuationSubring)
    (ha : (jElt κ - algebraMap κ _ a)⁻¹ ∉ w.toValuationSubring) :
    w = charLGeomPlaceOfPoint κ a := by
  set v := (charLGeomPlaceEquiv κ).symm w with hvdef
  have hmem : ∀ y : RatFunc κ, y ∈ v.toValuationSubring ↔ ratFuncEquivCharLOneC κ y ∈ w.toValuationSubring := by
    intro y
    simp [hvdef, charLGeomPlaceEquiv, Place.congrEquiv_symm_apply, Place.congrRingEquiv_toValuationSubring]
  have hv : v = RationalFunctionField.placeOfPoint κ a := by
    apply eq_placeOfPoint
    · rw [hmem, ratFuncEquivCharLOneC_X]
      exact hj
    · rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or]
      right
      rw [hmem, map_inv₀, map_sub, ratFuncEquivCharLOneC_X, AlgEquiv.commutes]
      exact ha
  have hw : w = charLGeomPlaceEquiv κ v := ((charLGeomPlaceEquiv κ).apply_symm_apply w).symm
  rw [hw, hv]
  rfl

variable {κ} {ℓ : ℕ} [Fact ℓ.Prime] [CharP κ ℓ] (data : ModularPolynomialData ℓ) (hKr : KroneckerCongruence ℓ data)

/-- **Frobenius on the places of the `j`-line:** it sends the place `j = a` to the place `j = a^ℓ`. On the proof path
it is the `Fr` half of `T_ℓ ≡ Fr + Ver` on places. -/
theorem frobOnPlaces_charLGeomPlaceOfPoint (a : κ) :
    frobOnPlacesGeomLevel κ 1 data hKr (charLGeomPlaceOfPoint κ a) = charLGeomPlaceOfPoint κ (a ^ ℓ) := by
  have := charP_modularFunctionFieldC κ 1 (ℓ := ℓ)
  apply eq_charLGeomPlaceOfPoint
  · rw [mem_frobOnPlacesGeomLevel_iff, frobeniusGeomLevel_jq]
    exact pow_mem (jElt_mem_charLGeomPlaceOfPoint κ a) ℓ
  · rw [mem_frobOnPlacesGeomLevel_iff, map_inv₀, map_sub, frobeniusGeomLevel_jq, AlgHom.commutes, map_pow,
      ← sub_pow_char]
    intro hmem
    apply inv_jElt_sub_not_mem κ a
    have hsub : jElt κ - algebraMap κ _ a ∈ (charLGeomPlaceOfPoint κ a).toValuationSubring :=
      sub_mem (jElt_mem_charLGeomPlaceOfPoint κ a) ((charLGeomPlaceOfPoint κ a).algebraMap_mem' a)
    have hne : jElt κ - algebraMap κ _ a ≠ 0 := by
      intro h0
      apply inv_jElt_sub_not_mem κ a
      rw [h0, inv_zero]
      exact zero_mem _
    have hℓ : 1 ≤ ℓ := (Fact.out : ℓ.Prime).one_lt.le
    have : (jElt κ - algebraMap κ _ a)⁻¹ =
        ((jElt κ - algebraMap κ _ a) ^ ℓ)⁻¹ * (jElt κ - algebraMap κ _ a) ^ (ℓ - 1) := by
      rw [← pow_sub_one_mul (by omega : ℓ ≠ 0), mul_inv, mul_comm, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ hne), one_mul]
    rw [this]
    exact mul_mem hmem (pow_mem hsub _)

/-- **Verschiebung on the places of the `j`-line:** with `c^ℓ = a`, the Frobenius preimage of the place `j = a` is the
place `j = c`. On the proof path it is the `Ver` half of `T_ℓ ≡ Fr + Ver` on places. -/
theorem verOnPlaces_charLGeomPlaceOfPoint {a c : κ} (hc : c ^ ℓ = a) :
    verOnPlacesGeomLevel κ 1 data hKr (charLGeomPlaceOfPoint κ a) = charLGeomPlaceOfPoint κ c := by
  rw [← hc, ← frobOnPlaces_charLGeomPlaceOfPoint data hKr c, verOnPlacesGeomLevel_frobOnPlacesGeomLevel]

/-- **`Fr + Ver` on a place of the `j`-line:** the special-fibre Hecke correspondence sends the place `j = a` to the
place `j = a^ℓ` plus `ℓ` times the place `j = c`, `c^ℓ = a`. On the proof path it is the right-hand side of the
congruence relation on the `j`-line. -/
theorem heckeFibreGeomLevel_charLGeomPlaceOfPoint {a c : κ} (hc : c ^ ℓ = a) :
    heckeFibreGeomLevel κ 1 data hKr (Finsupp.single (charLGeomPlaceOfPoint κ a) 1) =
      Finsupp.single (charLGeomPlaceOfPoint κ (a ^ ℓ)) 1 + Finsupp.single (charLGeomPlaceOfPoint κ c) (ℓ : ℤ) := by
  rw [heckeFibreGeomLevel, AddMonoidHom.add_apply, frobeniusPushforwardGeomLevel_single,
    frobeniusPullbackGeomLevel_single, frobOnPlaces_charLGeomPlaceOfPoint, verOnPlaces_charLGeomPlaceOfPoint data hKr hc,
    one_mul]

end JLine

section ModuliCongruence

open ModularCurve IsLocalRing

variable {K : Type*} [Field K] (A : ValuationSubring K) {ℓ : ℕ} [NeZero ℓ] [Fact ℓ.Prime]
  [CharP (ResidueField A) ℓ] (data : ModularPolynomialData ℓ) (hKr : KroneckerCongruence ℓ data)

/-- `T_ℓ(a)` in the FLT tree's moduli dictionary: the formal sum of the `j`-invariants of the `ℓ + 1` neighbours of the
point `j = a`, the roots of `Φ_ℓ(a, Y)` in `K` with multiplicity. On the proof path it is the left-hand side of the
congruence relation on the `j`-line. -/
def heckeModuli (a : A) : K →₀ ℤ :=
  ((((kroneckerFibre A data a).map (algebraMap A K)).roots).map fun b => Finsupp.single b (1 : ℤ)).sum

open Classical in
/-- Reduction of `j`-values: the residue on `A`, and `0` off `A`. On the proof path it is the map `r` that the FLT
tree's `specializeModuli` reduces along. -/
def residueOrZero (x : K) : ResidueField A := if h : x ∈ A then residue A ⟨x, h⟩ else 0

/-- **The congruence relation on the `j`-line, in the FLT tree's places.** At a place `A` of an algebraically closed
`K` over `ℓ`, with `a ∈ A` and `c^ℓ = ā`: specializing `T_ℓ(a)` (the `ℓ + 1` neighbours of `j = a`) to the `j`-line mod
`ℓ` gives the special-fibre Hecke correspondence `Fr_* + Fr^*` of the place `j = ā`. On the proof path it is
`PlaceCongruence` on the `j`-line, built from Kronecker's congruence (`roots_kroneckerFibre_residue`), the
determination of places by `j` (`eq_charLGeomPlaceOfPoint`) and Frobenius on places
(`frobOnPlaces_charLGeomPlaceOfPoint`). -/
theorem specializeModuli_heckeModuli [IsAlgClosed K] (a : A) {c : ResidueField A} (hc : c ^ ℓ = residue A a) :
    specializeModuli (residueOrZero A) (heckeModuli A data a) =
      heckeFibreGeomLevel (ResidueField A) 1 data hKr
        (Finsupp.single (charLGeomPlaceOfPoint (ResidueField A) (residue A a)) 1) := by
  rw [heckeFibreGeomLevel_charLGeomPlaceOfPoint data hKr hc, heckeModuli, roots_kroneckerFibre_map,
    Multiset.map_map, map_multiset_sum, Multiset.map_map]
  have hfun : (⇑(specializeModuli (residueOrZero A)) ∘ (fun b : K => Finsupp.single b (1 : ℤ)) ∘
      ⇑(algebraMap A K)) =
      (fun y => Finsupp.single (charLGeomPlaceOfPoint (ResidueField A) y) (1 : ℤ)) ∘ ⇑(residue A) := by
    funext m
    simp [specializeModuli_single, residueOrZero, specializePlace]
  rw [hfun, ← Multiset.map_map, roots_kroneckerFibre_residue A data hKr a hc]
  simp [Multiset.map_nsmul, Multiset.sum_nsmul, Finsupp.smul_single]

end ModuliCongruence

end RH.MixedEichlerShimura
