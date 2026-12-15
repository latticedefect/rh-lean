import Vendor.Whole.Dec14.MixedEichlerShimura.HeckeRoots
import Vendor.Whole.Dec14.MixedEichlerShimura.PlaceReduction
import Vendor.Whole.Dec14.MixedEichlerShimura.JZeroJoin

/-!
# The Eichler–Shimura congruence on the places of `X₀(1)`: `PlaceCongruence 1`

For every place reduction `r` from FLT's characteristic-`0` model of `X₀(1)` over `ℚ̄` to the `j`-line over the residue
field of a place `A` over `ℓ`, and every place `P`, `r_*(T_ℓ P) = Fr_*(r P) + Fr^*(r P)`.
* `P` the place `j = a` with `a ∈ A`: `T_ℓ(j = a)` is the sum of `j = b` over the roots of `Φ_ℓ(a, Y)`
  (`heckeDivBar_placeOfJ_of_div`). The roots are integral and reduce to `ā^ℓ` once and `ā^{1/ℓ}` `ℓ` times
  (`roots_kroneckerFibre_residue`), `r(j = b) = (j = b̄)` (`reduction_placeOfJ_of_div`), and the right side is
  `heckeFibreGeomLevel_charLGeomPlaceOfPoint`.
* `P` the place `j = a` with `a ∉ A`: the roots of `Φ_ℓ(a, Y)` are not integral either (`Φ_ℓ` is monic and symmetric),
  `r` sends each `j = b` to the cusp, and both sides are `(ℓ + 1)` times the cusp.
* `P` the cusp: `T_ℓ(∞) = (ℓ + 1)∞` (from `ord_∞ Φ_ℓ(j, 0) = −(ℓ + 1)`), `r(∞) = ∞̄`, and Frobenius fixes `∞̄`.

The cusp of `K(X)` is the image of the place `X = 0` under `X ↦ 1/X` (`placeInfty`); the divisor of `j − a` is
`(j = a) − ∞` (`ord_jBar_sub`), so no principal-divisor hypothesis on the `j`-line is needed. The reductions use only
the divisor clause of `IsLaurentPlaceReduction`: on `j` for the cusp, on `a⁻¹ j − 1` (integral, reducing to `−1`) for
`a ∉ A`.
-/

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 400000

noncomputable section

namespace RH.MixedEichlerShimura

open ModularCurve AlgebraicCurve Polynomial IsDedekindDomain IsLocalRing

/-! ## Orders of constants -/

section OrdConst

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F)

/-- A nonzero constant has order `0` at every place. -/
theorem ord_algebraMap_of_ne_zero {c : K} (hc : c ≠ 0) : v.ord (algebraMap K F c) = 0 := by
  have hc' : algebraMap K F c ≠ 0 := (map_ne_zero_iff _ (algebraMap K F).injective).2 hc
  have hci : algebraMap K F c⁻¹ ≠ 0 := (map_ne_zero_iff _ (algebraMap K F).injective).2 (inv_ne_zero hc)
  have h1 := Place.ord_mul v hc' hci
  rw [← map_mul, mul_inv_cancel₀ hc, map_one, Place.ord_one] at h1
  have h2 := v.ord_nonneg_of_mem (v.algebraMap_mem' c)
  have h3 := v.ord_nonneg_of_mem (v.algebraMap_mem' c⁻¹)
  omega

/-- `−1` has order `0` at every place. -/
theorem ord_neg_one : v.ord (-1 : F) = 0 := by
  have h := Place.ord_mul v (neg_ne_zero.2 (one_ne_zero (α := F))) (neg_ne_zero.2 (one_ne_zero (α := F)))
  rw [neg_one_mul, neg_neg, Place.ord_one] at h
  omega

end OrdConst

/-! ## The place at infinity of `K(X)` -/

section RatFuncInfty

variable (K : Type*) [Field K]

/-- `1/X` is transcendental over `K`. -/
theorem transcendental_X_inv : Transcendental K (RatFunc.X⁻¹ : RatFunc K) := fun h =>
  RatFunc.transcendental_X (K := K) (IsAlgebraic.inv_iff.1 h)

/-- `K(1/X) = K(X)`. -/
theorem adjoin_X_inv_eq_top : IntermediateField.adjoin K {(RatFunc.X⁻¹ : RatFunc K)} = ⊤ := by
  rw [eq_top_iff, ← RatFunc.adjoin_X, IntermediateField.adjoin_simple_le_iff]
  have h := inv_mem (IntermediateField.mem_adjoin_simple_self K (RatFunc.X⁻¹ : RatFunc K))
  rwa [inv_inv] at h

/-- The involution `X ↦ 1/X` of `K(X)`. -/
def invX : RatFunc K ≃ₐ[K] RatFunc K :=
  (RatFunc.algEquivOfTranscendental (RatFunc.X⁻¹ : RatFunc K) (transcendental_X_inv K)).trans
    ((IntermediateField.equivOfEq (adjoin_X_inv_eq_top K)).trans IntermediateField.topEquiv)

theorem invX_X : invX K RatFunc.X = RatFunc.X⁻¹ := by
  simp [invX]

theorem invX_X_inv : invX K RatFunc.X⁻¹ = RatFunc.X := by
  rw [map_inv₀, invX_X, inv_inv]

theorem invX_symm_X : (invX K).symm RatFunc.X = RatFunc.X⁻¹ := by
  rw [AlgEquiv.symm_apply_eq, invX_X_inv]

theorem algebraMap_eq_aeval_X (g : K[X]) : algebraMap K[X] (RatFunc K) g = aeval (RatFunc.X : RatFunc K) g := by
  rw [← RatFunc.algebraMap_X, aeval_algebraMap_apply, aeval_X_left_apply]

theorem invX_algebraMap (g : K[X]) :
    invX K (algebraMap K[X] (RatFunc K) g) = aeval (RatFunc.X⁻¹ : RatFunc K) g := by
  rw [algebraMap_eq_aeval_X, ← aeval_algHom_apply, invX_X]

/-- **The place at infinity of `K(X)`**: the image of the place `X = 0` under `X ↦ 1/X`. -/
def placeInfty : Place K (RatFunc K) :=
  (Place.congrEquiv (invX K).toRingEquiv (fun c => (invX K).commutes c)).symm
    (RationalFunctionField.placeOfPoint K 0)

theorem mem_placeInfty_iff (f : RatFunc K) :
    f ∈ (placeInfty K).toValuationSubring ↔
      invX K f ∈ (RationalFunctionField.placeOfPoint K 0).toValuationSubring := by
  simp [placeInfty, Place.congrEquiv_symm_apply, Place.congrRingEquiv_toValuationSubring]

theorem ord_placeInfty (f : RatFunc K) :
    (placeInfty K).ord f = (RationalFunctionField.placeOfPoint K 0).ord (invX K f) := by
  conv_lhs => rw [← (invX K).symm_apply_apply f]
  exact Place.ord_congrRingEquiv (invX K).toRingEquiv.symm
    (Place.symm_algebraMap_comm (invX K).toRingEquiv (fun c => (invX K).commutes c)) _ (invX K f)

/-- `X` has order `1` at the place `X = 0`. -/
theorem ord_placeOfPoint_zero_X : (RationalFunctionField.placeOfPoint K 0).ord RatFunc.X = 1 := by
  have h := ord_X_sub_placeOfPoint (K := K) 0
  rwa [map_zero, sub_zero] at h

/-- `X` is not integral at infinity. -/
theorem X_not_mem_placeInfty : (RatFunc.X : RatFunc K) ∉ (placeInfty K).toValuationSubring := by
  rw [mem_placeInfty_iff, invX_X]
  have h := inv_X_sub_not_mem_placeOfPoint (K := K) 0
  rwa [map_zero, sub_zero] at h

/-- `X` has a simple pole at infinity. -/
theorem ord_placeInfty_X : (placeInfty K).ord RatFunc.X = -1 := by
  rw [ord_placeInfty, invX_X, Place.ord_inv, ord_placeOfPoint_zero_X]

/-- **The place at infinity is the only place where `X` is not integral.** -/
theorem eq_placeInfty (v : Place K (RatFunc K)) (hv : (RatFunc.X : RatFunc K) ∉ v.toValuationSubring) :
    v = placeInfty K := by
  set e := Place.congrEquiv (invX K).toRingEquiv (fun c => (invX K).commutes c) with hedef
  have hmem : ∀ y, y ∈ (e v).toValuationSubring ↔ (invX K).symm y ∈ v.toValuationSubring := by
    intro y
    simp [hedef, Place.congrEquiv_apply, Place.congrRingEquiv_toValuationSubring]
  have hXinv : (RatFunc.X : RatFunc K)⁻¹ ∈ v.toValuationSubring :=
    (v.toValuationSubring.mem_or_inv_mem _).resolve_left hv
  have hw : e v = RationalFunctionField.placeOfPoint K 0 := by
    apply eq_placeOfPoint
    · rw [hmem, invX_symm_X]
      exact hXinv
    · rw [map_zero, sub_zero, ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or]
      right
      rw [hmem, map_inv₀, invX_symm_X, inv_inv]
      exact hv
  rw [← e.symm_apply_apply v, hw]
  rfl

/-- **A nonzero polynomial has order minus its degree at infinity.** -/
theorem ord_placeInfty_algebraMap (g : K[X]) (hg : g ≠ 0) :
    (placeInfty K).ord (algebraMap K[X] (RatFunc K) g) = -(g.natDegree : ℤ) := by
  have hX0 : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  letI : Invertible ((RatFunc.X : RatFunc K)⁻¹) := invertibleOfNonzero (inv_ne_zero hX0)
  have hrev : aeval ((RatFunc.X : RatFunc K)⁻¹) g =
      algebraMap K[X] (RatFunc K) g.reverse * ((RatFunc.X : RatFunc K)⁻¹) ^ g.natDegree := by
    have h := eval₂_reverse_mul_pow (algebraMap K (RatFunc K)) ((RatFunc.X : RatFunc K)⁻¹) g
    rw [invOf_eq_inv, inv_inv] at h
    rw [aeval_def, ← h, algebraMap_eq_aeval_X, aeval_def]
  have hrev0 : g.reverse ≠ 0 := fun h => hg (reverse_eq_zero.1 h)
  have hroot : g.reverse.rootMultiplicity 0 = 0 := by
    apply rootMultiplicity_eq_zero
    rw [IsRoot.def, ← coeff_zero_eq_eval_zero, coeff_zero_reverse]
    exact leadingCoeff_ne_zero.2 hg
  rw [ord_placeInfty, invX_algebraMap, hrev,
    Place.ord_mul _ ((map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).2 hrev0)
      (pow_ne_zero _ (inv_ne_zero hX0)),
    ord_placeOfPoint_algebraMap _ hrev0, hroot, ← zpow_natCast, Place.ord_zpow, Place.ord_inv,
    ord_placeOfPoint_zero_X]
  push_cast
  ring

end RatFuncInfty

/-! ## The cusp of the characteristic-`0` `j`-line -/

section CharZeroCusp

variable (L : Type*) [Field L] [Algebra ℚ L] [IsAlgClosed L]

/-- **The cusp of the characteristic-`0` `j`-line**: the pole of `j`. -/
def cuspJ : Place L (laurentBaseChange L (modularFunctionFieldFull 1)) :=
  Place.congrEquiv (jLineRatFunc L).toRingEquiv (fun c => (jLineRatFunc L).commutes c) (placeInfty L)

theorem mem_cuspJ_iff (y : laurentBaseChange L (modularFunctionFieldFull 1)) :
    y ∈ (cuspJ L).toValuationSubring ↔ (jLineRatFunc L).symm y ∈ (placeInfty L).toValuationSubring := by
  simp [cuspJ, Place.congrEquiv_apply, Place.congrRingEquiv_toValuationSubring]

theorem jBar_not_mem_cuspJ : jBar L ∉ (cuspJ L).toValuationSubring := by
  rw [mem_cuspJ_iff, ← jLineRatFunc_X L, AlgEquiv.symm_apply_apply]
  exact X_not_mem_placeInfty L

/-- **The cusp is the only pole of `j`.** -/
theorem eq_cuspJ (v : Place L (laurentBaseChange L (modularFunctionFieldFull 1)))
    (hv : jBar L ∉ v.toValuationSubring) : v = cuspJ L := by
  set e := Place.congrEquiv (jLineRatFunc L).toRingEquiv (fun c => (jLineRatFunc L).commutes c) with hedef
  have hmem : ∀ y, y ∈ (e.symm v).toValuationSubring ↔ jLineRatFunc L y ∈ v.toValuationSubring := by
    intro y
    simp [hedef, Place.congrEquiv_symm_apply, Place.congrRingEquiv_toValuationSubring]
  have h : e.symm v = placeInfty L := eq_placeInfty L _ (by rw [hmem, jLineRatFunc_X L]; exact hv)
  rw [← e.apply_symm_apply v, h]
  rfl

theorem placeOfJ_ne_cuspJ (a : L) : placeOfJ L a ≠ cuspJ L := fun h =>
  jBar_not_mem_cuspJ L (h ▸ jBar_mem_placeOfJ L a)

/-- A nonzero polynomial in `j` has order minus its degree at the cusp. -/
theorem ord_cuspJ_aeval (g : L[X]) (hg : g ≠ 0) : (cuspJ L).ord (aeval (jBar L) g) = -(g.natDegree : ℤ) := by
  rw [aeval_jBar_eq]
  exact (Place.ord_congrRingEquiv (jLineRatFunc L).toRingEquiv (fun c => (jLineRatFunc L).commutes c)
    (placeInfty L) _).trans (ord_placeInfty_algebraMap L g hg)

open Classical in
/-- **The divisor of `j − a` is `(j = a) − ∞`.** On the proof path it replaces a principal-divisor hypothesis on the
`j`-line in `T_ℓ` and in the reduction of places. -/
theorem ord_jBar_sub (a : L) (P : Place L (laurentBaseChange L (modularFunctionFieldFull 1))) :
    P.ord (jBar L - algebraMap L (laurentBaseChange L (modularFunctionFieldFull 1)) a) =
      (Finsupp.single (placeOfJ L a) 1 - Finsupp.single (cuspJ L) 1 :
        Divisor L (laurentBaseChange L (modularFunctionFieldFull 1))) P := by
  have hfX : jBar L - algebraMap L (laurentBaseChange L (modularFunctionFieldFull 1)) a =
      aeval (jBar L) (X - C a) := by
    rw [map_sub, aeval_X, aeval_C]
  rcases placeOfJ_or_pole L P with ⟨b, rfl⟩ | hpole
  · rw [hfX, ord_placeOfJ_aeval L _ (X_sub_C_ne_zero a), rootMultiplicity_X_sub_C, Finsupp.sub_apply,
      Finsupp.single_apply, Finsupp.single_apply, if_neg (placeOfJ_ne_cuspJ L b).symm]
    by_cases h : b = a
    · subst h
      simp
    · rw [if_neg h, if_neg (fun h' => h (placeOfJ_injective L h').symm)]
      simp
  · obtain rfl := eq_cuspJ L P hpole
    rw [hfX, ord_cuspJ_aeval L _ (X_sub_C_ne_zero a), natDegree_X_sub_C, Finsupp.sub_apply, Finsupp.single_apply,
      Finsupp.single_apply, if_neg (placeOfJ_ne_cuspJ L a), if_pos rfl]
    simp

variable {ℓ : ℕ} [Fact ℓ.Prime] [NeZero ℓ] (data : ModularPolynomialData ℓ)

theorem natDegree_phiFibre (a : L) : (phiFibre L data a).natDegree = ℓ + 1 := by
  rw [phiFibre, data.monic.natDegree_map, data.natDegree_eq, dedekindPsi_of_prime Fact.out]

/-- **`T_ℓ` of the cusp is `ℓ + 1` times the cusp.** `T_ℓ(∞) = T_ℓ(j = 0) − T_ℓ(div j)`; the first term vanishes at
`∞` and the second has order `ord_∞ Φ_ℓ(j, 0) = −(ℓ + 1)` there. -/
theorem heckeDivBar_cuspJ (hα : HeckeAlphaBarIntegral L 1 ℓ) (hβ : HeckeBetaBarIntegral L 1 ℓ)
    [HasPrincipalDivisors L (laurentBaseChange L (modularFunctionFieldFull (1 * ℓ)))]
    (hfin : FiniteAlong L (heckeAlphaBar L 1 ℓ)) (hN : NormFormulaAlong L (heckeAlphaBar L 1 ℓ) hfin) :
    heckeDivBar hα hβ (Finsupp.single (cuspJ L) 1) = Finsupp.single (cuspJ L) ((ℓ : ℤ) + 1) := by
  classical
  obtain ⟨data, -⟩ := exists_modularPolynomialData_evalSymm ℓ
  obtain ⟨D, hDdef⟩ : ∃ D : Divisor L (laurentBaseChange L (modularFunctionFieldFull 1)),
      D = Finsupp.single (placeOfJ L 0) 1 - Finsupp.single (cuspJ L) 1 := ⟨_, rfl⟩
  have hD : ∀ v, D v = v.ord (jBar L - algebraMap L (laurentBaseChange L (modularFunctionFieldFull 1)) 0) :=
    fun v => by rw [hDdef]; exact (ord_jBar_sub L 0 v).symm
  have hsplit : Finsupp.single (cuspJ L) 1 = Finsupp.single (placeOfJ L 0) 1 - D := by rw [hDdef, sub_sub_cancel]
  have hphi : phiAt L data 0 ≠ 0 := by
    rw [phiAt_eq_phiFibre]
    exact (phiFibre_monic L data 0).ne_zero
  ext v
  rcases placeOfJ_or_pole L v with ⟨b, rfl⟩ | hpole
  · rw [heckeDivBar_pole_support L hα hβ _ (jBar_not_mem_cuspJ L) _ (jBar_mem_placeOfJ L b),
      Finsupp.single_apply, if_neg (placeOfJ_ne_cuspJ L b).symm]
  · obtain rfl := eq_cuspJ L v hpole
    rw [hsplit, map_sub, Finsupp.sub_apply,
      heckeDivBar_finite_support L hα hβ _ (jBar_mem_placeOfJ L 0) _ (jBar_not_mem_cuspJ L),
      heckeDivBar_div hα hβ hfin hN _ (jBar_sub_ne_zero (0 : L)) D hD, norm_beta_jBar_sub L data 0,
      ord_neg_one_pow_mul _ _ (aeval_jBar_ne_zero L hphi), ord_cuspJ_aeval L _ hphi, Finsupp.single_apply, if_pos rfl,
      phiAt_eq_phiFibre, natDegree_phiFibre]
    push_cast
    ring

/-- `Φ_ℓ(a, b) = Φ_ℓ(b, a)` read through the two specializations. -/
theorem eval_phiFibre_eq_eval_phiAt (a b : L) : (phiFibre L data a).eval b = (phiAt L data b).eval a := by
  have hhom : (evalRingHom b).comp (mapRingHom (eval₂RingHom (Int.castRingHom L) a)) =
      (evalRingHom a).comp ((evalRingHom (C b)).comp (mapRingHom (mapRingHom (Int.castRingHom L)))) := by
    apply Polynomial.ringHom_ext'
    · apply ringHom_ext_intPoly
      simp
    · simp
  exact RingHom.congr_fun hhom data.Φ

end CharZeroCusp

/-! ## The cusp of the `j`-line in characteristic `ℓ` -/

section CharLCusp

variable (κ : Type*) [Field κ]

/-- **The cusp of the `j`-line over `κ`**: the pole of `j`. -/
def cuspC : Place κ (modularFunctionFieldC κ 1) := charLGeomPlaceEquiv κ (placeInfty κ)

theorem mem_cuspC_iff (y : modularFunctionFieldC κ 1) :
    y ∈ (cuspC κ).toValuationSubring ↔ (ratFuncEquivCharLOneC κ).symm y ∈ (placeInfty κ).toValuationSubring := by
  simp [cuspC, charLGeomPlaceEquiv, Place.congrEquiv_apply, Place.congrRingEquiv_toValuationSubring]

theorem jElt_not_mem_cuspC : jElt κ ∉ (cuspC κ).toValuationSubring := by
  rw [mem_cuspC_iff, ← ratFuncEquivCharLOneC_X, AlgEquiv.symm_apply_apply]
  exact X_not_mem_placeInfty κ

/-- **The cusp is the only pole of `j` over `κ`.** -/
theorem eq_cuspC (v : Place κ (modularFunctionFieldC κ 1)) (hv : jElt κ ∉ v.toValuationSubring) : v = cuspC κ := by
  set e := charLGeomPlaceEquiv κ with hedef
  have hmem : ∀ y, y ∈ (e.symm v).toValuationSubring ↔ ratFuncEquivCharLOneC κ y ∈ v.toValuationSubring := by
    intro y
    simp [hedef, charLGeomPlaceEquiv, Place.congrEquiv_symm_apply, Place.congrRingEquiv_toValuationSubring]
  have h : e.symm v = placeInfty κ := eq_placeInfty κ _ (by rw [hmem, ratFuncEquivCharLOneC_X]; exact hv)
  rw [← e.apply_symm_apply v, h]
  rfl

/-- `j` has a simple pole at the cusp over `κ`. -/
theorem ord_cuspC_jElt : (cuspC κ).ord (jElt κ) = -1 := by
  rw [← ratFuncEquivCharLOneC_X]
  exact (Place.ord_congrRingEquiv (ratFuncEquivCharLOneC κ).toRingEquiv
    (fun c => (ratFuncEquivCharLOneC κ).commutes c) (placeInfty κ) RatFunc.X).trans (ord_placeInfty_X κ)

variable {κ} {ℓ : ℕ} [Fact ℓ.Prime] [CharP κ ℓ] (data : ModularPolynomialData ℓ) (hKr : KroneckerCongruence ℓ data)

/-- **Frobenius fixes the cusp.** -/
theorem frobOnPlaces_cuspC : frobOnPlacesGeomLevel κ 1 data hKr (cuspC κ) = cuspC κ := by
  apply eq_cuspC
  rw [mem_frobOnPlacesGeomLevel_iff, frobeniusGeomLevel_jq]
  intro h
  apply jElt_not_mem_cuspC κ
  have hinv : (jElt κ)⁻¹ ∈ (cuspC κ).toValuationSubring :=
    ((cuspC κ).toValuationSubring.mem_or_inv_mem _).resolve_left (jElt_not_mem_cuspC κ)
  have hne : jElt κ ≠ 0 := fun h0 => jElt_not_mem_cuspC κ (h0 ▸ zero_mem _)
  have hℓ : 1 ≤ ℓ := (Fact.out : ℓ.Prime).one_lt.le
  have heq : jElt κ = jElt κ ^ ℓ * (jElt κ)⁻¹ ^ (ℓ - 1) := by
    rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero _ hne), ← pow_succ', Nat.sub_add_cancel hℓ]
  rw [heq]
  exact mul_mem h (pow_mem hinv _)

/-- **Verschiebung fixes the cusp.** -/
theorem verOnPlaces_cuspC : verOnPlacesGeomLevel κ 1 data hKr (cuspC κ) = cuspC κ := by
  have h : verOnPlacesGeomLevel κ 1 data hKr (frobOnPlacesGeomLevel κ 1 data hKr (cuspC κ)) = cuspC κ := by
    rw [verOnPlacesGeomLevel_frobOnPlacesGeomLevel]
  rwa [frobOnPlaces_cuspC] at h

/-- **`Fr + Ver` on the cusp is `ℓ + 1` times the cusp.** -/
theorem heckeFibreGeomLevel_cuspC :
    heckeFibreGeomLevel κ 1 data hKr (Finsupp.single (cuspC κ) 1) = Finsupp.single (cuspC κ) ((ℓ : ℤ) + 1) := by
  rw [heckeFibreGeomLevel, AddMonoidHom.add_apply, frobeniusPushforwardGeomLevel_single,
    frobeniusPullbackGeomLevel_single, frobOnPlaces_cuspC, verOnPlaces_cuspC, one_mul, ← Finsupp.single_add, add_comm]

end CharLCusp

/-! ## The reduction of the cusp and of the non-integral places -/

section Reductions

variable {L : Type*} [Field L] [Algebra ℚ L] [IsAlgClosed L] (A : ValuationSubring L)

/-- **FLT's place reduction sends the place `j = a`, `a ∈ A`, to the place `j = ā`** (with `div(j − a)` from
`ord_jBar_sub`). -/
theorem reduction_placeOfJ_coe
    (r : Place L (laurentBaseChange L (modularFunctionFieldFull 1)) →
      Place (ResidueField A) (modularFunctionFieldC (ResidueField A) 1))
    (hr : IsLaurentPlaceReduction A (residue A) (modularFunctionFieldFull 1)
      (modularFunctionFieldC (ResidueField A) 1) r) (a : A) :
    r (placeOfJ L (a : L)) = charLGeomPlaceOfPoint (ResidueField A) (residue A a) :=
  reduction_placeOfJ_of_div A r hr a _ fun P => (ord_jBar_sub L (a : L) P).symm

open Classical in
/-- **FLT's place reduction sends the cusp to the cusp.** The divisor clause on `j`: `r_*((j = 0) − ∞) = (j̄ = 0) − ∞̄`,
read at `∞̄`. -/
theorem reduction_cuspJ
    (r : Place L (laurentBaseChange L (modularFunctionFieldFull 1)) →
      Place (ResidueField A) (modularFunctionFieldC (ResidueField A) 1))
    (hr : IsLaurentPlaceReduction A (residue A) (modularFunctionFieldFull 1)
      (modularFunctionFieldC (ResidueField A) 1) r) :
    r (cuspJ L) = cuspC (ResidueField A) := by
  have h := mapDomain_div_jBar_sub A r hr 0 _ (fun P => (ord_jBar_sub L ((0 : A) : L) P).symm)
    (cuspC (ResidueField A))
  rw [map_zero, map_zero, sub_zero, ord_cuspC_jElt, Finsupp.mapDomain_sub, Finsupp.mapDomain_single,
    Finsupp.mapDomain_single, reduction_placeOfJ_coe A r hr 0, map_zero, Finsupp.sub_apply, Finsupp.single_apply,
    Finsupp.single_apply, if_neg (fun h' => jElt_not_mem_cuspC _ (h' ▸ jElt_mem_charLGeomPlaceOfPoint _ _))] at h
  by_contra hne
  rw [if_neg hne] at h
  simp at h

open Classical in
/-- **FLT's place reduction sends `j = a`, `a ∉ A`, to the cusp.** The divisor clause on `a⁻¹ j − 1`, which is
integral and reduces to `−1`: `r_*((j = a) − ∞) = 0`. -/
theorem reduction_placeOfJ_of_not_mem
    (r : Place L (laurentBaseChange L (modularFunctionFieldFull 1)) →
      Place (ResidueField A) (modularFunctionFieldC (ResidueField A) 1))
    (hr : IsLaurentPlaceReduction A (residue A) (modularFunctionFieldFull 1)
      (modularFunctionFieldC (ResidueField A) 1) r) (a : L) (ha : a ∉ A) :
    r (placeOfJ L a) = cuspC (ResidueField A) := by
  set κ := ResidueField A
  have ha0 : a ≠ 0 := fun h => ha (h ▸ zero_mem A)
  have hinvA : a⁻¹ ∈ A := (A.mem_or_inv_mem a).resolve_left ha
  set c : A := ⟨a⁻¹, hinvA⟩ with hcdef
  have hc0 : residue A c = 0 := by
    rw [residue_eq_zero_iff, A.valuation_lt_one_iff, ← ValuationSubring.mem_nonunits_iff,
      ValuationSubring.mem_nonunits_iff_or]
    right
    show (a⁻¹)⁻¹ ∉ A
    rwa [inv_inv]
  set y : LaurentSeries A := HahnSeries.single 0 c * jqModC A - 1 with hydef
  have hval : algebraMap L (laurentBaseChange L (modularFunctionFieldFull 1)) a⁻¹ *
      (jBar L - algebraMap L _ a) = algebraMap L _ a⁻¹ * jBar L - 1 := by
    rw [mul_sub, ← map_mul, inv_mul_cancel₀ ha0, map_one]
  have hyL : coeffMap A.subtype y = ((algebraMap L (laurentBaseChange L (modularFunctionFieldFull 1)) a⁻¹ *
      (jBar L - algebraMap L _ a) : laurentBaseChange L (modularFunctionFieldFull 1)) : LaurentSeries L) := by
    rw [hval, hydef, map_sub, map_mul, coeffMap_jqModC, coeffMap_single, map_one]
    show HahnSeries.single 0 (a⁻¹) * jqModC L - 1 = algebraMap L (LaurentSeries L) a⁻¹ * coeffEmb L jq - 1
    rw [algebraMap_laurentSeries_eq_single, coeffEmb, ← jqModC_rat, coeffMap_jqModC]
  have hyk' : coeffMap (residue A) y = -1 := by
    rw [hydef, map_sub, map_mul, coeffMap_single, hc0, map_one]
    simp
  have hy : coeffMap A.subtype y ∈ laurentBaseChange L (modularFunctionFieldFull 1) := by
    rw [hyL]
    exact SetLike.coe_mem _
  have hyk : coeffMap (residue A) y ∈ modularFunctionFieldC κ 1 := by
    rw [hyk']
    exact neg_mem (one_mem _)
  have hyk0 : coeffMap (residue A) y ≠ 0 := by
    rw [hyk']
    exact neg_ne_zero.2 one_ne_zero
  have hfeq : (⟨coeffMap A.subtype y, hy⟩ : laurentBaseChange L (modularFunctionFieldFull 1)) =
      algebraMap L _ a⁻¹ * (jBar L - algebraMap L _ a) := Subtype.ext hyL
  have hgeq : (⟨coeffMap (residue A) y, hyk⟩ : modularFunctionFieldC κ 1) = -1 :=
    Subtype.ext (by show coeffMap (residue A) y = _; rw [hyk']; rfl)
  obtain ⟨D, hDdef⟩ : ∃ D : Divisor L (laurentBaseChange L (modularFunctionFieldFull 1)),
      D = Finsupp.single (placeOfJ L a) 1 - Finsupp.single (cuspJ L) 1 := ⟨_, rfl⟩
  have hD : ∀ P, D P = P.ord (⟨coeffMap A.subtype y, hy⟩ : laurentBaseChange L (modularFunctionFieldFull 1)) := by
    intro P
    rw [hfeq, Place.ord_mul _ ((map_ne_zero_iff _ (algebraMap L _).injective).2 (inv_ne_zero ha0))
      (jBar_sub_ne_zero a), ord_algebraMap_of_ne_zero _ (inv_ne_zero ha0), zero_add, hDdef]
    exact (ord_jBar_sub L a P).symm
  have h := hr.2 y hy hyk hyk0 D hD (cuspC κ)
  rw [hgeq, ord_neg_one, hDdef, Finsupp.mapDomain_sub, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
    reduction_cuspJ A r hr, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply, if_pos rfl] at h
  by_contra hne
  rw [if_neg hne] at h
  simp at h

end Reductions

/-! ## `PlaceCongruence 1` -/

section Join

/-- The pushforward of a sum of places is the sum of their images. -/
theorem mapDomain_sum_single {α β γ : Type*} (r : α → β) (f : γ → α) (s : Multiset γ) :
    Finsupp.mapDomain r ((s.map fun x => Finsupp.single (f x) (1 : ℤ)).sum) =
      ((s.map fun x => r (f x)).map fun y => Finsupp.single y (1 : ℤ)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih => simp [Finsupp.mapDomain_add, ih]

variable {L : Type*} [Field L] [Algebra ℚ L] [IsAlgClosed L] (A : ValuationSubring L) {ℓ : ℕ} [Fact ℓ.Prime]
  [NeZero ℓ] [CharP (ResidueField A) ℓ] (data : ModularPolynomialData ℓ) (hKr : KroneckerCongruence ℓ data)

/-- `Φ_ℓ(a, Y)` over `L` for `a ∈ A` is Kronecker's fibre over `A`, mapped to `L`. -/
theorem phiFibre_coe (a : A) : phiFibre L data (a : L) = (kroneckerFibre A data a).map (algebraMap A L) := by
  rw [phiFibre, kroneckerFibre, Polynomial.map_map]
  congr 1
  apply ringHom_ext_intPoly
  rw [RingHom.comp_apply, coe_eval₂RingHom, coe_eval₂RingHom, eval₂_X, eval₂_X]
  rfl

variable [IsAlgClosed (ResidueField A)]
  (hα : HeckeAlphaBarIntegral L 1 ℓ) (hβ : HeckeBetaBarIntegral L 1 ℓ)
  [HasPrincipalDivisors L (laurentBaseChange L (modularFunctionFieldFull (1 * ℓ)))]
  (hfin : FiniteAlong L (heckeAlphaBar L 1 ℓ)) (hN : NormFormulaAlong L (heckeAlphaBar L 1 ℓ) hfin)
  (r : Place L (laurentBaseChange L (modularFunctionFieldFull 1)) →
    Place (ResidueField A) (modularFunctionFieldC (ResidueField A) 1))
  (hr : IsLaurentPlaceReduction A (residue A) (modularFunctionFieldFull 1)
    (modularFunctionFieldC (ResidueField A) 1) r)

include hfin hN hr in
/-- **The congruence at an integral place `j = a`**: `r_*(T_ℓ(j = a)) = (j = ā^ℓ) + ℓ (j = ā^{1/ℓ})`. -/
theorem placeCongruence_placeOfJ_of_mem (a : A) :
    Finsupp.mapDomain r (heckeDivBar hα hβ (Finsupp.single (placeOfJ L (a : L)) 1)) =
      heckeFibreGeomLevel (ResidueField A) 1 data hKr (Finsupp.single (r (placeOfJ L (a : L))) 1) := by
  classical
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (residue A a) (Fact.out : ℓ.Prime).pos
  have hR : (phiFibre L data (a : L)).roots = (kroneckerFibre A data a).roots.map (algebraMap A L) := by
    rw [phiFibre_coe A data a, roots_kroneckerFibre_map A data a]
  have hP : ((kroneckerFibre A data a).roots.map (algebraMap A L)).map (fun b => r (placeOfJ L b)) =
      ({residue A a ^ ℓ} + ℓ • {c} : Multiset (ResidueField A)).map (charLGeomPlaceOfPoint (ResidueField A)) := by
    rw [← roots_kroneckerFibre_residue A data hKr a hc, Multiset.map_map, Multiset.map_map]
    exact Multiset.map_congr rfl fun m _ => reduction_placeOfJ_coe A r hr m
  rw [heckeDivBar_placeOfJ_of_div L data hα hβ hfin hN _ _ (fun P => (ord_jBar_sub L (a : L) P).symm),
    mapDomain_sum_single, hR, hP, reduction_placeOfJ_coe A r hr a,
    heckeFibreGeomLevel_charLGeomPlaceOfPoint data hKr hc]
  simp [Multiset.map_nsmul, Multiset.sum_nsmul, Finsupp.smul_single]

include hfin hN hr in
/-- **The congruence at a non-integral place `j = a`**: both sides are `ℓ + 1` times the cusp. -/
theorem placeCongruence_placeOfJ_of_not_mem (a : L) (ha : a ∉ A) :
    Finsupp.mapDomain r (heckeDivBar hα hβ (Finsupp.single (placeOfJ L a) 1)) =
      heckeFibreGeomLevel (ResidueField A) 1 data hKr (Finsupp.single (r (placeOfJ L a)) 1) := by
  classical
  have hroots : ∀ b ∈ (phiFibre L data a).roots, b ∉ A := by
    intro b hb hbA
    apply ha
    have h0 : (phiFibre L data b).eval a = 0 := by
      rw [← phiAt_eq_phiFibre, ← eval_phiFibre_eq_eval_phiAt]
      exact (mem_roots (phiFibre_monic L data a).ne_zero).1 hb
    apply mem_of_isIntegral A
    refine ⟨kroneckerFibre A data ⟨b, hbA⟩, kroneckerFibre_monic A data _, ?_⟩
    rw [← eval_map, ← phiFibre_coe A data ⟨b, hbA⟩]
    exact h0
  have hcard : Multiset.card (phiFibre L data a).roots = ℓ + 1 := by
    rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_phiFibre]
  have hmap : (phiFibre L data a).roots.map (fun b => r (placeOfJ L b)) =
      Multiset.replicate (ℓ + 1) (cuspC (ResidueField A)) := by
    rw [Multiset.eq_replicate]
    refine ⟨by rw [Multiset.card_map, hcard], fun Q hQ => ?_⟩
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hQ
    exact reduction_placeOfJ_of_not_mem A r hr b (hroots b hb)
  rw [heckeDivBar_placeOfJ_of_div L data hα hβ hfin hN _ _ (fun P => (ord_jBar_sub L a P).symm),
    mapDomain_sum_single, hmap, reduction_placeOfJ_of_not_mem A r hr a ha, heckeFibreGeomLevel_cuspC data hKr,
    Multiset.map_replicate, Multiset.sum_replicate]
  simp [Finsupp.smul_single]

include hfin hN hr in
/-- **The congruence at the cusp**: both sides are `ℓ + 1` times the cusp. -/
theorem placeCongruence_cuspJ :
    Finsupp.mapDomain r (heckeDivBar hα hβ (Finsupp.single (cuspJ L) 1)) =
      heckeFibreGeomLevel (ResidueField A) 1 data hKr (Finsupp.single (r (cuspJ L)) 1) := by
  rw [heckeDivBar_cuspJ L hα hβ hfin hN, Finsupp.mapDomain_single, reduction_cuspJ A r hr,
    heckeFibreGeomLevel_cuspC data hKr]

end Join

/-- **`PlaceCongruence 1`: the Eichler–Shimura congruence on the places of `X₀(1)`.** For every place reduction `r`
from FLT's characteristic-`0` model of `X₀(1)` over `ℚ̄` to the `j`-line over the residue field of a place `A` over a
prime `ℓ` (algebraically closed), and every place `P`, `r_*(T_ℓ P) = Fr_*(r P) + Fr^*(r P)`, given FLT's `T_ℓ` inputs.
On the proof path it is the node `PlaceCongruence` of `SpecialFibreData` at level `1`. -/
theorem placeCongruence_one (ℓ : ℕ) [NeZero ℓ] [Fact ℓ.Prime] (A : ValuationSubring (AlgebraicClosure ℚ))
    [CharP (ResidueField A) ℓ] [IsAlgClosed (ResidueField A)] (data : ModularPolynomialData ℓ)
    (hKr : KroneckerCongruence ℓ data) (hα : HeckeAlphaBarIntegral (AlgebraicClosure ℚ) 1 ℓ)
    (hβ : HeckeBetaBarIntegral (AlgebraicClosure ℚ) 1 ℓ)
    [HasPrincipalDivisors (AlgebraicClosure ℚ)
      (laurentBaseChange (AlgebraicClosure ℚ) (modularFunctionFieldFull (1 * ℓ)))]
    (hfin : FiniteAlong (AlgebraicClosure ℚ) (heckeAlphaBar (AlgebraicClosure ℚ) 1 ℓ))
    (hN : NormFormulaAlong (AlgebraicClosure ℚ) (heckeAlphaBar (AlgebraicClosure ℚ) 1 ℓ) hfin) :
    PlaceCongruence 1 ℓ A data hKr hα hβ := by
  intro r hr P
  rcases placeOfJ_or_pole (AlgebraicClosure ℚ) P with ⟨a, rfl⟩ | hpole
  · by_cases ha : a ∈ A
    · exact placeCongruence_placeOfJ_of_mem A data hKr hα hβ hfin hN r hr ⟨a, ha⟩
    · exact placeCongruence_placeOfJ_of_not_mem A data hKr hα hβ hfin hN r hr a ha
  · obtain rfl := eq_cuspJ _ P hpole
    exact placeCongruence_cuspJ A data hKr hα hβ hfin hN r hr

/-- **Special-fibre data at level `1` from its other fields**: the field `places` is `placeCongruence_one`. On the
proof path it removes `PlaceCongruence` from the open input of `ramanujan_ssGenus_of_specialFibreData` at level `1`. -/
def SpecialFibreData.ofLevelOne {p ℓ : ℕ} [NeZero ℓ] [Fact ℓ.Prime] {A : ValuationSubring (AlgebraicClosure ℚ)}
    [CharP (ResidueField A) ℓ] [IsAlgClosed (ResidueField A)]
    [IsCurveOver (ResidueField A) (modularFunctionFieldC (ResidueField A) 1)]
    (data : ModularPolynomialData ℓ) (hKr : KroneckerCongruence ℓ data)
    (hα : HeckeAlphaBarIntegral (AlgebraicClosure ℚ) 1 ℓ) (hβ : HeckeBetaBarIntegral (AlgebraicClosure ℚ) 1 ℓ)
    [HasPrincipalDivisors (AlgebraicClosure ℚ)
      (laurentBaseChange (AlgebraicClosure ℚ) (modularFunctionFieldFull (1 * ℓ)))]
    (hFI : FundamentalIdentityAlong (AlgebraicClosure ℚ) (heckeBetaBar (AlgebraicClosure ℚ) 1 ℓ) hβ)
    (hfin : FiniteAlong (AlgebraicClosure ℚ) (heckeAlphaBar (AlgebraicClosure ℚ) 1 ℓ))
    (hN : NormFormulaAlong (AlgebraicClosure ℚ) (heckeAlphaBar (AlgebraicClosure ℚ) 1 ℓ) hfin)
    (hIn : LaurentReductionInputs A (residue A) (modularFunctionFieldFull 1)
      (modularFunctionFieldC (ResidueField A) 1))
    (frobenius_comm : ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, A.IsFrobeniusAt σ ℓ → ∀ x : JZero 1,
      laurentReduction A (residue A) (modularFunctionFieldFull 1) (modularFunctionFieldC (ResidueField A) 1)
          (σ • x) =
        frobeniusPushforwardGeomLevelPic0OfIsCurveOver (ResidueField A) 1 data hKr
          (laurentReduction A (residue A) (modularFunctionFieldFull 1) (modularFunctionFieldC (ResidueField A) 1) x))
    (injective_torsion : ∀ x : JZero 1, (∃ n : ℕ, p ^ n • x = 0) →
      laurentReduction A (residue A) (modularFunctionFieldFull 1) (modularFunctionFieldC (ResidueField A) 1) x = 0 →
        x = 0) :
    SpecialFibreData 1 p ℓ A where
  data := data
  hKr := hKr
  hα := hα
  hβ := hβ
  hFI := hFI
  hfin := hfin
  hN := hN
  hIn := hIn
  places := placeCongruence_one ℓ A data hKr hα hβ hfin hN
  frobenius_comm := frobenius_comm
  injective_torsion := injective_torsion

end RH.MixedEichlerShimura
