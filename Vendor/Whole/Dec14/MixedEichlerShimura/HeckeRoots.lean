import Vendor.Whole.Dec14.MixedEichlerShimura.CharZeroModel
import Vendor.FLT.Definitions.Def_ModularCurve_HeckeOperator
import Vendor.FLT.Definitions.Def_ModularCurve_PhiGen
import Vendor.FLT.Theorems.Thm_ModularCurve_ModularPolynomialData_irreducible_map_ratFunc_of_natCast_ne_zero
import Vendor.FLT.Theorems.Thm_ModularCurve_dedekindPsi_prime_pow
import Vendor.FLT.Theorems.Thm_ModularCurve_ModularPolynomialData_evalSymm_of_prime
import Vendor.FLT.Theorems.Thm_ModularCurve_swapBivar_eq_of_evalSymm
import Vendor.FLT.Theorems.Thm_ModularCurve_exists_modularPolynomialData_evalSymm
import Vendor.Whole.Dec14.MixedEichlerShimura.KroneckerRoots

/-!
# FLT's `T_ℓ` of the place `j = a` is the sum of the places `j = b` over the roots of `Φ_ℓ(a, Y)`

On the characteristic-`0` `j`-line `F = laurentBaseChange L (modularFunctionFieldFull 1)` over an algebraically closed
`L` of characteristic `0`, with `F' = laurentBaseChange L (modularFunctionFieldFull ℓ)`, `α : F → F'` the inclusion and
`β : F → F'` the map `q ↦ q^ℓ`, FLT's `T_ℓ` is `heckeDivBar = α_* ∘ β^*`.
1. `β^*(div f) = div(β f)` and `T_ℓ(div f) = div(Norm(β f))` (FLT's norm formula `NormFormulaAlong`).
2. `Norm(β(j − a)) = (−1)^(ℓ+1) Φ_ℓ(j, a)`: `F' = F(j(q^ℓ))` and `Φ_ℓ(j, Y)` is the minimal polynomial of `j(q^ℓ)`
   (FLT's `irreducible_map_ratFunc_of_natCast_ne_zero`, `ModularPolynomialData.eval_eq_zero`).
3. The places of `F` are the places `j = b` and the poles of `j`; at `j = b` a polynomial in `j` has order its root
   multiplicity at `b`.
4. `T_ℓ` keeps poles of `j` over poles and places `j = b` over places `j = b'` (`Φ_ℓ` is monic in `Y` and symmetric,
   FLT's `evalSymm_of_prime`).
5. `T_ℓ(j = a) = Σ (j = b)` over the roots `b` of `Φ_ℓ(a, Y)`, with multiplicity (`heckeDivBar_placeOfJ`).

On the proof path it is the characteristic-`0` side of `PlaceCongruence 1` at the places `j = a`: reduced with
`reduction_placeOfJ` and `roots_kroneckerFibre_residue`, the roots become `ā^ℓ` once and `ā^{1/ℓ}` `ℓ` times, which is
`heckeFibreGeomLevel_charLGeomPlaceOfPoint`.
-/

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 400000

noncomputable section

namespace RH.MixedEichlerShimura

open ModularCurve AlgebraicCurve Polynomial IsDedekindDomain

/-! ## Pulling back a principal divisor -/

section Pullback

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F'] [HasPrincipalDivisors K F']

/-- If `D` is the divisor of `f`, its pullback along `φ` is the divisor of `φ f`. -/
theorem pullbackAlong_div (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) (f : F) (D : Divisor K F)
    (hD : ∀ v, D v = v.ord f) (w : Place K F') :
    Divisor.pullbackAlong φ hφ D w = w.ord (φ f) := by
  rw [Divisor.pullbackAlong_apply, hD, Place.ord_restrictAlong]

end Pullback

/-! ## `T_ℓ` of a principal divisor -/

section HeckeDiv

variable {L : Type*} [Field L] [Algebra ℚ L] {N ℓ : ℕ} [NeZero N] [NeZero ℓ]

/-- FLT's `T_ℓ` sends the divisor of `f` to the divisor of the norm of `β f` along `α`. -/
theorem heckeDivBar_div (hα : HeckeAlphaBarIntegral L N ℓ) (hβ : HeckeBetaBarIntegral L N ℓ)
    [HasPrincipalDivisors L (laurentBaseChange L (modularFunctionFieldFull (N * ℓ)))]
    (hfin : FiniteAlong L (heckeAlphaBar L N ℓ)) (hN : NormFormulaAlong L (heckeAlphaBar L N ℓ) hfin)
    (f : laurentBaseChange L (modularFunctionFieldFull N)) (hf : f ≠ 0)
    (D : Divisor L (laurentBaseChange L (modularFunctionFieldFull N))) (hD : ∀ v, D v = v.ord f)
    (v : Place L (laurentBaseChange L (modularFunctionFieldFull N))) :
    heckeDivBar hα hβ D v =
      (letI := algebraAlong (heckeAlphaBar L N ℓ); v.ord (Algebra.norm _ (heckeBetaBar L N ℓ f))) := by
  letI := algebraAlong (heckeAlphaBar L N ℓ)
  haveI := isScalarTower_along (heckeAlphaBar L N ℓ)
  haveI : Module.Finite _ _ := hfin
  have hβf : heckeBetaBar L N ℓ f ≠ 0 := (map_ne_zero_iff _ (heckeBetaBar L N ℓ).toRingHom.injective).2 hf
  exact hN (heckeBetaBar L N ℓ f) hβf _ (pullbackAlong_div (heckeBetaBar L N ℓ) hβ f D hD) v

end HeckeDiv

/-! ## On `K(X)`: every place where `X` is integral is a place `X = b` -/

section RatFuncPlacesClassify

variable {K : Type*} [Field K]

/-- A nonzero constant has valuation `1` in a valuation ring containing `K`. -/
theorem valuation_algebraMap_eq_one (V : ValuationSubring (RatFunc K)) (hK : ∀ a : K, algebraMap K (RatFunc K) a ∈ V)
    {c : K} (hc : c ≠ 0) : V.valuation (algebraMap K (RatFunc K) c) = 1 := by
  have hu : IsUnit (⟨_, hK c⟩ : V) :=
    IsUnit.of_mul_eq_one (a := (⟨_, hK c⟩ : V)) ⟨_, hK c⁻¹⟩ (by
      ext
      simp only [MulMemClass.mk_mul_mk, OneMemClass.coe_one]
      rw [← map_mul, mul_inv_cancel₀ hc, map_one])
  exact (V.valuation_eq_one_iff ⟨_, hK c⟩).1 hu

/-- Over an algebraically closed `K`, a place of `K(X)` whose valuation ring contains `X` is a
place `X = b`. -/
theorem exists_placeOfPoint_of_X_mem [IsAlgClosed K] (v : Place K (RatFunc K))
    (hX : (RatFunc.X : RatFunc K) ∈ v.toValuationSubring) :
    ∃ b : K, v = RationalFunctionField.placeOfPoint K b := by
  set V := v.toValuationSubring with hVdef
  have hK : ∀ a : K, algebraMap K (RatFunc K) a ∈ V := v.algebraMap_mem'
  have hex : ∃ g : K[X], g ≠ 0 ∧ V.valuation (algebraMap K[X] (RatFunc K) g) < 1 := by
    by_contra hno
    push Not at hno
    apply v.ne_top'
    rw [eq_top_iff]
    intro x _
    rw [← RatFunc.num_div_denom x, div_eq_mul_inv]
    refine mul_mem (polynomial_mem V hK hX _) ?_
    rw [← V.valuation_le_one_iff, map_inv₀]
    have h1 := hno x.denom x.denom_ne_zero
    have h2 := V.valuation_le_one ⟨_, polynomial_mem V hK hX x.denom⟩
    have h3 : V.valuation (algebraMap K[X] (RatFunc K) x.denom) = 1 := le_antisymm h2 h1
    rw [h3, inv_one]
  obtain ⟨g, hg0, hg⟩ := hex
  have hsplit := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := g))
  have hlc : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hg0
  rw [← hsplit, map_mul, map_mul, RatFunc.algebraMap_C, show RatFunc.C g.leadingCoeff =
      algebraMap K (RatFunc K) g.leadingCoeff from rfl, valuation_algebraMap_eq_one V hK hlc, one_mul,
    map_multiset_prod, map_multiset_prod, Multiset.map_map, Multiset.map_map] at hg
  obtain ⟨b, -, hb⟩ : ∃ b ∈ g.roots, V.valuation (algebraMap K[X] (RatFunc K) (X - C b)) < 1 := by
    by_contra hno
    push Not at hno
    have : (g.roots.map (((⇑V.valuation) ∘ ⇑(algebraMap K[X] (RatFunc K))) ∘ fun a => X - C a)).prod = 1 := by
      apply Multiset.prod_eq_one
      intro x hx
      obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hx
      exact le_antisymm (V.valuation_le_one ⟨_, polynomial_mem V hK hX _⟩) (hno b hb)
    rw [this] at hg
    exact lt_irrefl _ hg
  refine ⟨b, eq_placeOfPoint v b hX ?_⟩
  rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C] at hb
  exact hb

/-- `X − a` is not a unit at the place `X = a`. -/
theorem inv_X_sub_not_mem_placeOfPoint (a : K) :
    (RatFunc.X - algebraMap K (RatFunc K) a)⁻¹ ∉ (RationalFunctionField.placeOfPoint K a).toValuationSubring := by
  set w := RationalFunctionField.heightOneSpectrumOfIrreducible K (irreducible_X_sub_C a) with hwdef
  have hx : RatFunc.X - algebraMap K (RatFunc K) a = algebraMap K[X] (RatFunc K) (X - C a) := by
    rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    rfl
  have hlt : w.valuation (RatFunc K) (RatFunc.X - algebraMap K (RatFunc K) a) < 1 := by
    rw [hx, HeightOneSpectrum.valuation_lt_one_iff_dvd, hwdef,
      RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal]
  have hpos : 0 < w.valuation (RatFunc K) (RatFunc.X - algebraMap K (RatFunc K) a) := by
    rw [hx]
    exact zero_lt_iff.2 ((Valuation.ne_zero_iff _).2
      ((map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).2 (X_sub_C_ne_zero a)))
  rw [RationalFunctionField.placeOfPoint_eq_ofHeightOneSpectrum, Place.ofHeightOneSpectrum_toValuationSubring,
    Valuation.mem_valuationSubring_iff, map_inv₀, not_le, one_lt_inv₀ hpos]
  exact hlt

/-- In `ℤᵐ⁰`, a value below `1` is at most `exp (-1)`. -/
theorem le_exp_neg_one_of_lt_one {a : WithZero (Multiplicative ℤ)} (ha : a < 1) : a ≤ WithZero.exp (-1) := by
  rcases eq_or_ne a 0 with rfl | h0
  · exact zero_le
  · rw [← WithZero.exp_log h0] at ha ⊢
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at ha
    exact WithZero.exp_le_exp.2 (by omega)

/-- The valuation of `X − b` at the place `X = b` is `exp (-1)`. -/
theorem valuation_X_sub_placeOfPoint (b : K) :
    (RationalFunctionField.heightOneSpectrumOfIrreducible K (irreducible_X_sub_C b)).valuation (RatFunc K)
      (RatFunc.X - algebraMap K (RatFunc K) b) = WithZero.exp (-1) := by
  have hx : RatFunc.X - algebraMap K (RatFunc K) b = algebraMap K[X] (RatFunc K) (X - C b) := by
    rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    rfl
  rw [hx, HeightOneSpectrum.valuation_of_algebraMap]
  exact HeightOneSpectrum.intValuation_singleton _ (X_sub_C_ne_zero b)
    (RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal K _)

/-- **`X − b` has order `1` at the place `X = b`**: it is a uniformizer there. -/
theorem ord_X_sub_placeOfPoint (b : K) :
    (RationalFunctionField.placeOfPoint K b).ord (RatFunc.X - algebraMap K (RatFunc K) b) = 1 := by
  set P := RationalFunctionField.placeOfPoint K b with hPdef
  set w := RationalFunctionField.heightOneSpectrumOfIrreducible K (irreducible_X_sub_C b) with hwdef
  have hV : ∀ x, x ∈ P.toValuationSubring ↔ w.valuation (RatFunc K) x ≤ 1 := by
    intro x
    rw [hPdef, RationalFunctionField.placeOfPoint_eq_ofHeightOneSpectrum, Place.ofHeightOneSpectrum_toValuationSubring,
      Valuation.mem_valuationSubring_iff]
  have hval := valuation_X_sub_placeOfPoint (K := K) b
  have hπmem : RatFunc.X - algebraMap K (RatFunc K) b ∈ P.toValuationSubring := by
    rw [hV, hval]
    exact WithZero.exp_le_exp.2 (by norm_num)
  have hπ0 : RatFunc.X - algebraMap K (RatFunc K) b ≠ 0 := by
    intro h
    rw [h, map_zero] at hval
    exact WithZero.exp_ne_zero hval.symm
  set π : P.toValuationSubring := ⟨_, hπmem⟩ with hπdef
  have hunit : ∀ x : P.toValuationSubring, (x : RatFunc K) ≠ 0 → (¬ IsUnit x ↔ (x : RatFunc K)⁻¹ ∉ P.toValuationSubring) := by
    intro x hx0
    constructor
    · intro hnu hinv
      exact hnu (IsUnit.of_mul_eq_one (a := x) ⟨_, hinv⟩ (Subtype.ext (by simp [hx0])))
    · rintro hinv ⟨u, rfl⟩
      apply hinv
      have h := ((u⁻¹ : (P.toValuationSubring)ˣ) : P.toValuationSubring).2
      have e : (((u⁻¹ : (P.toValuationSubring)ˣ) : P.toValuationSubring) : RatFunc K) =
          ((u : P.toValuationSubring) : RatFunc K)⁻¹ :=
        map_units_inv ((P.toValuationSubring.subtype : P.toValuationSubring →+* RatFunc K) :
          P.toValuationSubring →* RatFunc K) u
      rwa [e] at h
  have hirr : Irreducible π := by
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer]
    apply le_antisymm
    · intro x hx
      rcases eq_or_ne (x : RatFunc K) 0 with hx0 | hx0
      · have : x = 0 := Subtype.ext hx0
        rw [this]
        exact zero_mem _
      have hinv : (x : RatFunc K)⁻¹ ∉ P.toValuationSubring :=
        (hunit x hx0).1 ((IsLocalRing.mem_maximalIdeal x).1 hx)
      rw [hV, map_inv₀, not_le, one_lt_inv₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx0))] at hinv
      have hle := le_exp_neg_one_of_lt_one hinv
      have hq : (x : RatFunc K) / (π : RatFunc K) ∈ P.toValuationSubring := by
        rw [hV, map_div₀, hπdef]
        show w.valuation (RatFunc K) x / w.valuation (RatFunc K) (RatFunc.X - algebraMap K (RatFunc K) b) ≤ 1
        rw [hval, div_le_one₀ (WithZero.exp_pos)]
        exact hle
      rw [Ideal.mem_span_singleton']
      refine ⟨⟨_, hq⟩, Subtype.ext ?_⟩
      show (x : RatFunc K) / (π : RatFunc K) * (π : RatFunc K) = x
      rw [div_mul_cancel₀ _ hπ0]
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, IsLocalRing.mem_maximalIdeal]
      refine (hunit π hπ0).2 ?_
      rw [hV, map_inv₀, show (π : RatFunc K) = RatFunc.X - algebraMap K (RatFunc K) b from rfl, hval, not_le]
      rw [← WithZero.exp_neg, neg_neg, ← WithZero.exp_zero, WithZero.exp_lt_exp]
      norm_num
  exact Place.ord_coe_irreducible P hirr

/-- At the place `X = b`, a nonzero polynomial has order its root multiplicity at `b`. -/
theorem ord_placeOfPoint_algebraMap (g : K[X]) (hg : g ≠ 0) (b : K) :
    (RationalFunctionField.placeOfPoint K b).ord (algebraMap K[X] (RatFunc K) g) = g.rootMultiplicity b := by
  set m := g.rootMultiplicity b
  set h := g /ₘ (X - C b) ^ m with hhdef
  have hgh : (X - C b) ^ m * h = g := pow_mul_divByMonic_rootMultiplicity_eq g b
  have hh : h.eval b ≠ 0 := eval_divByMonic_pow_rootMultiplicity_ne_zero b hg
  have hh0 : h ≠ 0 := fun h0 => hh (by rw [h0, eval_zero])
  have hinj := IsFractionRing.injective K[X] (RatFunc K)
  have hx : algebraMap K[X] (RatFunc K) (X - C b) = RatFunc.X - algebraMap K (RatFunc K) b := by
    rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    rfl
  have hπ0 : RatFunc.X - algebraMap K (RatFunc K) b ≠ 0 := by
    rw [← hx]
    exact (map_ne_zero_iff _ hinj).2 (X_sub_C_ne_zero b)
  have hord_h : (RationalFunctionField.placeOfPoint K b).ord (algebraMap K[X] (RatFunc K) h) = 0 := by
    rw [RationalFunctionField.placeOfPoint_eq_ofHeightOneSpectrum]
    by_contra hne
    have hmem := (Place.ord_ofHeightOneSpectrum_ne_zero_iff (K := K) (F := RatFunc K) _ hh0).1 hne
    rw [RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal, Ideal.mem_span_singleton,
      dvd_iff_isRoot] at hmem
    exact hh hmem
  rw [← hgh, map_mul, map_pow, hx, Place.ord_mul _ (pow_ne_zero _ hπ0) ((map_ne_zero_iff _ hinj).2 hh0), hord_h,
    add_zero, ← zpow_natCast, Place.ord_zpow, ord_X_sub_placeOfPoint, mul_one]

end RatFuncPlacesClassify

/-! ## The norm of `y − c` from the minimal polynomial of a generator -/

section NormOfGenerator

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- If `y` generates `E` over `F` and is a root of the monic irreducible `μ`, then `Norm(y − c) = (−1)^deg μ · μ(c)`. -/
theorem norm_sub_algebraMap_of_adjoin_eq_top (y : E) (μ : F[X]) (hirr : Irreducible μ) (hmon : μ.Monic)
    (hroot : aeval y μ = 0) (hgen : IntermediateField.adjoin F {y} = ⊤) (c : F) :
    Algebra.norm F (y - algebraMap F E c) = (-1) ^ μ.natDegree * μ.eval c := by
  have hmin : μ = minpoly F y := minpoly.eq_of_irreducible_of_monic hirr hroot hmon
  have hy : IsIntegral F y := ⟨μ, hmon, by rwa [aeval_def] at hroot⟩
  have hx : IsIntegral F (y - algebraMap F E c) := hy.sub isIntegral_algebraMap
  have hgen' : IntermediateField.adjoin F {y - algebraMap F E c} = ⊤ := by
    rw [eq_top_iff, ← hgen, IntermediateField.adjoin_simple_le_iff]
    have h := add_mem (IntermediateField.mem_adjoin_simple_self F (y - algebraMap F E c))
      (IntermediateField.algebraMap_mem (IntermediateField.adjoin F {y - algebraMap F E c}) c)
    rwa [sub_add_cancel] at h
  have htop : Algebra.adjoin F {y - algebraMap F E c} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hx.isAlgebraic, hgen',
      IntermediateField.top_toSubalgebra]
  have h := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (PowerBasis.ofAdjoinEqTop hx htop)
  rw [PowerBasis.ofAdjoinEqTop_gen, PowerBasis.ofAdjoinEqTop_dim, minpoly.sub_algebraMap, ← hmin] at h
  rw [h, natDegree_comp, natDegree_X_add_C, mul_one, coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_C,
    zero_add]

end NormOfGenerator

/-- `ψ(p) = p + 1` for a prime `p`. -/
theorem dedekindPsi_of_prime {p : ℕ} (hp : p.Prime) : dedekindPsi p = p + 1 := by
  have h := dedekindPsi_prime_pow p 1 hp one_ne_zero
  rwa [pow_one, Nat.sub_self, pow_zero] at h

/-- Two ring maps out of `ℤ[X]` agreeing on `X` are equal. -/
theorem ringHom_ext_intPoly {S : Type*} [Ring S] {f g : ℤ[X] →+* S} (h : f X = g X) : f = g :=
  Polynomial.ringHom_ext (fun a => RingHom.congr_fun (RingHom.ext_int (f.comp C) (g.comp C)) a) h

/-- If `Φ` is monic in `Y`, `x` lies in a valuation ring and `Φ(x, y) = 0`, then `y` lies in it too (valuation rings are
integrally closed). -/
theorem mem_of_eval₂_eq_zero {E : Type*} [Field E] (u : ValuationSubring E) {Φ : ℤ[X][X]} (hmon : Φ.Monic)
    {x y : E} (hx : x ∈ u) (h : Φ.eval₂ (eval₂RingHom (Int.castRingHom E) x) y = 0) : y ∈ u := by
  apply mem_of_isIntegral u
  refine ⟨Φ.map (eval₂RingHom (Int.castRingHom u) ⟨x, hx⟩), hmon.map _, ?_⟩
  have hc : (algebraMap u E).comp (eval₂RingHom (Int.castRingHom u) ⟨x, hx⟩) =
      eval₂RingHom (Int.castRingHom E) x := by
    apply ringHom_ext_intPoly
    rw [RingHom.comp_apply, coe_eval₂RingHom, coe_eval₂RingHom, eval₂_X, eval₂_X]
    rfl
  rw [eval₂_map, hc]
  exact h

/-- `(−1)^n` has order `0`, so it does not change the order of `g`. -/
theorem ord_neg_one_pow_mul {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F) (n : ℕ) {g : F}
    (hg : g ≠ 0) : v.ord ((-1) ^ n * g) = v.ord g := by
  have h1 : v.ord (-1 : F) = 0 := by
    have h := Place.ord_mul v (neg_ne_zero.2 (one_ne_zero (α := F))) (neg_ne_zero.2 (one_ne_zero (α := F)))
    rw [neg_one_mul, neg_neg, Place.ord_one] at h
    omega
  rw [Place.ord_mul v (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hg, ← zpow_natCast, Place.ord_zpow, h1, mul_zero,
    zero_add]

/-! ## Support of a correspondence on a single place -/

section CorrespondenceSupport

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F'] [HasPrincipalDivisors K F']

/-- Membership in the restriction of a place along `φ` is membership of the image under `φ`. -/
theorem mem_restrictAlong_iff (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) (u : Place K F') (x : F) :
    x ∈ (u.restrictAlong φ hφ).toValuationSubring ↔ φ x ∈ u.toValuationSubring := Iff.rfl

/-- If no place of `F'` lies over `w` along `φ` and over `v` along `ψ`, the correspondence `ψ_* φ^*` sends every multiple
of `w` to a divisor vanishing at `v`. -/
theorem correspondence_single_apply_eq_zero (φ ψ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral)
    (hψ : ψ.toRingHom.IsIntegral) (w v : Place K F) (n : ℤ)
    (h : ∀ u : Place K F', u.restrictAlong φ hφ = w → u.restrictAlong ψ hψ ≠ v) :
    Divisor.correspondence φ ψ hφ hψ (Finsupp.single w n) v = 0 := by
  classical
  rw [Divisor.correspondence_apply, Divisor.pullbackAlong_single, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun u hu => ?_
  rw [Divisor.pushforwardAlong_single, Finsupp.single_apply, if_neg (h u (Place.mem_fiberAlong.1 hu))]

/-- If `t` is not integral at `w`, is integral at `v`, and `ψ t` integral forces `φ t` integral at every place of `F'`,
the correspondence `ψ_* φ^*` sends every multiple of `w` to a divisor vanishing at `v`. -/
theorem correspondence_single_apply_eq_zero_of_not_mem (φ ψ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral)
    (hψ : ψ.toRingHom.IsIntegral) (w v : Place K F) (n : ℤ) (t : F) (hw : t ∉ w.toValuationSubring)
    (hv : t ∈ v.toValuationSubring)
    (h : ∀ u : Place K F', ψ t ∈ u.toValuationSubring → φ t ∈ u.toValuationSubring) :
    Divisor.correspondence φ ψ hφ hψ (Finsupp.single w n) v = 0 := by
  refine correspondence_single_apply_eq_zero φ ψ hφ hψ w v n fun u huw huv => hw ?_
  rw [← huv] at hv
  rw [← huw]
  exact h u hv

/-- If `t` is integral at `w`, not integral at `v`, and `φ t` integral forces `ψ t` integral at every place of `F'`,
the correspondence `ψ_* φ^*` sends every multiple of `w` to a divisor vanishing at `v`. -/
theorem correspondence_single_apply_eq_zero_of_mem (φ ψ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral)
    (hψ : ψ.toRingHom.IsIntegral) (w v : Place K F) (n : ℤ) (t : F) (hw : t ∈ w.toValuationSubring)
    (hv : t ∉ v.toValuationSubring)
    (h : ∀ u : Place K F', φ t ∈ u.toValuationSubring → ψ t ∈ u.toValuationSubring) :
    Divisor.correspondence φ ψ hφ hψ (Finsupp.single w n) v = 0 := by
  refine correspondence_single_apply_eq_zero φ ψ hφ hψ w v n fun u huw huv => hv ?_
  rw [← huw] at hw
  rw [← huv]
  exact h u hw

end CorrespondenceSupport

/-! ## The `j`-line at level `1` -/

section LevelOne

variable (L : Type*) [Field L] [Algebra ℚ L] [IsAlgClosed L] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero ℓ]
  (data : ModularPolynomialData ℓ)

/-- `Φ_ℓ(X, a)`: the modular polynomial with its second variable set to `a`, a polynomial in `X` over `L`. -/
def phiAt (a : L) : L[X] := (data.Φ.map (mapRingHom (Int.castRingHom L))).eval (C a)

/-- `Φ_ℓ(a, Y)`: the modular polynomial with its first variable set to `a`, a polynomial in `Y` over `L`. -/
def phiFibre (a : L) : L[X] := data.Φ.map (eval₂RingHom (Int.castRingHom L) a)

/-- `Φ_ℓ(j, Y)`: the modular polynomial over the characteristic-`0` `j`-line, a polynomial in `Y`. -/
def phiJ : (laurentBaseChange L (modularFunctionFieldFull 1))[X] :=
  data.Φ.map (eval₂RingHom (Int.castRingHom _) (jBar L))

theorem phiJ_monic : (phiJ L data).Monic := data.monic.map _

theorem natDegree_phiJ : (phiJ L data).natDegree = ℓ + 1 := by
  rw [phiJ, data.monic.natDegree_map, data.natDegree_eq, dedekindPsi_of_prime Fact.out]

/-- The `j`-line as `L(X)`, with `X ↦ j`. -/
def jLineRatFunc : RatFunc L ≃ₐ[L] laurentBaseChange L (modularFunctionFieldFull 1) :=
  (ratFuncEquivCharLOneC L).trans (jLineEquiv L).symm

theorem jLineRatFunc_X : jLineRatFunc L RatFunc.X = jBar L := by
  rw [jLineRatFunc, AlgEquiv.trans_apply, ratFuncEquivCharLOneC_X, ← jLineEquiv_jBar, AlgEquiv.symm_apply_apply]

/-- `Φ_ℓ(j, Y)` is irreducible over the `j`-line (FLT's `irreducible_map_ratFunc_of_natCast_ne_zero`, moved along
`L(X) ≅ L(j)`). -/
theorem phiJ_irreducible : Irreducible (phiJ L data) := by
  haveI := algebraRat.charZero L
  have hFLT := ModularPolynomialData.irreducible_map_ratFunc_of_natCast_ne_zero L ℓ data
    (Nat.cast_ne_zero.2 (NeZero.ne ℓ))
  have hmap : phiJ L data = ((data.Φ.map (mapRingHom (Int.castRingHom L))).map
      (algebraMap L[X] (RatFunc L))).map ((jLineRatFunc L).toRingEquiv : RatFunc L →+* _) := by
    rw [Polynomial.map_map, Polynomial.map_map, phiJ]
    congr 1
    apply ringHom_ext_intPoly
    simp [jLineRatFunc_X]
  rw [hmap]
  exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv (jLineRatFunc L).toRingEquiv)).2 hFLT

/-- `Φ_ℓ(j, j(q^ℓ)) = 0`: `β j` is a root of `Φ_ℓ(j, Y)` over `α` (FLT's `ModularPolynomialData.eval_eq_zero`). -/
theorem eval₂_betaJ_phiJ :
    (phiJ L data).eval₂ (heckeAlphaBar L 1 ℓ : _ →+* _) (heckeBetaBar L 1 ℓ (jBar L)) = 0 := by
  set E := laurentBaseChange L (modularFunctionFieldFull (1 * ℓ))
  have h1 : (E.val : E →+* LaurentSeries L).comp ((heckeAlphaBar L 1 ℓ : _ →+* E).comp
      (eval₂RingHom (Int.castRingHom _) (jBar L))) = (coeffEmb L).comp evalAtJ := by
    apply ringHom_ext_intPoly
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, coe_eval₂RingHom, eval₂_X, evalAtJ_X]
    show ((heckeAlphaBar L 1 ℓ (jBar L)) : LaurentSeries L) = coeffEmb L jq
    rw [coe_heckeAlphaBar]
  have h2 : (E.val : E →+* LaurentSeries L) (heckeBetaBar L 1 ℓ (jBar L)) = coeffEmb L (jqN ℓ) := by
    show qExpand L ℓ (coeffEmb L jq) = coeffEmb L (qExpand ℚ ℓ jq)
    rw [coeffEmb, coeffMap_qExpand]
  have h := congrArg (coeffEmb L) data.eval_eq_zero
  rw [hom_eval₂, map_zero, ← h1, ← h2, ← hom_eval₂] at h
  rw [phiJ, eval₂_map]
  exact (E.val : E →+* LaurentSeries L).injective (h.trans (map_zero _).symm)

/-- `E = F(β j)`: the level-`ℓ` field is generated over the `j`-line by `j(q^ℓ)`. -/
theorem adjoin_betaJ_eq_top :
    (letI := algebraAlong (heckeAlphaBar L 1 ℓ);
      IntermediateField.adjoin (laurentBaseChange L (modularFunctionFieldFull 1))
        {heckeBetaBar L 1 ℓ (jBar L)}) = ⊤ := by
  letI := algebraAlong (heckeAlphaBar L 1 ℓ)
  haveI := isScalarTower_along (heckeAlphaBar L 1 ℓ)
  set K' := IntermediateField.adjoin (laurentBaseChange L (modularFunctionFieldFull 1))
    {heckeBetaBar L 1 ℓ (jBar L)} with hK'
  have hEq := laurentBaseChange_modularFunctionFieldFull L (1 * ℓ)
  have hmem : ∀ {x : LaurentSeries L}, x ∈ IntermediateField.adjoin L (divisorExpansionsC L (1 * ℓ)) →
      x ∈ laurentBaseChange L (modularFunctionFieldFull (1 * ℓ)) := fun hx => by rw [hEq]; exact hx
  have key : ∀ x (hx : x ∈ IntermediateField.adjoin L (divisorExpansionsC L (1 * ℓ))),
      (⟨x, hmem hx⟩ : laurentBaseChange L (modularFunctionFieldFull (1 * ℓ))) ∈ K' := by
    intro x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨d, hd0, hd, rfl⟩ := hx
      rw [one_mul] at hd
      rcases (Fact.out : ℓ.Prime).eq_one_or_self_of_dvd d hd with h1 | hℓ
      · subst h1
        convert K'.algebraMap_mem (jBar L) using 1
        apply Subtype.ext
        show qExpand L 1 (jqModC L) = ((heckeAlphaBar L 1 ℓ (jBar L)) : LaurentSeries L)
        rw [coe_heckeAlphaBar, qExpand_one_apply]
        show jqModC L = coeffEmb L jq
        rw [coeffEmb, ← jqModC_rat, coeffMap_jqModC]
      · subst hℓ
        have hy := IntermediateField.mem_adjoin_simple_self (laurentBaseChange L (modularFunctionFieldFull 1))
          (heckeBetaBar L 1 d (jBar L))
        rw [hK']
        convert hy using 1
        apply Subtype.ext
        show qExpand L d (jqModC L) = qExpand L d (coeffEmb L jq)
        rw [coeffEmb, ← jqModC_rat, coeffMap_jqModC]
    | algebraMap r =>
      convert K'.algebraMap_mem (algebraMap L (laurentBaseChange L (modularFunctionFieldFull 1)) r) using 1
      apply Subtype.ext
      rw [← IsScalarTower.algebraMap_apply]
      rfl
    | add x y hx' hy' hx hy =>
      have e : (⟨x + y, hmem (add_mem hx' hy')⟩ : laurentBaseChange L (modularFunctionFieldFull (1 * ℓ))) =
          ⟨x, hmem hx'⟩ + ⟨y, hmem hy'⟩ := Subtype.ext (by rw [IntermediateField.coe_add])
      rw [e]
      exact K'.add_mem hx hy
    | inv x hx' hx =>
      have e : (⟨x⁻¹, hmem (inv_mem hx')⟩ : laurentBaseChange L (modularFunctionFieldFull (1 * ℓ))) =
          (⟨x, hmem hx'⟩)⁻¹ := Subtype.ext (by rw [IntermediateField.coe_inv])
      rw [e]
      exact K'.inv_mem hx
    | mul x y hx' hy' hx hy =>
      have e : (⟨x * y, hmem (mul_mem hx' hy')⟩ : laurentBaseChange L (modularFunctionFieldFull (1 * ℓ))) =
          ⟨x, hmem hx'⟩ * ⟨y, hmem hy'⟩ := Subtype.ext (by rw [IntermediateField.coe_mul])
      rw [e]
      exact K'.mul_mem hx hy
  rw [eq_top_iff]
  rintro ⟨z, hz⟩ -
  have hz' : z ∈ IntermediateField.adjoin L (divisorExpansionsC L (1 * ℓ)) := by
    have h := hz
    rw [hEq] at h
    exact h
  exact key z hz'

/-- `Φ_ℓ(j, Y)` at `Y = a` is `Φ_ℓ(X, a)` evaluated at `X = j`. -/
theorem eval_phiJ_algebraMap (a : L) :
    (phiJ L data).eval (algebraMap L _ a) = aeval (jBar L) (phiAt L data a) := by
  have hψ : ((aeval (jBar L) : L[X] →ₐ[L] _) : L[X] →+* _).comp (mapRingHom (Int.castRingHom L)) =
      eval₂RingHom (Int.castRingHom _) (jBar L) := ringHom_ext_intPoly (by simp)
  have hQ : ∀ Q : L[X][X], aeval (jBar L) (Q.eval (C a)) =
      Q.eval₂ ((aeval (jBar L) : L[X] →ₐ[L] _) : L[X] →+* _) (algebraMap L _ a) := by
    intro Q
    rw [eval, ← RingHom.coe_coe (aeval (jBar L)), hom_eval₂, RingHom.comp_id, RingHom.coe_coe, aeval_C]
  rw [phiJ, eval_map, phiAt, hQ, eval₂_map, hψ]

/-- **`Norm(β(j − a)) = (−1)^(ℓ+1) Φ_ℓ(j, a)`.** The norm along `α` of `β(j − a)` is `(−1)^(ℓ+1) Φ_ℓ(j, a)`. -/
theorem norm_beta_jBar_sub (a : L) :
    (letI := algebraAlong (heckeAlphaBar L 1 ℓ);
      Algebra.norm _ (heckeBetaBar L 1 ℓ (jBar L - algebraMap L _ a))) =
      (-1) ^ (ℓ + 1) * aeval (jBar L) (phiAt L data a) := by
  letI := algebraAlong (heckeAlphaBar L 1 ℓ)
  haveI := isScalarTower_along (heckeAlphaBar L 1 ℓ)
  have hβ : heckeBetaBar L 1 ℓ (jBar L - algebraMap L _ a) = heckeBetaBar L 1 ℓ (jBar L) -
      algebraMap _ _ (algebraMap L (laurentBaseChange L (modularFunctionFieldFull 1)) a) := by
    rw [map_sub, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
  rw [hβ, norm_sub_algebraMap_of_adjoin_eq_top _ _ (phiJ_irreducible L data) (phiJ_monic L data)
    (by rw [aeval_def]; exact eval₂_betaJ_phiJ L data) (adjoin_betaJ_eq_top L), natDegree_phiJ, eval_phiJ_algebraMap]

/-- `Φ_ℓ(a, Y)` is monic in `Y`. -/
theorem phiFibre_monic (a : L) : (phiFibre L data a).Monic := data.monic.map _

/-- **`Φ_ℓ(X, a) = Φ_ℓ(a, X)`**, by the symmetry of `Φ_ℓ` at a prime (FLT's `evalSymm_of_prime`,
`swapBivar_eq_of_evalSymm`). -/
theorem phiAt_eq_phiFibre (a : L) : phiAt L data a = phiFibre L data a := by
  have hsw := swapBivar_eq_of_evalSymm (ModularPolynomialData.evalSymm_of_prime ℓ data)
  have hhom : (evalRingHom (C a)).comp (mapRingHom (mapRingHom (Int.castRingHom L))) =
      (mapRingHom (eval₂RingHom (Int.castRingHom L) a)).comp swapBivar := by
    apply Polynomial.ringHom_ext'
    · apply ringHom_ext_intPoly
      simp [swapBivar_C_X]
    · simp [swapBivar_X]
  have h := RingHom.congr_fun hhom data.Φ
  simp only [RingHom.comp_apply, coe_evalRingHom, coe_mapRingHom, hsw] at h
  exact h

/-- A polynomial in `j` is the image of the same polynomial in `X` under `L(X) ≅ L(j)`. -/
theorem aeval_jBar_eq (g : L[X]) : aeval (jBar L) g = jLineRatFunc L (algebraMap L[X] (RatFunc L) g) := by
  rw [← jLineRatFunc_X, aeval_algHom_apply, ← RatFunc.algebraMap_X, aeval_algebraMap_apply, aeval_X_left_apply]

/-- `j` is transcendental over `L`: a nonzero polynomial in `j` is nonzero. -/
theorem aeval_jBar_ne_zero {g : L[X]} (hg : g ≠ 0) : aeval (jBar L) g ≠ 0 := by
  rw [aeval_jBar_eq, map_ne_zero_iff _ (jLineRatFunc L).injective,
    map_ne_zero_iff _ (IsFractionRing.injective L[X] (RatFunc L))]
  exact hg

/-- The places `j = a` are distinct for distinct `a`. -/
theorem placeOfJ_injective : Function.Injective (placeOfJ L) := fun _ _ h =>
  charLGeomPlaceOfPoint_injective L
    ((Place.congrEquiv (jLineEquiv L).toRingEquiv (fun c => (jLineEquiv L).commutes c)).symm.injective h)

/-- `j` is integral at the place `j = b`. -/
theorem jBar_mem_placeOfJ (b : L) : jBar L ∈ (placeOfJ L b).toValuationSubring := by
  have hmem : ∀ y, y ∈ (placeOfJ L b).toValuationSubring ↔
      jLineEquiv L y ∈ (charLGeomPlaceOfPoint L b).toValuationSubring := by
    intro y
    simp [placeOfJ, Place.congrEquiv_symm_apply, Place.congrRingEquiv_toValuationSubring]
  rw [hmem, jLineEquiv_jBar]
  exact jElt_mem_charLGeomPlaceOfPoint L b

open Classical in
/-- The sum of the places `j = b'` over a multiset has multiplicity at `j = b` the count of `b`. -/
theorem sum_placeOfJ_apply (s : Multiset L) (b : L) :
    (s.map fun b' => Finsupp.single (placeOfJ L b') (1 : ℤ)).sum (placeOfJ L b) = s.count b := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b' s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Finsupp.add_apply, ih, Multiset.count_cons, Finsupp.single_apply]
    by_cases h : b = b'
    · subst h
      simp [add_comm]
    · rw [if_neg (fun h' => h (placeOfJ_injective L h').symm), if_neg h]
      simp

/-- The sum of the places `j = b'` over a multiset vanishes at a pole of `j`. -/
theorem sum_placeOfJ_apply_pole (s : Multiset L) (v : Place L (laurentBaseChange L (modularFunctionFieldFull 1)))
    (hv : jBar L ∉ v.toValuationSubring) :
    (s.map fun b' => Finsupp.single (placeOfJ L b') (1 : ℤ)).sum v = 0 := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b' s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Finsupp.add_apply, ih, Finsupp.single_apply,
      if_neg (fun (h : placeOfJ L b' = v) => hv (h ▸ jBar_mem_placeOfJ L b')), add_zero]

/-- The coefficient embedding carries a relation `P(x, y) = 0` over `ℚ((q))` to the same relation in an intermediate
field of `L((q))` whose elements expand to `x` and `y`. -/
theorem eval₂_eq_zero_of_coeffEmb {E : IntermediateField L (LaurentSeries L)} (P : ℤ[X][X])
    {x y : LaurentSeries ℚ} (hxy : P.eval₂ (aeval (R := ℤ) x).toRingHom y = 0) {X₁ X₂ : E}
    (h₁ : (X₁ : LaurentSeries L) = coeffEmb L x) (h₂ : (X₂ : LaurentSeries L) = coeffEmb L y) :
    P.eval₂ (eval₂RingHom (Int.castRingHom E) X₁) X₂ = 0 := by
  have hc : (E.val : E →+* LaurentSeries L).comp (eval₂RingHom (Int.castRingHom E) X₁) =
      (coeffEmb L).comp (aeval (R := ℤ) x).toRingHom := by
    apply ringHom_ext_intPoly
    rw [RingHom.comp_apply, RingHom.comp_apply, coe_eval₂RingHom, eval₂_X]
    simpa using h₁
  have h₂' : (E.val : E →+* LaurentSeries L) X₂ = coeffEmb L y := h₂
  have h := congrArg (coeffEmb L) hxy
  rw [hom_eval₂, map_zero, ← hc, ← h₂', ← hom_eval₂] at h
  exact (E.val : E →+* LaurentSeries L).injective (h.trans (map_zero _).symm)

theorem coe_alphaJ : ((heckeAlphaBar L 1 ℓ (jBar L) : laurentBaseChange L (modularFunctionFieldFull (1 * ℓ))) :
    LaurentSeries L) = coeffEmb L jq := by
  rw [coe_heckeAlphaBar]

theorem coe_betaJ : ((heckeBetaBar L 1 ℓ (jBar L) : laurentBaseChange L (modularFunctionFieldFull (1 * ℓ))) :
    LaurentSeries L) = coeffEmb L (jqN ℓ) := by
  show qExpand L ℓ (coeffEmb L jq) = coeffEmb L (qExpand ℚ ℓ jq)
  rw [coeffEmb, coeffMap_qExpand]

/-- `Φ_ℓ(α j, β j) = 0` in the level-`ℓ` field (FLT's `ModularPolynomialData.eval_eq_zero`). -/
theorem phi_alphaJ_betaJ :
    data.Φ.eval₂ (eval₂RingHom (Int.castRingHom _) (heckeAlphaBar L 1 ℓ (jBar L))) (heckeBetaBar L 1 ℓ (jBar L)) = 0 :=
  eval₂_eq_zero_of_coeffEmb L data.Φ (x := jq) (y := jqN ℓ) data.eval_eq_zero (coe_alphaJ L) (coe_betaJ L)

/-- `Φ_ℓ(β j, α j) = 0` in the level-`ℓ` field, by the symmetry of `Φ_ℓ` (FLT's `evalSymm_of_prime`). -/
theorem phi_betaJ_alphaJ :
    data.Φ.eval₂ (eval₂RingHom (Int.castRingHom _) (heckeBetaBar L 1 ℓ (jBar L))) (heckeAlphaBar L 1 ℓ (jBar L)) = 0 :=
  eval₂_eq_zero_of_coeffEmb L data.Φ (x := jqN ℓ) (y := jq)
    (((ModularPolynomialData.evalSymm_of_prime ℓ data) jq (jqN ℓ)).symm.trans data.eval_eq_zero)
    (coe_betaJ L) (coe_alphaJ L)

/-- Every place of the characteristic-`0` `j`-line is a place `j = b` or a pole of `j`. -/
theorem placeOfJ_or_pole (w : Place L (laurentBaseChange L (modularFunctionFieldFull 1))) :
    (∃ b : L, w = placeOfJ L b) ∨ jBar L ∉ w.toValuationSubring := by
  by_cases hj : jBar L ∈ w.toValuationSubring
  · left
    set e : RatFunc L ≃ₐ[L] laurentBaseChange L (modularFunctionFieldFull 1) :=
      (ratFuncEquivCharLOneC L).trans (jLineEquiv L).symm with hedef
    have heX : e RatFunc.X = jBar L := by
      rw [hedef, AlgEquiv.trans_apply, ratFuncEquivCharLOneC_X, ← jLineEquiv_jBar, AlgEquiv.symm_apply_apply]
    set v := (Place.congrEquiv e.toRingEquiv (fun c => e.commutes c)).symm w with hvdef
    have hmem : ∀ y, y ∈ v.toValuationSubring ↔ e y ∈ w.toValuationSubring := by
      intro y
      simp [hvdef, Place.congrEquiv_symm_apply, Place.congrRingEquiv_toValuationSubring]
    obtain ⟨b, hb⟩ := exists_placeOfPoint_of_X_mem v (by rw [hmem, heX]; exact hj)
    refine ⟨b, eq_placeOfJ L w b hj ?_⟩
    have hX : (RatFunc.X - algebraMap L (RatFunc L) b)⁻¹ ∉ v.toValuationSubring := by
      rw [hb]
      exact inv_X_sub_not_mem_placeOfPoint b
    rwa [hmem, map_inv₀, map_sub, heX, AlgEquiv.commutes] at hX
  · exact Or.inr hj

omit [IsAlgClosed L] in
/-- At the place `j = b`, a nonzero polynomial in `j` has order its root multiplicity at `b`. -/
theorem ord_placeOfJ_aeval (g : L[X]) (hg : g ≠ 0) (b : L) :
    (placeOfJ L b).ord (aeval (jBar L) g) = g.rootMultiplicity b := by
  have hE : (jLineEquiv L).symm (ratFuncEquivCharLOneC L RatFunc.X) = jBar L := by
    rw [ratFuncEquivCharLOneC_X, ← jLineEquiv_jBar, AlgEquiv.symm_apply_apply]
  have hX : aeval (RatFunc.X : RatFunc L) g = algebraMap L[X] (RatFunc L) g := by
    rw [← RatFunc.algebraMap_X, aeval_algebraMap_apply, aeval_X_left_apply]
  have h1 : aeval (jBar L) g =
      (jLineEquiv L).symm (ratFuncEquivCharLOneC L (algebraMap L[X] (RatFunc L) g)) := by
    rw [← hX, ← AlgEquiv.trans_apply, ← aeval_algHom_apply, AlgEquiv.trans_apply, hE]
  have step2 : ∀ y, (placeOfJ L b).ord ((jLineEquiv L).symm y) = (charLGeomPlaceOfPoint L b).ord y := fun y =>
    Place.ord_congrRingEquiv (jLineEquiv L).toRingEquiv.symm
      (Place.symm_algebraMap_comm (jLineEquiv L).toRingEquiv (fun c => (jLineEquiv L).commutes c)) _ y
  have step1 : ∀ x, (charLGeomPlaceOfPoint L b).ord (ratFuncEquivCharLOneC L x) =
      (RationalFunctionField.placeOfPoint L b).ord x := fun x =>
    Place.ord_congrRingEquiv (ratFuncEquivCharLOneC L).toRingEquiv (fun c => (ratFuncEquivCharLOneC L).commutes c) _ x
  rw [h1, step2, step1, ord_placeOfPoint_algebraMap g hg b]

/-- `T_ℓ` of a multiple of a pole of `j` vanishes at every place where `j` is integral: over such a place
`j(q^ℓ)` is integral, as a root of `Φ_ℓ(j, Y)`, monic in `Y`. -/
theorem heckeDivBar_pole_support (hα : HeckeAlphaBarIntegral L 1 ℓ) (hβ : HeckeBetaBarIntegral L 1 ℓ)
    [HasPrincipalDivisors L (laurentBaseChange L (modularFunctionFieldFull (1 * ℓ)))]
    (w : Place L (laurentBaseChange L (modularFunctionFieldFull 1))) (hw : jBar L ∉ w.toValuationSubring)
    (v : Place L (laurentBaseChange L (modularFunctionFieldFull 1))) (hv : jBar L ∈ v.toValuationSubring) (n : ℤ) :
    heckeDivBar hα hβ (Finsupp.single w n) v = 0 := by
  obtain ⟨data, -⟩ := exists_modularPolynomialData_evalSymm ℓ
  exact correspondence_single_apply_eq_zero_of_not_mem (heckeBetaBar L 1 ℓ) (heckeAlphaBar L 1 ℓ) hβ hα w v n
    (jBar L) hw hv fun u hu => mem_of_eval₂_eq_zero u.toValuationSubring data.monic hu (phi_alphaJ_betaJ L data)

/-- `T_ℓ` of a multiple of a place where `j` is integral vanishes at every pole of `j`: by the symmetry of
`Φ_ℓ`, `j` is a root of `Φ_ℓ(j(q^ℓ), Y)`, monic in `Y`. -/
theorem heckeDivBar_finite_support (hα : HeckeAlphaBarIntegral L 1 ℓ) (hβ : HeckeBetaBarIntegral L 1 ℓ)
    [HasPrincipalDivisors L (laurentBaseChange L (modularFunctionFieldFull (1 * ℓ)))]
    (w : Place L (laurentBaseChange L (modularFunctionFieldFull 1))) (hw : jBar L ∈ w.toValuationSubring)
    (v : Place L (laurentBaseChange L (modularFunctionFieldFull 1))) (hv : jBar L ∉ v.toValuationSubring) (n : ℤ) :
    heckeDivBar hα hβ (Finsupp.single w n) v = 0 := by
  obtain ⟨data, -⟩ := exists_modularPolynomialData_evalSymm ℓ
  exact correspondence_single_apply_eq_zero_of_mem (heckeBetaBar L 1 ℓ) (heckeAlphaBar L 1 ℓ) hβ hα w v n
    (jBar L) hw hv fun u hu => mem_of_eval₂_eq_zero u.toValuationSubring data.monic hu (phi_betaJ_alphaJ L data)

open Classical in
/-- **FLT's `T_ℓ` of the place `j = a` is the sum of the places `j = b` over the roots of `Φ_ℓ(a, Y)`, with
multiplicity**, given the divisor `D` of `j − a`. On the proof path it is the characteristic-`0` side of
`PlaceCongruence 1` at the place `j = a`, with no principal-divisor hypothesis on the `j`-line. -/
theorem heckeDivBar_placeOfJ_of_div (hα : HeckeAlphaBarIntegral L 1 ℓ) (hβ : HeckeBetaBarIntegral L 1 ℓ)
    [HasPrincipalDivisors L (laurentBaseChange L (modularFunctionFieldFull (1 * ℓ)))]
    (hfin : FiniteAlong L (heckeAlphaBar L 1 ℓ)) (hN : NormFormulaAlong L (heckeAlphaBar L 1 ℓ) hfin) (a : L)
    (D : Divisor L (laurentBaseChange L (modularFunctionFieldFull 1)))
    (hD : ∀ v, D v = v.ord (jBar L - algebraMap L (laurentBaseChange L (modularFunctionFieldFull 1)) a)) :
    heckeDivBar hα hβ (Finsupp.single (placeOfJ L a) 1) =
      ((phiFibre L data a).roots.map fun b => Finsupp.single (placeOfJ L b) (1 : ℤ)).sum := by
  have hfX : jBar L - algebraMap L (laurentBaseChange L (modularFunctionFieldFull 1)) a = aeval (jBar L) (X - C a) := by
    rw [map_sub, aeval_X, aeval_C]
  have hf : jBar L - algebraMap L (laurentBaseChange L (modularFunctionFieldFull 1)) a ≠ 0 := by
    rw [hfX]
    exact aeval_jBar_ne_zero L (X_sub_C_ne_zero a)
  obtain ⟨P, hPdef⟩ : ∃ P : Divisor L (laurentBaseChange L (modularFunctionFieldFull 1)),
      P = Finsupp.single (placeOfJ L a) 1 - D := ⟨_, rfl⟩
  have hsplit : Finsupp.single (placeOfJ L a) 1 = D + P := by rw [hPdef, add_sub_cancel]
  have hP : ∀ b, P (placeOfJ L b) = 0 := by
    intro b
    rw [hPdef, Finsupp.sub_apply, hD, hfX, ord_placeOfJ_aeval L _ (X_sub_C_ne_zero a), rootMultiplicity_X_sub_C,
      Finsupp.single_apply]
    by_cases h : a = b
    · subst h
      simp
    · rw [if_neg (fun h' => h (placeOfJ_injective L h')), if_neg (Ne.symm h)]
      simp
  have hTP : ∀ v, jBar L ∈ v.toValuationSubring → heckeDivBar hα hβ P v = 0 := by
    intro v hv
    rw [← Finsupp.sum_single P, map_finsuppSum, Finsupp.sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun w hw => ?_
    rcases placeOfJ_or_pole L w with ⟨b, rfl⟩ | hpole
    · exact absurd (hP b) (Finsupp.mem_support_iff.1 hw)
    · exact heckeDivBar_pole_support L hα hβ w hpole v hv _
  have hphi : phiAt L data a ≠ 0 := by
    rw [phiAt_eq_phiFibre]
    exact (phiFibre_monic L data a).ne_zero
  ext v
  rcases placeOfJ_or_pole L v with ⟨b, rfl⟩ | hpole
  · rw [hsplit, map_add, Finsupp.add_apply,
      hTP _ (jBar_mem_placeOfJ L b), add_zero, heckeDivBar_div hα hβ hfin hN _ hf D hD, norm_beta_jBar_sub L data a,
      ord_neg_one_pow_mul _ _ (aeval_jBar_ne_zero L hphi), ord_placeOfJ_aeval L _ hphi, sum_placeOfJ_apply,
      count_roots, phiAt_eq_phiFibre]
  · rw [heckeDivBar_finite_support L hα hβ _ (jBar_mem_placeOfJ L a) v hpole, sum_placeOfJ_apply_pole L _ v hpole]

open Classical in
/-- **FLT's `T_ℓ` of the place `j = a` is the sum of the places `j = b` over the roots of `Φ_ℓ(a, Y)`, with
multiplicity.** On the proof path it is the characteristic-`0` side of `PlaceCongruence 1` at the place `j = a`. -/
theorem heckeDivBar_placeOfJ (hα : HeckeAlphaBarIntegral L 1 ℓ) (hβ : HeckeBetaBarIntegral L 1 ℓ)
    [HasPrincipalDivisors L (laurentBaseChange L (modularFunctionFieldFull (1 * ℓ)))]
    [HasPrincipalDivisors L (laurentBaseChange L (modularFunctionFieldFull 1))]
    (hfin : FiniteAlong L (heckeAlphaBar L 1 ℓ)) (hN : NormFormulaAlong L (heckeAlphaBar L 1 ℓ) hfin) (a : L) :
    heckeDivBar hα hβ (Finsupp.single (placeOfJ L a) 1) =
      ((phiFibre L data a).roots.map fun b => Finsupp.single (placeOfJ L b) (1 : ℤ)).sum := by
  have hf : jBar L - algebraMap L (laurentBaseChange L (modularFunctionFieldFull 1)) a ≠ 0 := by
    have hfX : jBar L - algebraMap L (laurentBaseChange L (modularFunctionFieldFull 1)) a =
        aeval (jBar L) (X - C a) := by
      rw [map_sub, aeval_X, aeval_C]
    rw [hfX]
    exact aeval_jBar_ne_zero L (X_sub_C_ne_zero a)
  obtain ⟨D, hD, -⟩ := HasPrincipalDivisors.exists_divisor (K := L) _ hf
  exact heckeDivBar_placeOfJ_of_div L data hα hβ hfin hN a D hD

end LevelOne

end RH.MixedEichlerShimura
