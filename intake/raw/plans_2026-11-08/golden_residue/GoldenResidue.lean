import Mathlib

/-!
# The golden field's photon: `Res_{s=1} ζ_{ℚ(√5)} = 2 log φ / √5`

Tom: "Yes, prove it" (after `KnotsPrimes` §C: the golden orbit's local weight is `1`).

`K = QuadraticAlgebra ℚ 1 1` is `ℚ(ω)`, `ω² = 1 + ω`. Mathlib's analytic class number formula
(`NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT`) gives the residue
`2^{r₁} (2π)^{r₂} R h / (w √|D|)`; this file computes every term for `K`.

Intake (not built). Compile: `lake env lean intake/raw/plans_2026-11-08/golden_residue/GoldenResidue.lean`.
-/

namespace RH.GoldenResidue

open NumberField QuadraticAlgebra

/-- `x² = 1 + x` has no rational root. -/
theorem no_rat_root : ∀ r : ℚ, r ^ 2 ≠ 1 + 1 * r := by
  intro r h
  have hr : ((r : ℝ) - Real.goldenRatio) * ((r : ℝ) - Real.goldenConj) = 0 := by
    have h' : (r : ℝ) ^ 2 = 1 + r := by exact_mod_cast (by simpa using h : r ^ 2 = 1 + r)
    have := Real.goldenRatio_add_goldenConj
    have := Real.goldenRatio_mul_goldenConj
    nlinarith
  rcases mul_eq_zero.mp hr with h1 | h1
  · exact Real.goldenRatio_irrational ⟨r, by linarith⟩
  · exact Real.goldenConj_irrational ⟨r, by linarith⟩

instance : Fact (∀ r : ℚ, r ^ 2 ≠ 1 + 1 * r) := ⟨no_rat_root⟩

/-- The golden field `ℚ(√5) = ℚ(ω)`, `ω² = 1 + ω`. -/
abbrev K := QuadraticAlgebra ℚ 1 1

instance : NumberField K where

theorem finrank_K : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two 1 1

/-! ## Trace and norm -/

theorem mk_eq (x : K) : x = algebraMap ℚ K x.re + x.im • (ω : K) := by
  ext <;> simp

theorem trace_one : Algebra.trace ℚ K 1 = 2 := by
  rw [show (1 : K) = algebraMap ℚ K 1 by simp, Algebra.trace_algebraMap, finrank_K]; norm_num

theorem trace_omega : Algebra.trace ℚ K ω = 1 := by
  rw [Algebra.trace_eq_matrix_trace (QuadraticAlgebra.basis (1 : ℚ) 1), Matrix.trace_fin_two]
  simp [Algebra.leftMulMatrix_eq_repr_mul, QuadraticAlgebra.basis]

theorem trace_eq (x : K) : Algebra.trace ℚ K x = 2 * x.re + x.im := by
  conv_lhs => rw [mk_eq x]
  rw [map_add, Algebra.trace_algebraMap, finrank_K, map_smul, trace_omega]
  simp

theorem norm_eq (x : K) : Algebra.norm ℚ x = x.re * x.re + x.re * x.im - x.im * x.im := by
  rw [Algebra.norm_apply]
  have h2 : Algebra.lmul ℚ K x = DistribSMul.toLinearMap ℚ K x :=
    LinearMap.ext fun y => by simp [smul_eq_mul]
  rw [h2, QuadraticAlgebra.det_toLinearMap_eq_norm, QuadraticAlgebra.norm_def]
  ring

/-! ## The ring of integers is `ℤ[ω]` -/

theorem rat_isIntegral_iff (q : ℚ) : IsIntegral ℤ q ↔ ∃ z : ℤ, q = z := by
  rw [IsIntegrallyClosed.isIntegral_iff]
  exact ⟨fun ⟨y, hy⟩ => ⟨y, by rw [← hy]; simp⟩, fun ⟨z, hz⟩ => ⟨z, by rw [hz]; simp⟩⟩

theorem int_of_sq_int {r : ℚ} {k : ℤ} (h : r ^ 2 = k) : ∃ z : ℤ, r = z := by
  rw [← rat_isIntegral_iff]
  refine ⟨Polynomial.X ^ 2 - Polynomial.C k, ?_, ?_⟩
  · exact Polynomial.monic_X_pow_sub_C _ (by norm_num)
  · rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, h]
    simp

theorem omega_isIntegral : IsIntegral ℤ (ω : K) := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.X - 1, ?_, ?_⟩
  · have : (Polynomial.X ^ 2 - Polynomial.X - 1 : Polynomial ℤ) = Polynomial.X ^ 2 - (Polynomial.X + 1) := by ring
    rw [this]
    exact Polynomial.monic_X_pow_sub (by
      rw [show (Polynomial.X + 1 : Polynomial ℤ) = Polynomial.X + Polynomial.C 1 by simp,
        Polynomial.degree_X_add_C]; norm_num)
  · have h := QuadraticAlgebra.omega_mul_omega_eq_add (R := ℚ) (a := 1) (b := 1)
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one]
    rw [sq, h]
    simp

theorem isIntegral_iff (x : K) :
    IsIntegral ℤ x ↔ (∃ m : ℤ, x.re = m) ∧ (∃ n : ℤ, x.im = n) := by
  constructor
  · intro hx
    obtain ⟨t, ht⟩ := (rat_isIntegral_iff _).mp (Algebra.isIntegral_trace (L := ℚ) hx)
    obtain ⟨n, hn⟩ := (rat_isIntegral_iff _).mp (Algebra.isIntegral_norm ℚ hx)
    rw [trace_eq] at ht
    rw [norm_eq] at hn
    -- `(5 im)² = 5 (t² − 4n)`
    obtain ⟨c, hc⟩ := int_of_sq_int (r := 5 * x.im) (k := 5 * (t ^ 2 - 4 * n)) (by
      push_cast; rw [← ht, ← hn]; ring)
    have h5 : (5 : ℤ) ∣ c := by
      have hc2 : c ^ 2 = 5 * (t ^ 2 - 4 * n) := by
        have : ((c : ℚ)) ^ 2 = 5 * (t ^ 2 - 4 * n) := by
          rw [← hc]; rw [← ht, ← hn]; ring
        exact_mod_cast this
      have hp : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
      exact hp.dvd_of_dvd_pow (n := 2) ⟨_, hc2⟩
    obtain ⟨e, he⟩ := h5
    have him : x.im = e := by
      have : (5 : ℚ) * x.im = 5 * e := by rw [hc, he]; push_cast; ring
      linarith
    -- `u = 2 re` is an even integer
    set u : ℤ := t - e with hu
    have hu2 : (u : ℚ) = 2 * x.re := by rw [hu]; push_cast; rw [← ht, him]; ring
    have heven : Even (u ^ 2) := by
      refine ⟨2 * n - u * e + 2 * e ^ 2, ?_⟩
      have : ((u : ℚ)) ^ 2 = 2 * n - u * e + 2 * e ^ 2 + (2 * n - u * e + 2 * e ^ 2) := by
        rw [hu2, ← hn, ← him]; ring
      exact_mod_cast this
    obtain ⟨v, hv⟩ := (Int.even_pow.mp heven).1
    refine ⟨⟨v, ?_⟩, ⟨e, him⟩⟩
    have : (2 : ℚ) * x.re = 2 * v := by rw [← hu2, hv]; push_cast; ring
    linarith
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    have hx : x = (m : K) + (n : K) * ω := by
      ext <;> simp [hm, hn]
    rw [hx]
    have h1 : IsIntegral ℤ (m : K) := by
      simpa using (isIntegral_algebraMap (R := ℤ) (A := K) (x := m))
    have h2 : IsIntegral ℤ (n : K) := by
      simpa using (isIntegral_algebraMap (R := ℤ) (A := K) (x := n))
    exact h1.add (h2.mul omega_isIntegral)

/-! ## The two real places -/

theorem gold_rel : Real.goldenRatio * Real.goldenRatio = (1 : ℚ) • (1 : ℝ) + (1 : ℚ) • Real.goldenRatio := by
  simp only [one_smul]; nlinarith [Real.goldenRatio_sq]

theorem conj_rel : Real.goldenConj * Real.goldenConj = (1 : ℚ) • (1 : ℝ) + (1 : ℚ) • Real.goldenConj := by
  simp only [one_smul]; nlinarith [Real.goldenConj_sq]

/-- `ω ↦ φ`. -/
noncomputable def σp : K →ₐ[ℚ] ℝ := QuadraticAlgebra.lift ⟨Real.goldenRatio, gold_rel⟩

/-- `ω ↦ ψ = 1 − φ`. -/
noncomputable def σm : K →ₐ[ℚ] ℝ := QuadraticAlgebra.lift ⟨Real.goldenConj, conj_rel⟩

theorem σp_apply (x : K) : σp x = x.re + x.im * Real.goldenRatio := by
  show x.re • (1 : ℝ) + x.im • Real.goldenRatio = _
  simp [Algebra.smul_def]

theorem σm_apply (x : K) : σm x = x.re + x.im * Real.goldenConj := by
  show x.re • (1 : ℝ) + x.im • Real.goldenConj = _
  simp [Algebra.smul_def]

/-- `σ₊(x) σ₋(x)` is the norm. -/
theorem σp_mul_σm (x : K) : σp x * σm x = ((x.re * x.re + x.re * x.im - x.im * x.im : ℚ) : ℝ) := by
  rw [σp_apply, σm_apply]
  have h1 := Real.goldenRatio_add_goldenConj
  have h2 := Real.goldenRatio_mul_goldenConj
  push_cast
  linear_combination (x.im : ℝ) * (x.re : ℝ) * h1 + (x.im : ℝ) ^ 2 * h2

/-- The complex embedding through `σ₊`. -/
noncomputable def ep : K →+* ℂ := (algebraMap ℝ ℂ).comp (σp : K →+* ℝ)

/-- The complex embedding through `σ₋`. -/
noncomputable def em : K →+* ℂ := (algebraMap ℝ ℂ).comp (σm : K →+* ℝ)

theorem ep_isReal : ComplexEmbedding.IsReal ep := by
  rw [ComplexEmbedding.isReal_iff]; ext x; simp [ep]

theorem em_isReal : ComplexEmbedding.IsReal em := by
  rw [ComplexEmbedding.isReal_iff]; ext x; simp [em]

/-- The place `|σ₊(·)|`. -/
noncomputable def wp : InfinitePlace K := InfinitePlace.mk ep

/-- The place `|σ₋(·)|`. -/
noncomputable def wm : InfinitePlace K := InfinitePlace.mk em

theorem wp_apply (x : K) : wp x = |σp x| := by
  simp [wp, InfinitePlace.apply, ep]

theorem wm_apply (x : K) : wm x = |σm x| := by
  simp [wm, InfinitePlace.apply, em]

theorem wp_isReal : InfinitePlace.IsReal wp := ⟨ep, ep_isReal, rfl⟩

theorem wm_isReal : InfinitePlace.IsReal wm := ⟨em, em_isReal, rfl⟩

theorem wp_ne_wm : wp ≠ wm := by
  intro h
  have h1 := congrArg (fun w : InfinitePlace K => w ω) h
  simp only [wp_apply, wm_apply, σp_apply, σm_apply] at h1
  simp at h1
  rw [abs_of_pos Real.goldenRatio_pos, abs_of_neg Real.goldenConj_neg] at h1
  have := Real.goldenRatio_add_goldenConj
  have := Real.one_lt_goldenRatio
  linarith

theorem nrRealPlaces_K : InfinitePlace.nrRealPlaces K = 2 := by
  have hle : 2 ≤ InfinitePlace.nrRealPlaces K := by
    classical
    have : ({⟨wp, wp_isReal⟩, ⟨wm, wm_isReal⟩} : Finset {w : InfinitePlace K // InfinitePlace.IsReal w}).card = 2 :=
      Finset.card_pair (by intro h; exact wp_ne_wm (congrArg Subtype.val h))
    rw [← this]; exact Finset.card_le_univ _
  have := InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [finrank_K] at this
  omega

theorem nrComplexPlaces_K : InfinitePlace.nrComplexPlaces K = 0 := by
  have := InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [finrank_K, nrRealPlaces_K] at this
  omega

theorem place_eq (w : InfinitePlace K) : w = wp ∨ w = wm := by
  classical
  have hcard : Fintype.card (InfinitePlace K) = 2 := by
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, nrRealPlaces_K, nrComplexPlaces_K]
  by_contra! h
  have : ({w, wp, wm} : Finset (InfinitePlace K)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h.1, h.2]), Finset.card_pair wp_ne_wm]
  have := Finset.card_le_univ ({w, wp, wm} : Finset (InfinitePlace K))
  omega

/-! ## The basis `{1, ω}` of `𝓞 K`, the discriminant `5`, the class number `1` -/

/-- `ω` as an algebraic integer. -/
noncomputable def ω' : 𝓞 K := ⟨ω, omega_isIntegral⟩

@[simp] theorem coe_ω' : ((ω' : 𝓞 K) : K) = ω := rfl

theorem coe_mem (x : 𝓞 K) : (∃ m : ℤ, (x : K).re = m) ∧ ∃ n : ℤ, (x : K).im = n :=
  (isIntegral_iff _).mp (RingOfIntegers.isIntegral_coe x)

theorem li : LinearIndependent ℤ ![(1 : 𝓞 K), ω'] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h1 := congrArg (fun z : 𝓞 K => (z : K)) h
  simp only [map_add, map_zsmul, map_one, map_zero] at h1
  have hre := congrArg QuadraticAlgebra.re h1
  have him := congrArg QuadraticAlgebra.im h1
  simp at hre him
  exact ⟨by exact_mod_cast hre, by exact_mod_cast him⟩

theorem sp : ⊤ ≤ Submodule.span ℤ (Set.range ![(1 : 𝓞 K), ω']) := by
  intro x _
  obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := coe_mem x
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨![m, n], ?_⟩
  rw [Fin.sum_univ_two]
  apply RingOfIntegers.ext
  ext <;> simp [hm, hn]

/-- The integral basis `{1, ω}`. -/
noncomputable def bZ : Module.Basis (Fin 2) ℤ (𝓞 K) := Module.Basis.mk li sp

theorem bZ_apply (i : Fin 2) : bZ i = ![(1 : 𝓞 K), ω'] i := by
  simp [bZ]

theorem discr_K : NumberField.discr K = 5 := by
  apply (algebraMap ℤ ℚ).injective_int
  rw [← NumberField.discr_eq_discr K bZ, ← Algebra.discr_localizationLocalization ℤ (nonZeroDivisors ℤ) K]
  have hb : ⇑(bZ.localizationLocalization ℚ (nonZeroDivisors ℤ) K) = ![(1 : K), ω] := by
    ext i : 1
    fin_cases i <;> simp [Module.Basis.localizationLocalization_apply, bZ_apply]
  rw [hb, Algebra.discr_def, Matrix.det_fin_two]
  simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, trace_eq]
  norm_num

theorem classNumber_K : NumberField.classNumber K = 1 := by
  rw [NumberField.classNumber_eq_one_iff]
  apply RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt
  rw [discr_K, nrComplexPlaces_K, finrank_K]
  norm_num

/-! ## Roots of unity: `±1` -/

set_option backward.isDefEq.respectTransparency false in
theorem torsion_pm_one (x : Units.torsion K) : (x : (𝓞 K)ˣ) = 1 ∨ (x : (𝓞 K)ˣ) = -1 := by
  by_cases! hc : 2 < orderOf (x : (𝓞 K)ˣ)
  · rw [← orderOf_units, ← orderOf_submonoid] at hc
    have := InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt hc (IsPrimitiveRoot.orderOf (x.1 : K))
    rw [nrRealPlaces_K] at this
    omega
  · interval_cases hi : orderOf (x : (𝓞 K)ˣ)
    · linarith [orderOf_pos_iff.2 ((CommGroup.mem_torsion x.1).1 x.2)]
    · exact Or.intro_left _ (orderOf_eq_one_iff.1 hi)
    · rw [← orderOf_units, CharP.orderOf_eq_two_iff 0 (by decide)] at hi
      simp [← Units.val_inj, ← Units.val_inj, Units.val_neg, Units.val_one, hi]

theorem torsionOrder_K : Units.torsionOrder K = 2 := by
  classical
  let := Fintype.ofFinite (Units.torsion K)
  rw [Units.torsionOrder, Nat.card_eq_fintype_card]
  refine (Finset.card_eq_two.2 ⟨1, ⟨-1, neg_one_mem_torsion⟩,
    by simp [← Subtype.coe_ne_coe], Finset.ext fun x ↦ ⟨fun _ ↦ ?_, fun _ ↦ Finset.mem_univ _⟩⟩)
  rw [Finset.mem_insert, Finset.mem_singleton, ← Subtype.val_inj, ← Subtype.val_inj]
  exact torsion_pm_one x

/-! ## The units are `±φⁿ` -/

/-- `ω` is a unit: `ω (ω − 1) = 1`. -/
noncomputable def φu : (𝓞 K)ˣ where
  val := ω'
  inv := ω' - 1
  val_inv := by
    apply RingOfIntegers.ext
    simp only [map_mul, map_sub, map_one, coe_ω']
    ext <;> simp
  inv_val := by
    apply RingOfIntegers.ext
    simp only [map_mul, map_sub, map_one, coe_ω']
    ext <;> simp

theorem σp_φu : σp ((φu : 𝓞 K) : K) = Real.goldenRatio := by
  show σp (ω : K) = _
  rw [σp_apply]; simp

/-- For `z ∈ 𝓞 K`, `σ₊(z) σ₋(z)` is an integer. -/
theorem norm_int (z : 𝓞 K) : ∃ N : ℤ, σp (z : K) * σm (z : K) = N := by
  obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := coe_mem z
  refine ⟨m * m + m * n - n * n, ?_⟩
  rw [σp_mul_σm, hm, hn]; push_cast; ring

/-- A unit has `|σ₊ σ₋| = 1`. -/
theorem unit_norm (v : (𝓞 K)ˣ) : |σp ((v : 𝓞 K) : K) * σm ((v : 𝓞 K) : K)| = 1 := by
  obtain ⟨N, hN⟩ := norm_int (v : 𝓞 K)
  obtain ⟨N', hN'⟩ := norm_int ((v⁻¹ : (𝓞 K)ˣ) : 𝓞 K)
  have hvv : ((v : 𝓞 K) : K) * (((v⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have hprod : (N : ℝ) * N' = 1 := by
    rw [← hN, ← hN']
    have h1 := congrArg σp hvv
    have h2 := congrArg σm hvv
    rw [map_mul, map_one] at h1 h2
    linear_combination (σm ((v : 𝓞 K) : K) * σm (((v⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K)) * h1 + h2
  have hZ : N * N' = 1 := by exact_mod_cast hprod
  rw [hN]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hZ with h | h <;> simp [h]

/-- A unit with `1 ≤ σ₊(y) < φ` is `1`. -/
theorem unit_eq_one_of_bounds (y : (𝓞 K)ˣ) (h1 : 1 ≤ σp ((y : 𝓞 K) : K))
    (h2 : σp ((y : 𝓞 K) : K) < Real.goldenRatio) : y = 1 := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := coe_mem (y : 𝓞 K)
  have hp : σp ((y : 𝓞 K) : K) = a + b * Real.goldenRatio := by rw [σp_apply, ha, hb]; push_cast; ring
  have hm : σm ((y : 𝓞 K) : K) = a + b * Real.goldenConj := by rw [σm_apply, ha, hb]; push_cast; ring
  have hn := unit_norm y
  rw [abs_mul, abs_of_pos (by linarith)] at hn
  have hσm : |σm ((y : 𝓞 K) : K)| ≤ 1 := by nlinarith [abs_nonneg (σm ((y : 𝓞 K) : K))]
  obtain ⟨hlo, hhi⟩ := abs_le.mp hσm
  have hs := Real.goldenRatio_sub_goldenConj
  have ha1 := Real.goldenRatio_add_goldenConj
  have hlt2 := Real.goldenRatio_lt_two
  have h5 : (2 : ℝ) < Real.sqrt 5 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hdiff : (b : ℝ) * Real.sqrt 5 = σp ((y : 𝓞 K) : K) - σm ((y : 𝓞 K) : K) := by
    rw [hp, hm, ← hs]; ring
  have hb0 : (0 : ℝ) ≤ b := by
    by_contra hneg; rw [not_le] at hneg
    nlinarith
  have hb1 : (b : ℝ) < 2 := by nlinarith
  have hbZ : b = 0 ∨ b = 1 := by
    have : (0 : ℤ) ≤ b := by exact_mod_cast hb0
    have : b < 2 := by exact_mod_cast hb1
    omega
  apply Units.ext
  apply RingOfIntegers.ext
  rcases hbZ with rfl | rfl
  · -- `y = a` with `a² = 1`, `a ≥ 1`
    have hpa : σp ((y : 𝓞 K) : K) = a := by rw [hp]; simp
    have hma : σm ((y : 𝓞 K) : K) = a := by rw [hm]; simp
    have haa : (a : ℝ) * a = 1 := by
      have hn' := unit_norm y
      rw [hpa, hma] at hn'
      rw [abs_of_nonneg (by nlinarith)] at hn'
      exact hn'
    have ha1' : (a : ℝ) = 1 := by nlinarith [hpa ▸ h1]
    have : a = 1 := by exact_mod_cast ha1'
    ext <;> simp [ha, hb, this]
  · -- `b = 1`: `2a + 1 = σ₊ + σ₋ ∈ [0, 3)` forces `a = 0`, so `σ₊(y) = φ`
    have hsum : (2 * a + 1 : ℝ) = σp ((y : 𝓞 K) : K) + σm ((y : 𝓞 K) : K) := by
      rw [hp, hm]; push_cast; linear_combination ha1
    have hlo' : (0 : ℝ) ≤ 2 * a + 1 := by linarith
    have hhi' : (2 * a + 1 : ℝ) < 3 := by linarith
    have : a = 0 := by
      have : (0 : ℤ) ≤ 2 * a + 1 := by exact_mod_cast hlo'
      have : 2 * a + 1 < 3 := by exact_mod_cast hhi'
      omega
    subst this
    exfalso
    rw [hp] at h2
    simp at h2

/-- `σ₊` on units, as a group homomorphism to `ℝˣ`. -/
noncomputable def G : (𝓞 K)ˣ →* ℝˣ :=
  Units.map ((σp : K →+* ℝ).comp (algebraMap (𝓞 K) K)).toMonoidHom

theorem G_apply (v : (𝓞 K)ˣ) : ((G v : ℝˣ) : ℝ) = σp ((v : 𝓞 K) : K) := rfl

theorem G_φu : ((G φu : ℝˣ) : ℝ) = Real.goldenRatio := by rw [G_apply, σp_φu]

theorem G_neg (v : (𝓞 K)ˣ) : ((G (-v) : ℝˣ) : ℝ) = -((G v : ℝˣ) : ℝ) := by
  rw [G_apply, G_apply, Units.val_neg]
  show σp (algebraMap (𝓞 K) K (-(v : 𝓞 K))) = -σp (algebraMap (𝓞 K) K (v : 𝓞 K))
  rw [map_neg, map_neg]

theorem G_zpow (k : ℤ) : ((G (φu ^ k) : ℝˣ) : ℝ) = Real.goldenRatio ^ k := by
  rw [map_zpow, Units.val_zpow_eq_zpow_val, G_φu]

/-- Every unit of `𝓞 K` is `±φᵏ`. -/
theorem unit_eq (v : (𝓞 K)ˣ) : ∃ k : ℤ, v = φu ^ k ∨ v = -(φu ^ k) := by
  set s := ((G v : ℝˣ) : ℝ) with hs
  have hs0 : s ≠ 0 := (G v).ne_zero
  have ht : 0 < |s| := abs_pos.mpr hs0
  have hl : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  have hφ0 := Real.goldenRatio_pos
  set k : ℤ := ⌊Real.log |s| / Real.log Real.goldenRatio⌋ with hk
  have hk1 : (k : ℝ) * Real.log Real.goldenRatio ≤ Real.log |s| := by
    have := Int.floor_le (Real.log |s| / Real.log Real.goldenRatio)
    rw [← hk] at this
    rwa [le_div_iff₀ hl] at this
  have hk2 : Real.log |s| < ((k : ℝ) + 1) * Real.log Real.goldenRatio := by
    have := Int.lt_floor_add_one (Real.log |s| / Real.log Real.goldenRatio)
    rw [← hk] at this
    rwa [div_lt_iff₀ hl] at this
  have hlo : Real.goldenRatio ^ k ≤ |s| := by
    rw [← Real.log_le_log_iff (zpow_pos hφ0 _) ht, Real.log_zpow]; exact hk1
  have hhi : |s| < Real.goldenRatio ^ (k + 1) := by
    rw [← Real.log_lt_log_iff ht (zpow_pos hφ0 _), Real.log_zpow]; push_cast; exact hk2
  set y := v * φu ^ (-k) with hy
  have hGy : ((G y : ℝˣ) : ℝ) = s * Real.goldenRatio ^ (-k) := by
    rw [hy, map_mul, Units.val_mul, G_zpow]
  have hpos : 0 < Real.goldenRatio ^ (-k) := zpow_pos hφ0 _
  have hb1 : 1 ≤ |((G y : ℝˣ) : ℝ)| := by
    rw [hGy, abs_mul, abs_of_pos hpos]
    calc (1 : ℝ) = Real.goldenRatio ^ k * Real.goldenRatio ^ (-k) := by
          rw [← zpow_add₀ hφ0.ne']; simp
      _ ≤ |s| * Real.goldenRatio ^ (-k) := by gcongr
  have hb2 : |((G y : ℝˣ) : ℝ)| < Real.goldenRatio := by
    rw [hGy, abs_mul, abs_of_pos hpos]
    calc |s| * Real.goldenRatio ^ (-k) < Real.goldenRatio ^ (k + 1) * Real.goldenRatio ^ (-k) := by
          gcongr
      _ = Real.goldenRatio := by rw [← zpow_add₀ hφ0.ne']; simp
  have hvy : v = y * φu ^ k := by rw [hy, mul_assoc, ← zpow_add]; simp
  refine ⟨k, ?_⟩
  rcases le_or_gt 0 ((G y : ℝˣ) : ℝ) with hge | hlt
  · rw [abs_of_nonneg hge] at hb1 hb2
    have := unit_eq_one_of_bounds y (by rwa [← G_apply]) (by rwa [← G_apply])
    left; rw [hvy, this, one_mul]
  · rw [abs_of_neg hlt] at hb1 hb2
    have := unit_eq_one_of_bounds (-y) (by rw [← G_apply, G_neg]; exact hb1)
      (by rw [← G_apply, G_neg]; exact hb2)
    right
    have hy' : y = -1 := by rw [← neg_neg y, this]
    rw [hvy, hy', neg_one_mul]

/-! ## The regulator is `log φ` -/

/-- The family `(φ)` of rank `1`. -/
noncomputable def u : Fin (Units.rank K) → (𝓞 K)ˣ := fun _ => φu

theorem closure_sup_torsion : Subgroup.closure (Set.range u) ⊔ Units.torsion K = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hφ : φu ∈ Subgroup.closure (Set.range u) ⊔ Units.torsion K := by
    apply Subgroup.mem_sup_left
    apply Subgroup.subset_closure
    have : 0 < Units.rank K := by
      rw [Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, nrRealPlaces_K,
        nrComplexPlaces_K]; norm_num
    exact ⟨⟨0, this⟩, rfl⟩
  obtain ⟨k, h | h⟩ := unit_eq v
  · rw [h]; exact zpow_mem hφ k
  · rw [h, ← neg_one_mul]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_right neg_one_mem_torsion) (zpow_mem hφ k)

theorem rank_K : Units.rank K = 1 := by
  rw [Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, nrRealPlaces_K,
    nrComplexPlaces_K]

noncomputable instance : Unique {w : InfinitePlace K // w ≠ wm} where
  default := ⟨wp, wp_ne_wm⟩
  uniq := fun ⟨w, hw⟩ => by
    apply Subtype.ext
    rcases place_eq w with h | h
    · exact h
    · exact absurd h hw

theorem regOfFamily_u : Units.regOfFamily u = Real.log Real.goldenRatio := by
  classical
  have hc : Fintype.card {w : InfinitePlace K // w ≠ wm} = Fintype.card (Fin (Units.rank K)) := by
    rw [Fintype.card_unique, Fintype.card_fin, rank_K]
  rw [Units.regOfFamily_eq_det u wm (Fintype.equivOfCardEq hc), Matrix.det_unique]
  simp only [Matrix.of_apply]
  have hw : ((default : {w : InfinitePlace K // w ≠ wm}) : InfinitePlace K) = wp := rfl
  rw [hw, InfinitePlace.IsReal.mult_eq_one wp_isReal]
  simp only [u, wp_apply, Nat.cast_one, one_mul]
  rw [σp_φu, abs_of_pos Real.goldenRatio_pos, abs_of_pos (Real.log_pos Real.one_lt_goldenRatio)]

theorem regulator_K : Units.regulator K = Real.log Real.goldenRatio := by
  have h := Units.regOfFamily_div_regulator u
  rw [closure_sup_torsion, Subgroup.index_top, Nat.cast_one,
    div_eq_one_iff_eq (Units.regulator_ne_zero K)] at h
  rw [← h, regOfFamily_u]

/-! ## The residue -/

/-- **The golden photon.** `Res_{s=1} ζ_{ℚ(√5)} = 2 log φ / √5`. -/
theorem residue : dedekindZeta_residue K = 2 * Real.log Real.goldenRatio / Real.sqrt 5 := by
  rw [dedekindZeta_residue_def, nrRealPlaces_K, nrComplexPlaces_K, regulator_K, classNumber_K,
    torsionOrder_K, discr_K]
  norm_num
  ring

/-- The class number formula for `ℚ(√5)`: `(s − 1) ζ_{ℚ(√5)}(s) → 2 log φ / √5` as `s → 1⁺`. -/
theorem tendsto_residue :
    Filter.Tendsto (fun s : ℝ ↦ (s - 1) * dedekindZeta K s) (nhdsWithin 1 (Set.Ioi 1))
      (nhds ((2 * Real.log Real.goldenRatio / Real.sqrt 5 : ℝ) : ℂ)) := by
  rw [← residue]
  exact tendsto_sub_one_mul_dedekindZeta_nhdsGT K

end RH.GoldenResidue
#print axioms RH.GoldenResidue.no_rat_root
#print axioms RH.GoldenResidue.finrank_K
#print axioms RH.GoldenResidue.mk_eq
#print axioms RH.GoldenResidue.trace_one
#print axioms RH.GoldenResidue.trace_omega
#print axioms RH.GoldenResidue.trace_eq
#print axioms RH.GoldenResidue.norm_eq
#print axioms RH.GoldenResidue.rat_isIntegral_iff
#print axioms RH.GoldenResidue.int_of_sq_int
#print axioms RH.GoldenResidue.omega_isIntegral
#print axioms RH.GoldenResidue.isIntegral_iff
#print axioms RH.GoldenResidue.gold_rel
#print axioms RH.GoldenResidue.conj_rel
#print axioms RH.GoldenResidue.σp_apply
#print axioms RH.GoldenResidue.σm_apply
#print axioms RH.GoldenResidue.σp_mul_σm
#print axioms RH.GoldenResidue.ep_isReal
#print axioms RH.GoldenResidue.em_isReal
#print axioms RH.GoldenResidue.wp_apply
#print axioms RH.GoldenResidue.wm_apply
#print axioms RH.GoldenResidue.wp_isReal
#print axioms RH.GoldenResidue.wm_isReal
#print axioms RH.GoldenResidue.wp_ne_wm
#print axioms RH.GoldenResidue.nrRealPlaces_K
#print axioms RH.GoldenResidue.nrComplexPlaces_K
#print axioms RH.GoldenResidue.place_eq
#print axioms RH.GoldenResidue.coe_mem
#print axioms RH.GoldenResidue.li
#print axioms RH.GoldenResidue.sp
#print axioms RH.GoldenResidue.bZ_apply
#print axioms RH.GoldenResidue.discr_K
#print axioms RH.GoldenResidue.classNumber_K
#print axioms RH.GoldenResidue.torsion_pm_one
#print axioms RH.GoldenResidue.torsionOrder_K
#print axioms RH.GoldenResidue.σp_φu
#print axioms RH.GoldenResidue.norm_int
#print axioms RH.GoldenResidue.unit_norm
#print axioms RH.GoldenResidue.unit_eq_one_of_bounds
#print axioms RH.GoldenResidue.G_apply
#print axioms RH.GoldenResidue.G_φu
#print axioms RH.GoldenResidue.G_neg
#print axioms RH.GoldenResidue.G_zpow
#print axioms RH.GoldenResidue.unit_eq
#print axioms RH.GoldenResidue.closure_sup_torsion
#print axioms RH.GoldenResidue.rank_K
#print axioms RH.GoldenResidue.regOfFamily_u
#print axioms RH.GoldenResidue.regulator_K
#print axioms RH.GoldenResidue.residue
#print axioms RH.GoldenResidue.tendsto_residue
