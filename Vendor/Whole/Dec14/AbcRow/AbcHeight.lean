import Vendor.Whole.Dec14.AbcRow.AbcWire
import Vendor.Whole.Dec13.AlpogeStatements.AbcInequalityFields
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Height.NumberField

/-!
# OpenAI's abc in Alpöge's height language, at `ℚ`

Alpöge's `AbcInequalityFields` states abc as a height inequality on a number field `F`: for `x ≠ 0, 1`,
`absoluteLogHeight x ≤ (1 + ε) (logarithmicRadical x + log |disc F| / [F : ℚ]) + C`, where `logarithmicRadical x` sums
`log N(v)` over the finite places `v` at which `x` or `x − 1` is not a unit. At `F = ℚ` and `x = n/d` in lowest terms:

* the places are the primes (`Rat.HeightOneSpectrum.primesEquiv`), each of norm `p` (`absNorm_eq_natGenerator`);
* `x` or `x − 1` is a non-unit at `p` exactly when `p ∣ |n| · d · |n − d|` (`places_iff`);
* so `logarithmicRadical x = log rad(|n| · d · |n − d|)` (`logarithmicRadical_rat`), and the height is
  `log max(|n|, d)` (`absoluteLogHeight_rat`, Mathlib's `Rat.logHeight₁_eq_log_max`);
* `|n|, d, |n − d|` reorder to a coprime `a + b = c` with `c ≥ max(|n|, d)` (`exists_triple`).

So OpenAI's abc is Alpöge's height inequality at `ℚ`, with some constant (`abc_height_rat`).
-/

set_option autoImplicit false

open IsDedekindDomain NumberField Alpoge.AbcInequalityFields.AbcStatement

namespace RH.AbcRow

local instance (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

/-! ## The places of `ℚ` -/

/-- For coprime integers `a, b` with `b ≠ 0`, the `p`-adic valuation of `a / b` is `1` exactly when `p` divides neither.
On the abc row: which places see a rational. -/
theorem padicValuation_div_eq_one_iff {p : ℕ} [Fact p.Prime] {a b : ℤ} (hb : b ≠ 0)
    (hab : IsCoprime a b) :
    Rat.padicValuation p ((a : ℚ) / b) = 1 ↔ ¬ (p : ℤ) ∣ a ∧ ¬ (p : ℤ) ∣ b := by
  rw [map_div₀, Rat.padicValuation_cast, Rat.padicValuation_cast]
  have hb0 : Int.padicValuation p b ≠ 0 := by simpa using hb
  rw [div_eq_one_iff_eq hb0]
  constructor
  · intro h
    by_cases hpb : (p : ℤ) ∣ b
    · have hpa : ¬ (p : ℤ) ∣ a := fun hpa => by
        have := Int.isCoprime_iff_gcd_eq_one.mp hab
        have h1 : (p : ℤ) ∣ (Int.gcd a b : ℤ) := Int.dvd_coe_gcd hpa hpb
        rw [this] at h1
        exact (Nat.Prime.ne_one Fact.out) (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h1)
      have h1 := Int.padicValuation_eq_one_iff.mpr hpa
      have h2 := Int.padicValuation_lt_one_iff.mpr hpb
      rw [h1] at h
      exact absurd h (ne_of_gt h2)
    · have h2 := Int.padicValuation_eq_one_iff.mpr hpb
      rw [h2] at h
      exact ⟨Int.padicValuation_eq_one_iff.mp h, hpb⟩
  · rintro ⟨ha, hb'⟩
    rw [Int.padicValuation_eq_one_iff.mpr ha, Int.padicValuation_eq_one_iff.mpr hb']

/-- A place `v` of `𝓞 ℚ` sees `y` as a unit exactly when its prime's `p`-adic valuation does. On the abc row: Alpöge's
places are the primes. -/
theorem valuation_eq_one_iff (v : HeightOneSpectrum (𝓞 ℚ)) (y : ℚ) :
    v.valuation ℚ y = 1 ↔ Rat.padicValuation (Rat.HeightOneSpectrum.primesEquiv v : ℕ) y = 1 :=
  (Rat.HeightOneSpectrum.valuation_equiv_padicValuation v).eq_one_iff_eq_one

/-- The norm of a place of `𝓞 ℚ` is its prime. On the abc row: Alpöge's weight `log N(v)` is `log p`. -/
theorem absNorm_eq_natGenerator (v : HeightOneSpectrum (𝓞 ℚ)) :
    Ideal.absNorm v.asIdeal = Rat.HeightOneSpectrum.natGenerator v := by
  set e := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
  have h := Rat.HeightOneSpectrum.span_natGenerator v
  have hv : v.asIdeal = Ideal.span {((Rat.HeightOneSpectrum.natGenerator v : ℕ) : 𝓞 ℚ)} := by
    rw [← Ideal.comap_map_of_bijective _ e.bijective (I := v.asIdeal), ← h, ← Ideal.map_symm, Ideal.map_span]
    simp
  rw [hv, Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]

/-- `natGenerator` is injective on the places of `𝓞 ℚ`. -/
theorem natGenerator_injective : Function.Injective (Rat.HeightOneSpectrum.natGenerator (R := 𝓞 ℚ)) := by
  intro v w h
  apply (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective
  exact Subtype.ext h

/-- A sum over the places of `𝓞 ℚ` whose prime divides `N ≠ 0` is the sum over the prime factors of `N`. -/
theorem finsum_places_dvd {N : ℕ} (hN : N ≠ 0) (f : ℕ → ℝ) :
    (∑ᶠ (v : HeightOneSpectrum (𝓞 ℚ)) (_ : Rat.HeightOneSpectrum.natGenerator v ∣ N),
      f (Rat.HeightOneSpectrum.natGenerator v)) = ∑ p ∈ N.primeFactors, f p := by
  set g := Rat.HeightOneSpectrum.natGenerator (R := 𝓞 ℚ)
  have himg : g '' {v | g v ∣ N} = ↑N.primeFactors := by
    ext q
    simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, Nat.mem_primeFactors]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨Rat.HeightOneSpectrum.prime_natGenerator v, hv, hN⟩
    · rintro ⟨hq, hqN, -⟩
      have hg := congrArg Subtype.val
        ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨q, hq⟩)
      refine ⟨(Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨q, hq⟩, ?_, hg⟩
      rw [show g _ = q from hg]
      exact hqN
  rw [← finsum_mem_coe_finset, ← himg, finsum_mem_image natGenerator_injective.injOn]
  rfl

/-- For `x : ℚ`, a place sees `x` or `x − 1` as a non-unit exactly when its prime divides `|n| · d · |n − d|`,
`x = n/d` in lowest terms. On the abc row: Alpöge's support of the logarithmic radical at `ℚ`. -/
theorem places_iff (v : HeightOneSpectrum (𝓞 ℚ)) (x : ℚ) :
    (v.valuation ℚ x ≠ 1 ∨ v.valuation ℚ (x - 1) ≠ 1) ↔
      Rat.HeightOneSpectrum.natGenerator v ∣ x.num.natAbs * x.den * (x.num - x.den).natAbs := by
  have hd : (x.den : ℤ) ≠ 0 := by exact_mod_cast x.den_nz
  have hc : IsCoprime x.num (x.den : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr x.reduced
  have hc' : IsCoprime (x.num - x.den) (x.den : ℤ) := by
    have := hc.add_mul_right_left (-1)
    simpa [sub_eq_add_neg] using this
  have hx : x = (x.num : ℚ) / ((x.den : ℤ) : ℚ) := by rw [Int.cast_natCast, Rat.num_div_den]
  have hx1 : x - 1 = ((x.num - x.den : ℤ) : ℚ) / ((x.den : ℤ) : ℚ) := by
    rw [Int.cast_sub, sub_div, ← hx, Int.cast_natCast, div_self (by exact_mod_cast x.den_nz)]
  have hN : x.num.natAbs * x.den * (x.num - x.den).natAbs =
      (x.num * x.den * (x.num - x.den)).natAbs := by
    simp [Int.natAbs_mul]
  have hp : ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) =
      Rat.HeightOneSpectrum.natGenerator v := rfl
  have hpr : Prime (((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) : ℤ) :=
    Nat.prime_iff_prime_int.mp (Rat.HeightOneSpectrum.primesEquiv v).2
  simp only [ne_eq]
  rw [valuation_eq_one_iff, valuation_eq_one_iff, hx1, hN, ← hp, ← Int.natCast_dvd]
  nth_rewrite 1 [hx]
  rw [padicValuation_div_eq_one_iff hd hc, padicValuation_div_eq_one_iff hd hc', hpr.dvd_mul, hpr.dvd_mul]
  tauto

/-! ## Alpöge's height and radical at `ℚ` -/

/-- For `x ≠ 0, 1` in `ℚ`, `x = n/d` in lowest terms: Alpöge's `logarithmicRadical x = log rad(|n| · d · |n − d|)`, with
OpenAI's radical. On the abc row: his truncated counting function is OpenAI's radical. -/
theorem logarithmicRadical_rat {x : ℚ} (h0 : x ≠ 0) (h1 : x ≠ 1) :
    logarithmicRadical x =
      Real.log (OAI.NumberTheory.ABC.radical (x.num.natAbs * x.den * (x.num - x.den).natAbs)) := by
  have hn : x.num ≠ 0 := Rat.num_ne_zero.mpr h0
  have hne : x.num ≠ x.den := by
    intro h
    apply h1
    rw [← Rat.num_div_den x, h, Int.cast_natCast, div_self (by exact_mod_cast x.den_nz)]
  have hN : x.num.natAbs * x.den * (x.num - x.den).natAbs ≠ 0 := by
    have := x.den_nz
    have : (x.num - x.den).natAbs ≠ 0 := by omega
    positivity
  unfold logarithmicRadical
  rw [Module.finrank_self, Nat.cast_one, div_one]
  simp_rw [places_iff, absNorm_eq_natGenerator]
  rw [finsum_places_dvd hN (fun p => Real.log (p : ℝ)), OAI.NumberTheory.ABC.radical, Nat.cast_prod,
    Real.log_prod (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)]
  rfl

/-- For `x : ℚ`, Alpöge's `absoluteLogHeight x = log max(|n|, d)`. -/
theorem absoluteLogHeight_rat (x : ℚ) :
    absoluteLogHeight x = Real.log (max x.num.natAbs x.den : ℕ) := by
  unfold absoluteLogHeight
  rw [Module.finrank_self, Nat.cast_one, div_one, Rat.logHeight₁_eq_log_max]

/-- For `x ≠ 0, 1` in `ℚ`, `x = n/d` in lowest terms, there are positive coprime `a + b = c` with
`abc = |n| · d · |n − d|` and `c ≥ max(|n|, d)`. On the abc row: the triple behind a rational point of `ℙ¹ ∖ {0, 1, ∞}`. -/
theorem exists_triple (x : ℚ) (h0 : x ≠ 0) (h1 : x ≠ 1) : ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ a + b = c ∧
    Nat.Coprime a b ∧ a * b * c = x.num.natAbs * x.den * (x.num - x.den).natAbs ∧
    max x.num.natAbs x.den ≤ c := by
  have hn : x.num ≠ 0 := Rat.num_ne_zero.mpr h0
  have hcop : Nat.Coprime x.num.natAbs x.den := x.reduced
  have hd : 0 < x.den := x.den_pos
  have hne : x.num ≠ x.den := by
    intro h
    apply h1
    rw [← Rat.num_div_den x, h, Int.cast_natCast, div_self (by exact_mod_cast x.den_nz)]
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · have hab : (x.num - x.den).natAbs = x.num.natAbs + x.den := by omega
    exact ⟨x.num.natAbs, x.den, x.num.natAbs + x.den, by omega, hd, rfl, hcop, by rw [hab], by omega⟩
  · rcases lt_or_gt_of_ne (show x.num.natAbs ≠ x.den by omega) with hlt | hgt
    · have hab : (x.num - x.den).natAbs = x.den - x.num.natAbs := by omega
      refine ⟨x.num.natAbs, x.den - x.num.natAbs, x.den, by omega, by omega, by omega,
        (Nat.coprime_sub_self_right hlt.le).mpr hcop, ?_, by omega⟩
      rw [hab]
      ring
    · have hab : (x.num - x.den).natAbs = x.num.natAbs - x.den := by omega
      refine ⟨x.den, x.num.natAbs - x.den, x.num.natAbs, hd, by omega, by omega,
        (Nat.coprime_sub_self_right hgt.le).mpr hcop.symm, ?_, by omega⟩
      rw [hab]
      ring

/-! ## The stitch -/

/-- **OpenAI's abc is Alpöge's height inequality at `ℚ`.** For `ε > 0` there is `C` with
`absoluteLogHeight x ≤ (1 + ε) (logarithmicRadical x + log |disc ℚ| / 1) + C` for every `x ∈ ℚ ∖ {0, 1}`: the body of
Alpöge's `SharpInequalityAt 1 ε C` at `F = ℚ`, with his definitions. On the abc row: OpenAI's theorem read in Alpöge's
height language; what his statement adds at `ℚ` is the explicit constant. -/
theorem abc_height_rat {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, ∀ x : ℚ, x ≠ 0 → x ≠ 1 →
    absoluteLogHeight x ≤
      (1 + ε) * (logarithmicRadical x + Real.log |(discr ℚ : ℝ)| / (1 : ℕ)) + C := by
  obtain ⟨K, hK0, hK⟩ := conjecture ε hε
  refine ⟨Real.log K, fun x h0 h1 => ?_⟩
  obtain ⟨a, b, c, ha, hb, habc, hcop, hprod, hmax⟩ := exists_triple x h0 h1
  rw [absoluteLogHeight_rat, logarithmicRadical_rat h0 h1, discr_rat, Int.cast_one, abs_one, Real.log_one,
    zero_div, add_zero, ← hprod]
  have hc := hK a b c ha hb (by omega) habc hcop
  have hR : 0 < (OAI.NumberTheory.ABC.radical (a * b * c) : ℝ) := by exact_mod_cast radical_pos _
  have hd : 0 < max x.num.natAbs x.den := lt_of_lt_of_le x.den_pos (le_max_right _ _)
  have h1' : Real.log (max x.num.natAbs x.den : ℕ) ≤ Real.log c :=
    Real.log_le_log (by exact_mod_cast hd) (by exact_mod_cast hmax)
  have h2 : Real.log c ≤ Real.log K + (1 + ε) * Real.log (OAI.NumberTheory.ABC.radical (a * b * c)) := by
    have := Real.log_le_log (by exact_mod_cast (show 0 < c by omega)) hc
    rw [Real.log_mul hK0.ne' (Real.rpow_pos_of_pos hR _).ne', Real.log_rpow hR] at this
    linarith
  linarith

/-- **Alpöge's height inequality at `ℚ` gives OpenAI's abc.** If for every `ε > 0` some `C` bounds
`absoluteLogHeight x ≤ (1 + ε) (logarithmicRadical x + log |disc ℚ| / 1) + C` on `ℚ ∖ {0, 1}`, then OpenAI's
`abc.variants.lt_constant_mul` statement holds: apply it at `x = a/c`. On the abc row: the converse of `abc_height_rat`. -/
theorem abc_of_height_rat
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℚ, x ≠ 0 → x ≠ 1 →
      absoluteLogHeight x ≤ (1 + ε) * (logarithmicRadical x + Real.log |(discr ℚ : ℝ)| / (1 : ℕ)) + C)
    (ε : ℝ) (hε : 0 < ε) : ∃ K : ℝ,
    ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    (c : ℝ) < K * (OAI.NumberTheory.ABC.radical (a * b * c) : ℝ) ^ (1 + ε) := by
  obtain ⟨C, hC⟩ := h ε hε
  refine ⟨Real.exp C + 1, fun a b c ha hb hc hp hs => ?_⟩
  have hac : Nat.Coprime a c := hp (by simp) (by simp) (by omega)
  set x : ℚ := (a : ℚ) / (c : ℚ) with hxdef
  have hcop : Nat.Coprime (a : ℤ).natAbs (c : ℤ).natAbs := by simpa using hac
  have hxnum : x.num = a := by
    have := Rat.num_div_eq_of_coprime (a := (a : ℤ)) (b := (c : ℤ)) (by exact_mod_cast hc) hcop
    simpa [hxdef] using this
  have hxden : (x.den : ℤ) = c := by
    have := Rat.den_div_eq_of_coprime (a := (a : ℤ)) (b := (c : ℤ)) (by exact_mod_cast hc) hcop
    simpa [hxdef] using this
  have hxden' : x.den = c := by exact_mod_cast hxden
  have h0 : x ≠ 0 := by
    rw [hxdef]; exact div_ne_zero (by exact_mod_cast ha.ne') (by exact_mod_cast hc.ne')
  have h1 : x ≠ 1 := by
    rw [hxdef, ne_eq, div_eq_one_iff_eq (by exact_mod_cast hc.ne')]
    exact_mod_cast (show a ≠ c by omega)
  have hb' := hC x h0 h1
  rw [absoluteLogHeight_rat, logarithmicRadical_rat h0 h1, discr_rat, Int.cast_one, abs_one, Real.log_one,
    zero_div, add_zero] at hb'
  have hN : x.num.natAbs * x.den * (x.num - x.den).natAbs = a * b * c := by
    rw [hxnum, hxden']
    have : ((a : ℤ) - c).natAbs = b := by omega
    simp only [Int.natAbs_natCast, this]
    ring
  have hmax : max x.num.natAbs x.den = c := by rw [hxnum, hxden']; simp; omega
  rw [hN, hmax] at hb'
  have hR : 0 < (OAI.NumberTheory.ABC.radical (a * b * c) : ℝ) := by exact_mod_cast radical_pos _
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hle : (c : ℝ) ≤ Real.exp C * (OAI.NumberTheory.ABC.radical (a * b * c) : ℝ) ^ (1 + ε) := by
    rw [← Real.exp_log hcR, ← Real.exp_log (Real.rpow_pos_of_pos hR (1 + ε)), ← Real.exp_add,
      Real.exp_le_exp, Real.log_rpow hR]
    linarith
  have hpos : 0 < (OAI.NumberTheory.ABC.radical (a * b * c) : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos hR _
  linarith

/-- **At `ℚ` the two statements are one.** Alpöge's height inequality at `ℚ` with some constant at every `ε`
(`AbcInequalityFields`' `SharpInequalityAt 1 ε C` read at `F = ℚ`) is equivalent to OpenAI's
`abc.variants.lt_constant_mul` statement, and both hold. On the abc row: the stitch of the two abc statements at `ℚ`. -/
theorem abc_iff_height_rat :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℚ, x ≠ 0 → x ≠ 1 →
      absoluteLogHeight x ≤ (1 + ε) * (logarithmicRadical x + Real.log |(discr ℚ : ℝ)| / (1 : ℕ)) + C) ↔
    (∀ ε : ℝ, 0 < ε → ∃ K : ℝ,
      ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
      (c : ℝ) < K * (OAI.NumberTheory.ABC.radical (a * b * c) : ℝ) ^ (1 + ε)) :=
  ⟨fun h ε hε => abc_of_height_rat h ε hε, fun _ _ hε => abc_height_rat hε⟩

end RH.AbcRow
