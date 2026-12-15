-- MOVED from intake/raw/plans_2026-12-12/von_koch/NFConv.lean@b75b7a677 (whole file, raw).
import Vendor.Whole.Dec12.VonKoch.NFIdealsDefs

/-!
# Unique factorization of ideals as a Dirichlet convolution

`idealCount_mul_log`: `a(n) log n = Σ_{d ∣ n} Λ_K(d) a(n/d)`, i.e. `−ζ_K'/ζ_K = Σ Λ_K(n) n^{−s}`. Each ideal `I` of norm `n`
has `log N(I) = Σ_{P^k ∣ I, k ≥ 1} log N(P)`, and the ideals of norm `n` divisible by `P^k` are `P^k J` with `N(J) = n / N(P)^k`.
-/

set_option autoImplicit false

namespace RH.NFIdeals

open NumberField

variable (K : Type) [Field K] [NumberField K]

/-- `a(m)` is the size of the finite set of ideals of norm `m`: the counts the convolution sums. -/
lemma idealCount_eq_card (m : ℕ) :
    idealCount K m = (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) m).toFinset.card := by
  rw [← Set.ncard_eq_toFinset_card _ (Ideal.finite_setOfPred_absNorm_eq m), ← Nat.card_coe_set_eq]
  rfl

/-- A nonzero prime ideal has norm at least `2`: each `d` is `N(P)^k` for at most one `k`. -/
lemma two_le_absNorm {P : Ideal (𝓞 K)} (hP : P.IsPrime) (hP0 : P ≠ ⊥) : 2 ≤ Ideal.absNorm P := by
  have h0 : Ideal.absNorm P ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
  have h1 : Ideal.absNorm P ≠ 1 := by rw [Ne, Ideal.absNorm_eq_one_iff]; exact hP.ne_top
  omega

open Classical in
/-- The ideals of norm `n` divisible by a nonzero `J` are the `J * I'` with `N(I') = n / N(J)`, and there are none
when `N(J) ∤ n`: the count of `a(n/d)` in the convolution. -/
lemma card_filter_dvd (n : ℕ) {J : Ideal (𝓞 K)} (hJ : J ≠ ⊥) :
    ((Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset.filter (J ∣ ·)).card =
      if Ideal.absNorm J ∣ n then idealCount K (n / Ideal.absNorm J) else 0 := by
  classical
  have hJn : 0 < Ideal.absNorm J := Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff])
  have hJ0 : J ≠ 0 := hJ
  split_ifs with h
  · rw [idealCount_eq_card]
    symm
    refine Finset.card_nbij (J * ·) ?_ ?_ ?_
    · intro I hI
      simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_coe] at hI ⊢
      refine ⟨?_, dvd_mul_right J I⟩
      rw [map_mul, hI, Nat.mul_div_cancel' h]
    · intro I₁ _ I₂ _ h12
      exact mul_left_cancel₀ hJ0 h12
    · intro I hI
      simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hI
      obtain ⟨hIn, c, rfl⟩ := hI
      refine ⟨c, ?_, rfl⟩
      simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
      rw [map_mul] at hIn
      rw [← hIn, Nat.mul_div_cancel_left _ hJn]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro I hI hJI
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hI
    exact h (hI ▸ map_dvd Ideal.absNorm hJI)

open UniqueFactorizationMonoid Classical in
/-- For `N(I) = n ≠ 0`, `log n = Σ_P Σ_{1 ≤ k ≤ n, P^k ∣ I} log N(P)` over the nonzero primes of norm `≤ n`: the
factorization `I = ∏ P^{v_P(I)}` with `v_P(I) = #{k ≥ 1 : P^k ∣ I}`, read through the multiplicative norm. -/
lemma log_eq_sum (n : ℕ) (hn : n ≠ 0) {I : Ideal (𝓞 K)} (hI : Ideal.absNorm I = n) :
    Real.log n = ∑ P ∈ (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) n).toFinset.filter
        (fun P => P.IsPrime ∧ P ≠ ⊥),
      ∑ k ∈ Finset.Icc 1 n, if P ^ k ∣ I then Real.log (Ideal.absNorm P) else 0 := by
  classical
  have hI0 : I ≠ ⊥ := by rw [Ne, ← Ideal.absNorm_eq_zero_iff, hI]; exact hn
  have hcount : ∀ P ∈ (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) n).toFinset.filter
      (fun P => P.IsPrime ∧ P ≠ ⊥),
      (∑ k ∈ Finset.Icc 1 n, if P ^ k ∣ I then Real.log (Ideal.absNorm P) else 0) =
        (normalizedFactors I).count P * Real.log (Ideal.absNorm P) := by
    intro P hP
    obtain ⟨-, hPp, hP0⟩ := Finset.mem_filter.1 hP
    have hirr : Irreducible P := (Ideal.prime_of_isPrime hP0 hPp).irreducible
    have hdvd : ∀ k : ℕ, P ^ k ∣ I ↔ k ≤ (normalizedFactors I).count P := by
      intro k
      rw [pow_dvd_iff_le_emultiplicity, emultiplicity_eq_count_normalizedFactors hirr hI0, normalize_eq,
        Nat.cast_le]
    have hle : (normalizedFactors I).count P ≤ n := by
      set c := (normalizedFactors I).count P
      have h1 : Ideal.absNorm P ^ c ∣ n := by
        rw [← hI, ← map_pow]; exact map_dvd Ideal.absNorm ((hdvd c).2 le_rfl)
      have h2 : Ideal.absNorm P ^ c ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h1
      have h3 : 2 ^ c ≤ Ideal.absNorm P ^ c := Nat.pow_le_pow_left (two_le_absNorm K hPp hP0) c
      have h4 : c < 2 ^ c := Nat.lt_two_pow_self
      omega
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have : (Finset.Icc 1 n).filter (fun k => P ^ k ∣ I) = Finset.Icc 1 ((normalizedFactors I).count P) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, hdvd]
      omega
    rw [this, Nat.card_Icc, Nat.add_sub_cancel]
  rw [Finset.sum_congr rfl hcount]
  have hprod : (n : ℝ) = ∏ P ∈ (normalizedFactors I).toFinset,
      ((Ideal.absNorm P : ℕ) : ℝ) ^ (normalizedFactors I).count P := by
    rw [← hI]
    conv_lhs => rw [← Ideal.prod_normalizedFactors_eq_self hI0]
    rw [map_multiset_prod, Finset.prod_multiset_map_count]
    push_cast
    rfl
  have hsub : (normalizedFactors I).toFinset ⊆ (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) n).toFinset.filter
      (fun P => P.IsPrime ∧ P ≠ ⊥) := by
    intro P hP
    rw [Multiset.mem_toFinset] at hP
    have hP' := (Ideal.mem_normalizedFactors_iff hI0).1 hP
    have hP0 : P ≠ ⊥ := (prime_of_normalized_factor P hP).ne_zero
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨?_, hP'.1, hP0⟩
    rw [← hI]
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero (hI ▸ hn)) (Ideal.absNorm_dvd_absNorm_of_le hP'.2)
  rw [← Finset.sum_subset hsub, hprod, Real.log_prod]
  · refine Finset.sum_congr rfl (fun P _ => ?_)
    rw [Real.log_pow]
  · intro P hP
    rw [Multiset.mem_toFinset] at hP
    have hP0 : P ≠ ⊥ := (prime_of_normalized_factor P hP).ne_zero
    have : Ideal.absNorm P ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 this)
  · intro P _ hP
    rw [Multiset.mem_toFinset] at hP
    rw [Multiset.count_eq_zero.2 hP]
    simp

open Classical in
/-- For `d ∣ n ≠ 0`, `Λ_K(d) = Σ_P Σ_{1 ≤ k ≤ n, N(P)^k = d} log N(P)` over the nonzero primes of norm `≤ n`: the
finite form of `vonMangoldtK` the convolution regroups by `d = N(P)^k`. -/
lemma vonMangoldtK_eq_sum (n : ℕ) (hn : n ≠ 0) {d : ℕ} (hd : d ∣ n) :
    vonMangoldtK K d = ∑ P ∈ (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) n).toFinset.filter
        (fun P => P.IsPrime ∧ P ≠ ⊥),
      ∑ k ∈ Finset.Icc 1 n, if Ideal.absNorm P ^ k = d then Real.log (Ideal.absNorm P) else 0 := by
  classical
  have hdn : d ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd
  unfold vonMangoldtK
  rw [finsum_subtype_eq_finsum_cond (f := fun P : Ideal (𝓞 K) => Real.log (Ideal.absNorm P : ℝ)),
    finsum_cond_eq_sum_of_cond_iff _
    (t := (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) n).toFinset.filter
      (fun P => P.IsPrime ∧ P ≠ ⊥ ∧ ∃ k, 1 ≤ k ∧ Ideal.absNorm P ^ k = d))]
  · rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun P _ => ?_)
    by_cases hP : P.IsPrime ∧ P ≠ ⊥
    · have h2 := two_le_absNorm K hP.1 hP.2
      rw [if_pos hP]
      by_cases hk : ∃ k, 1 ≤ k ∧ Ideal.absNorm P ^ k = d
      · obtain ⟨k₀, hk₀, hk₀d⟩ := hk
        rw [if_pos ⟨hP.1, hP.2, k₀, hk₀, hk₀d⟩]
        have hk₀n : k₀ ≤ n := by
          have : 2 ^ k₀ ≤ Ideal.absNorm P ^ k₀ := Nat.pow_le_pow_left h2 k₀
          have : k₀ < 2 ^ k₀ := Nat.lt_two_pow_self
          omega
        rw [Finset.sum_eq_single k₀]
        · rw [if_pos hk₀d]
        · intro k _ hk
          rw [if_neg]
          intro h
          exact hk (Nat.pow_right_injective h2 (h.trans hk₀d.symm))
        · intro h
          exact absurd (Finset.mem_Icc.2 ⟨hk₀, hk₀n⟩) h
      · rw [if_neg (fun h => hk h.2.2), Finset.sum_eq_zero]
        intro k hk'
        rw [if_neg]
        intro h
        exact hk ⟨k, (Finset.mem_Icc.1 hk').1, h⟩
    · rw [if_neg hP, if_neg (fun h => hP ⟨h.1, h.2.1⟩)]
  · intro P _
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hPp, hP0, k, hk, hkd⟩
      refine ⟨?_, hPp, hP0, k, hk, hkd⟩
      calc Ideal.absNorm P = Ideal.absNorm P ^ 1 := (pow_one _).symm
        _ ≤ Ideal.absNorm P ^ k := Nat.pow_le_pow_right (by have := two_le_absNorm K hPp hP0; omega) hk
        _ = d := hkd
        _ ≤ n := hdn
    · exact fun h => h.2

/-- **Unique factorization as a convolution**: `a(n) log n = Σ_{d ∣ n} Λ_K(d) a(n/d)`. -/
theorem idealCount_mul_log (n : ℕ) :
    (idealCount K n : ℝ) * Real.log n = ∑ d ∈ n.divisors, vonMangoldtK K d * idealCount K (n / d) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn0 : n ≠ 0 := hn.ne'
  have hL : (idealCount K n : ℝ) * Real.log n =
      ∑ P ∈ (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) n).toFinset.filter (fun P => P.IsPrime ∧ P ≠ ⊥),
        ∑ k ∈ Finset.Icc 1 n, Real.log (Ideal.absNorm P) *
          (if Ideal.absNorm P ^ k ∣ n then (idealCount K (n / Ideal.absNorm P ^ k) : ℝ) else 0) := by
    rw [idealCount_eq_card, ← nsmul_eq_mul, ← Finset.sum_const]
    rw [Finset.sum_congr rfl (fun I hI => log_eq_sum K n hn0 (by rw [Set.Finite.mem_toFinset] at hI; exact hI))]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun P hP => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hP' := (Finset.mem_filter.1 hP).2
    have hP0 : P ≠ 0 := hP'.2
    have hPk : P ^ k ≠ ⊥ := pow_ne_zero _ hP0
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_filter_dvd K n hPk, map_pow, mul_comm]
    split_ifs <;> simp
  rw [hL]
  symm
  rw [Finset.sum_congr rfl (fun d hd => by rw [vonMangoldtK_eq_sum K n hn0 (Nat.dvd_of_mem_divisors hd)])]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun P _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  by_cases h : Ideal.absNorm P ^ k ∣ n
  · rw [if_pos (Nat.mem_divisors.2 ⟨h, hn0⟩), if_pos h]
  · rw [if_neg (fun h' => h (Nat.dvd_of_mem_divisors h')), if_neg h, mul_zero]

end RH.NFIdeals
