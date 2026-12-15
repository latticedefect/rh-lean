-- MOVED from intake/raw/plans_2026-12-12/von_koch/NFLcm.lean@b75b7a677 (whole file, raw).
import Vendor.Whole.Dec12.VonKoch.NFIdealsDefs

/-!
# The `lcm` of the ideals of norm `≤ x` has `log N = ψ_K(x)`

`log_absNorm_lcmIdeal`: the number-field form of `log lcm(1, …, N) = ψ(N)`. The `lcm` takes each nonzero prime `P` to the
largest power with `N(P)^k ≤ x`, so `log N(lcm_x) = Σ_P ⌊log x / log N(P)⌋ log N(P) = ψ_K(x)`.
-/

set_option autoImplicit false

namespace RH.NFIdeals

open NumberField

variable (K : Type) [Field K] [NumberField K]

theorem vonMangoldtK_nonneg (n : ℕ) : 0 ≤ vonMangoldtK K n :=
  finsum_nonneg fun _ => Real.log_natCast_nonneg _

/-- Only the unit ideal has norm `1`. -/
theorem idealCount_one : idealCount K 1 = 1 := by
  rw [idealCount, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => Subtype.ext ?_⟩, ⟨⟨⊤, Ideal.absNorm_top⟩⟩⟩
  rw [Ideal.absNorm_eq_one_iff.mp a.2, Ideal.absNorm_eq_one_iff.mp b.2]

/-- A nonzero prime ideal of `𝓞_K` has norm at least `2`. -/
theorem one_lt_absNorm_of_isPrime {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h0 : P ≠ ⊥) :
    1 < Ideal.absNorm P := by
  have h1 : Ideal.absNorm P ≠ 0 := fun h => h0 (Ideal.absNorm_eq_zero_iff.mp h)
  have h2 : Ideal.absNorm P ≠ 1 := fun h => hP.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  omega

/-- Powers of two distinct nonzero primes of `𝓞_K` are coprime. -/
theorem isCoprime_pow_of_ne {P Q : Ideal (𝓞 K)} (hP : P.IsPrime) (hP0 : P ≠ ⊥) (hQ : Q.IsPrime)
    (hQ0 : Q ≠ ⊥) (hne : P ≠ Q) (a b : ℕ) : IsCoprime (P ^ a) (Q ^ b) :=
  (Ideal.isCoprime_iff_sup_eq.mpr ((hP.isMaximal hP0).coprime_of_ne (hQ.isMaximal hQ0) hne)).pow

/-- For `b ≥ 2` and `n ≥ 1`, the powers `b^k` with `k ≥ 1` in `[1, n]` number `⌊log_b n⌋`. -/
theorem card_filter_pow_eq_log {b n : ℕ} (hb : 1 < b) (hn : n ≠ 0)
    [DecidablePred fun m : ℕ => ∃ k, 1 ≤ k ∧ b ^ k = m] :
    ((Finset.Icc 1 n).filter (fun m => ∃ k, 1 ≤ k ∧ b ^ k = m)).card = Nat.log b n := by
  have h : (Finset.Icc 1 n).filter (fun m => ∃ k, 1 ≤ k ∧ b ^ k = m) =
      (Finset.Icc 1 (Nat.log b n)).image (b ^ ·) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨-, h2⟩, k, hk, rfl⟩
      exact ⟨k, ⟨hk, (Nat.le_log_iff_pow_le hb hn).mpr h2⟩, rfl⟩
    · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
      exact ⟨⟨Nat.one_le_pow _ _ (by omega), (Nat.le_log_iff_pow_le hb hn).mp hk2⟩, k, hk1, rfl⟩
  rw [h, Finset.card_image_of_injective _ (Nat.pow_right_injective hb), Nat.card_Icc]
  omega

/-- **The `lcm` of the ideals of norm `≤ x` has `log N = ψ_K(x)`.** -/
theorem log_absNorm_lcmIdeal (x : ℝ) (hx : 1 ≤ x) :
    Real.log (Ideal.absNorm (lcmIdeal K x)) = psiK K x := by
  classical
  unfold psiK
  set n := ⌊x⌋₊ with hn_def
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hn : n ≠ 0 := by
    have : 1 ≤ n := Nat.le_floor (by simpa using hx)
    omega
  have hle : ∀ m : ℕ, ((m : ℝ) ≤ x ↔ m ≤ n) := fun m => (Nat.le_floor_iff hx0).symm
  have hfin : {P : Ideal (𝓞 K) | P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P ≤ n}.Finite :=
    (Ideal.finite_setOfPred_absNorm_le n).subset fun P hP => hP.2.2
  set S := hfin.toFinset with hS
  have memS : ∀ P, P ∈ S ↔ P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P ≤ n := fun P => by
    simp [S]
  set e : Ideal (𝓞 K) → ℕ := fun P => Nat.log (Ideal.absNorm P) n with he
  have hL_eq : lcmIdeal K x = ∏ P ∈ S, P ^ e P := by
    apply le_antisymm
    · rw [← Ideal.dvd_iff_le]
      apply Finset.prod_dvd_of_coprime
      · intro P hP Q hQ hne
        obtain ⟨hP1, hP2, -⟩ := (memS P).mp hP
        obtain ⟨hQ1, hQ2, -⟩ := (memS Q).mp hQ
        exact isCoprime_pow_of_ne K hP1 hP2 hQ1 hQ2 hne _ _
      · intro P hP
        rw [Ideal.dvd_iff_le]
        apply sInf_le
        obtain ⟨-, hP2, -⟩ := (memS P).mp hP
        refine ⟨pow_ne_zero _ hP2, ?_⟩
        rw [map_pow, hle]
        exact Nat.pow_log_le_self _ hn
    · apply le_sInf
      rintro I ⟨hI0, hIx⟩
      rw [← Ideal.dvd_iff_le]
      have hIn : Ideal.absNorm I ≤ n := (hle _).mp hIx
      have hI0' : Ideal.absNorm I ≠ 0 := fun h => hI0 (Ideal.absNorm_eq_zero_iff.mp h)
      have hprod : (UniqueFactorizationMonoid.normalizedFactors I).prod = I :=
        associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hI0)
      rw [← hprod, Finset.prod_multiset_count]
      apply Finset.prod_dvd_of_coprime
      · intro P hP Q hQ hne
        have hPp := UniqueFactorizationMonoid.prime_of_normalized_factor P
          (Multiset.mem_toFinset.mp hP)
        have hQp := UniqueFactorizationMonoid.prime_of_normalized_factor Q
          (Multiset.mem_toFinset.mp hQ)
        exact isCoprime_pow_of_ne K (Ideal.isPrime_of_prime hPp) hPp.ne_zero
          (Ideal.isPrime_of_prime hQp) hQp.ne_zero hne _ _
      · intro Q hQ
        have hQm := Multiset.mem_toFinset.mp hQ
        have hQp := UniqueFactorizationMonoid.prime_of_normalized_factor Q hQm
        have hQprime : Q.IsPrime := Ideal.isPrime_of_prime hQp
        have hQ0 : Q ≠ ⊥ := hQp.ne_zero
        have hdvd : Q ^ (UniqueFactorizationMonoid.normalizedFactors I).count Q ∣ I := by
          calc Q ^ (UniqueFactorizationMonoid.normalizedFactors I).count Q
              ∣ ∏ m ∈ (UniqueFactorizationMonoid.normalizedFactors I).toFinset,
                  m ^ (UniqueFactorizationMonoid.normalizedFactors I).count m :=
                Finset.dvd_prod_of_mem _ hQ
            _ = I := by rw [← Finset.prod_multiset_count, hprod]
        have hc : Ideal.absNorm Q ^ (UniqueFactorizationMonoid.normalizedFactors I).count Q ≤ n := by
          refine le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hI0') ?_) hIn
          simpa [map_pow] using map_dvd Ideal.absNorm hdvd
        have hc1 : 1 ≤ (UniqueFactorizationMonoid.normalizedFactors I).count Q :=
          Multiset.one_le_count_iff_mem.mpr hQm
        have hQS : Q ∈ S := (memS Q).mpr
          ⟨hQprime, hQ0, le_trans (Nat.le_self_pow (by omega) _) hc⟩
        exact (pow_dvd_pow Q (Nat.le_log_of_pow_le (one_lt_absNorm_of_isPrime K hQprime hQ0) hc)).trans
          (Finset.dvd_prod_of_mem _ hQS)
  have hvm : ∀ m ∈ Finset.Icc 1 n, vonMangoldtK K m = ∑ P ∈ S,
      if ∃ k, 1 ≤ k ∧ Ideal.absNorm P ^ k = m then Real.log (Ideal.absNorm P) else 0 := by
    intro m hm
    rw [vonMangoldtK, finsum_subtype_eq_finsum_cond (f := fun P => Real.log (Ideal.absNorm P)),
      ← Finset.sum_filter]
    apply finsum_cond_eq_sum_of_cond_iff
    intro P _
    simp only [Finset.mem_filter, memS]
    constructor
    · rintro ⟨h1, h2, k, hk, hkm⟩
      refine ⟨⟨h1, h2, ?_⟩, k, hk, hkm⟩
      calc Ideal.absNorm P ≤ Ideal.absNorm P ^ k := Nat.le_self_pow (by omega) _
        _ = m := hkm
        _ ≤ n := (Finset.mem_Icc.mp hm).2
    · rintro ⟨⟨h1, h2, -⟩, k, hk, hkm⟩
      exact ⟨h1, h2, k, hk, hkm⟩
  rw [Finset.sum_congr rfl hvm, Finset.sum_comm, hL_eq, map_prod, Nat.cast_prod, Real.log_prod]
  · apply Finset.sum_congr rfl
    intro P hP
    obtain ⟨hP1, hP2, -⟩ := (memS P).mp hP
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, map_pow, Nat.cast_pow, Real.log_pow,
      card_filter_pow_eq_log (one_lt_absNorm_of_isPrime K hP1 hP2) hn]
  · intro P hP
    obtain ⟨hP1, hP2, -⟩ := (memS P).mp hP
    have := one_lt_absNorm_of_isPrime K hP1 hP2
    rw [map_pow, Nat.cast_pow]
    exact pow_ne_zero _ (by exact_mod_cast (by omega : Ideal.absNorm P ≠ 0))

end RH.NFIdeals
