-- MOVED from intake/raw/plans_2026-11-05/hammer/Regroup.lean@b75b7a677 (whole file, raw).
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

-- Intake (not built), 2026-11-05: scratch file work_hammer/Regroup.lean of the hammer session (Tom: "hammer in lean",
-- "there is some pretty big stuff there...", "Yes, intake them"), laid under namespace RH.Plans.Hammer.Regroup; `#print axioms` lines dropped.

namespace RH.Plans.Hammer.Regroup

open ArithmeticFunction Finset

lemma vonMangoldt_eq_double_sum {M n : ℕ} (hn1 : 1 ≤ n) (hnM : n ≤ M) :
    Λ n = ∑ p ∈ (Icc 1 M).filter Nat.Prime, ∑ k ∈ Icc 1 M, if p ^ k = n then Real.log p else 0 := by
  by_cases h : IsPrimePow n
  · obtain ⟨p₀, k₀, hp₀, hk₀, rfl⟩ := h
    have hp₀' : p₀.Prime := Nat.prime_iff.mpr hp₀
    have hp₀2 := hp₀'.two_le
    have hle : p₀ ≤ p₀ ^ k₀ := Nat.le_self_pow hk₀.ne' p₀
    have hkle : k₀ ≤ M := le_trans (Nat.lt_pow_self (by omega)).le hnM
    rw [vonMangoldt_apply_pow hk₀.ne', vonMangoldt_apply_prime hp₀']
    rw [sum_eq_single p₀]
    · rw [sum_eq_single k₀]
      · simp
      · intro k _ hk
        rw [if_neg]
        intro heq
        exact hk (Nat.pow_right_injective hp₀2 heq)
      · intro hk; exact absurd (mem_Icc.mpr ⟨hk₀, hkle⟩) hk
    · intro p hp hne
      refine sum_eq_zero fun k hk => ?_
      rw [if_neg]
      intro heq
      have hpP : p.Prime := (mem_filter.mp hp).2
      have hk1 : k ≠ 0 := by have := (mem_Icc.mp hk).1; omega
      have hdvd : p ∣ p₀ ^ k₀ := heq ▸ dvd_pow_self p hk1
      exact hne ((Nat.prime_dvd_prime_iff_eq hpP hp₀').mp (hpP.dvd_of_dvd_pow hdvd))
    · intro hp
      exact absurd (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp₀'.one_lt.le, le_trans hle hnM⟩, hp₀'⟩) hp
  · rw [vonMangoldt_eq_zero_iff.mpr h]
    symm
    refine sum_eq_zero fun p hp => sum_eq_zero fun k hk => ?_
    rw [if_neg]
    intro heq
    have hpP : p.Prime := (mem_filter.mp hp).2
    have hk1 : 0 < k := (mem_Icc.mp hk).1
    exact h ⟨p, k, Nat.prime_iff.mp hpP, hk1, heq⟩

/-- **The von Mangoldt sum regrouped by primes**: `Σ_{n ≤ M} Λ(n) F(n) = Σ_{p ≤ M} Σ_{k} [p^k ≤ M] log p · F(p^k)`. -/
lemma vonMangoldt_regroup (M : ℕ) (F : ℕ → ℝ) :
    ∑ n ∈ Icc 1 M, Λ n * F n =
      ∑ p ∈ (Icc 1 M).filter Nat.Prime, ∑ k ∈ Icc 1 M, if p ^ k ≤ M then Real.log p * F (p ^ k) else 0 := by
  have h1 : ∀ n ∈ Icc 1 M, Λ n * F n =
      ∑ p ∈ (Icc 1 M).filter Nat.Prime, ∑ k ∈ Icc 1 M, if p ^ k = n then Real.log p * F n else 0 := by
    intro n hn
    rw [vonMangoldt_eq_double_sum (mem_Icc.mp hn).1 (mem_Icc.mp hn).2, sum_mul]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  have hpP : p.Prime := (mem_filter.mp hp).2
  have h1le : 1 ≤ p ^ k := Nat.one_le_pow _ _ hpP.pos
  have : ∀ n ∈ Icc 1 M, (if p ^ k = n then Real.log p * F n else 0) =
      if p ^ k = n then Real.log p * F (p ^ k) else 0 := by
    intro n _; split_ifs with h <;> simp [h]
  rw [sum_congr rfl this, sum_ite_eq]
  simp only [mem_Icc, h1le, true_and]

end RH.Plans.Hammer.Regroup
