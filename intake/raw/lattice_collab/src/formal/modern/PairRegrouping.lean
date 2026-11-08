import ShiftedCharacters

open Finset Complex

namespace DesertRoot

/-- The existing cutoff coefficient's pairs are exactly one product fiber
of the actual admissible pairs. -/
theorem rootCutPairs_eq_product_fiber (D : Finset ℕ) (d N k : ℕ) :
    rootCutPairs D d N k =
      (rootAdmissiblePairs D d N).filter (fun ab => ab.1 * ab.2 = k ^ d) := by
  classical
  ext ab
  constructor
  · intro hab
    have h := Finset.mem_filter.mp hab
    have hp := Finset.mem_product.mp h.1
    apply Finset.mem_filter.mpr
    refine ⟨mem_rootAdmissiblePairs.mpr
      ⟨⟨hp.1, h.2.2.1⟩, ⟨hp.2, h.2.2.2⟩, ?_⟩, h.2.1⟩
    intro p
    rw [h.2.1]
    exact Generations.dvd_factorization_pow k d p
  · intro hab
    have h := Finset.mem_filter.mp hab
    obtain ⟨⟨ha, hao⟩, ⟨hb, hbo⟩, _⟩ := mem_rootAdmissiblePairs.mp h.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, h.2, hao, hbo⟩

/-- Every retained positive pair has a unique power-root, in a finite
range justified by the original two factor cuts. -/
theorem admissible_pair_has_root {D : Finset ℕ} {d N : ℕ}
    (hd : 0 < d) {ab : ℕ × ℕ} (hab : ab ∈ rootAdmissiblePairs D d N) :
    ∃ k ∈ Finset.Icc 1 (N * N), ab.1 * ab.2 = k ^ d := by
  obtain ⟨⟨ha, _⟩, ⟨hb, _⟩, hdiv⟩ := mem_rootAdmissiblePairs.mp hab
  obtain ⟨ha1, haN⟩ := Finset.mem_Icc.mp ha
  obtain ⟨hb1, hbN⟩ := Finset.mem_Icc.mp hb
  have hn : ab.1 * ab.2 ≠ 0 := mul_ne_zero (by omega) (by omega)
  obtain ⟨k, hk⟩ := Generations.exists_pow_of_dvd_factorization hn hdiv
  have hk1 : 1 ≤ k := by
    by_contra h
    have hk0 : k = 0 := by omega
    rw [hk0, zero_pow hd.ne'] at hk
    exact hn hk.symm
  refine ⟨k, Finset.mem_Icc.mpr ⟨hk1, ?_⟩, hk.symm⟩
  calc
    k = k ^ 1 := (pow_one k).symm
    _ ≤ k ^ d := Nat.pow_le_pow_right hk1 hd
    _ = ab.1 * ab.2 := hk
    _ ≤ N * N := Nat.mul_le_mul haN hbN

/-- Exact regrouping, with no change to a supplied pair coefficient. -/
theorem sum_admissible_pairs_by_root {D : Finset ℕ} {d : ℕ}
    (hd : 0 < d) (N : ℕ) (f : ℕ × ℕ → ℂ) :
    ∑ ab ∈ rootAdmissiblePairs D d N, f ab =
      ∑ k ∈ Finset.Icc 1 (N * N), ∑ ab ∈ rootCutPairs D d N k, f ab := by
  classical
  symm
  simp_rw [rootCutPairs_eq_product_fiber, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ab hab
  obtain ⟨k, hkMem, hk⟩ := admissible_pair_has_root hd hab
  rw [Finset.sum_eq_single k]
  · simp [hk]
  · intro j _ hj
    rw [if_neg]
    intro heq
    apply hj
    exact Nat.pow_left_injective hd.ne' (heq.symm.trans hk)
  · intro h
    exact (h hkMem).elim

/-- The restored coefficient is the original V120 object, now summed over
every actual admissible pair rather than supplied as an abstract sequence. -/
theorem admissible_pair_clock_sum {D : Finset ℕ} {d : ℕ}
    (hd : 0 < d) (N : ℕ) (s : ℂ) :
    (∑ ab ∈ rootAdmissiblePairs D d N, rootColor D d ab.1 *
        (((ab.1 : ℝ) : ℂ) ^ (-(s / d)) * ((ab.2 : ℝ) : ℂ) ^ (-(s / d)))) =
      ∑ k ∈ Finset.Icc 1 (N * N), rootCutCoefficient D d N k *
        ((k : ℝ) : ℂ) ^ (-s) := by
  rw [sum_admissible_pairs_by_root hd]
  apply Finset.sum_congr rfl
  intro k _
  exact rootCutCoefficient_clock D hd N k s

/-- A nonempty coefficient has the exact support bound k^d<=N^2. -/
theorem rootCutPairs_eq_empty_of_lt {D : Finset ℕ} {d N k : ℕ}
    (hk : N * N < k ^ d) : rootCutPairs D d N k = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro ab hab
  have h := Finset.mem_filter.mp hab
  have hp := Finset.mem_product.mp h.1
  have ha := (Finset.mem_Icc.mp hp.1).2
  have hb := (Finset.mem_Icc.mp hp.2).2
  have hle := Nat.mul_le_mul ha hb
  rw [h.2.1] at hle
  omega

theorem rootCutCoefficient_eq_zero_of_lt {D : Finset ℕ} {d N k : ℕ}
    (hk : N * N < k ^ d) : rootCutCoefficient D d N k = 0 := by
  rw [rootCutCoefficient, rootCutPairs_eq_empty_of_lt hk, Finset.sum_empty]

/-- When the original cutoff is M^d, no coefficient beyond M^2 survives. -/
theorem rootCutCoefficient_pow_cutoff {D : Finset ℕ} {d M k : ℕ}
    (hd : 0 < d) (hk : M * M < k) : rootCutCoefficient D d (M ^ d) k = 0 := by
  apply rootCutCoefficient_eq_zero_of_lt
  rw [← mul_pow]
  exact Nat.pow_lt_pow_left hk hd.ne'

theorem root_coefficient_sum_pow_cutoff {D : Finset ℕ} {d : ℕ}
    (hd : 0 < d) (M : ℕ) (s : ℂ) :
    (∑ k ∈ Finset.Icc 1 (M ^ d * M ^ d), rootCutCoefficient D d (M ^ d) k *
        ((k : ℝ) : ℂ) ^ (-s)) =
      ∑ k ∈ Finset.Icc 1 (M * M), rootCutCoefficient D d (M ^ d) k *
        ((k : ℝ) : ℂ) ^ (-s) := by
  classical
  symm
  apply Finset.sum_subset
  · intro k hk
    have hk' := Finset.mem_Icc.mp hk
    apply Finset.mem_Icc.mpr
    refine ⟨hk'.1, hk'.2.trans ?_⟩
    have hM : M ≤ M ^ d := by
      by_cases h : M = 0
      · simp [h]
      · calc M = M ^ 1 := (pow_one M).symm
             _ ≤ M ^ d := Nat.pow_le_pow_right (by omega) hd
    exact Nat.mul_le_mul hM hM
  · intro k hbig hk
    have hk' : M * M < k := by
      by_contra h
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hbig).1
      exact hk (Finset.mem_Icc.mpr ⟨hk1, by omega⟩)
    rw [rootCutCoefficient_pow_cutoff hd hk', zero_mul]

end DesertRoot
