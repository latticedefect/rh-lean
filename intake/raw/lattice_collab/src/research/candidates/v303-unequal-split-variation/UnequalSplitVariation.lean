import UnequalSplitEuclidean

/-! V303 finite zero-sum prefix expansion and variation representation.
Source proposal: pending the root's central compilation and independent review.
The expansion and representation are pointwise on every natural index. -/

noncomputable section

open Finset

namespace DesertTargetAudit.UnequalSplit

/-- Telescoping with the orientation used by the prefix expansion. -/
theorem sum_Ico_backward_difference (f : ℕ → ℝ) {n N : ℕ} (hnN : n ≤ N) :
    ∑ a ∈ Ico n N, (f a - f (a + 1)) = f n - f N := by
  have h := Finset.sum_Ico_sub f hnN
  rw [Finset.sum_sub_distrib] at h ⊢
  linarith

/-- The exact endpoint term in finite summation by parts. -/
theorem sum_Icc_eq_endpoint_add_weighted_difference (f : ℕ → ℝ)
    {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Icc 1 N, f n = (N : ℝ) * f N +
      ∑ a ∈ Ico 1 N, (a : ℝ) * (f a - f (a + 1)) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1) f,
        Finset.sum_Ico_succ_top hN
          (fun a => (a : ℝ) * (f a - f (a + 1))), ih]
      push_cast
      ring

/-- Exact prefix expansion, including zero and every index beyond the support. -/
theorem supported_prefix_expansion {N : ℕ} (f : ℕ → ℝ)
    (hsupp : ∀ n, n = 0 ∨ N < n → f n = 0) (n : ℕ) :
    f n = f N * prefixInd N n +
      ∑ a ∈ Ico 1 N, (f a - f (a + 1)) * prefixInd a n := by
  by_cases hn0 : n = 0
  · subst n
    simp [hsupp 0 (Or.inl rfl)]
  by_cases hNn : N < n
  · rw [hsupp n (Or.inr hNn), prefixInd_of_gt hNn, mul_zero, zero_add]
    symm
    apply Finset.sum_eq_zero
    intro a ha
    have haN := (mem_Ico.mp ha).2
    rw [prefixInd_of_gt (by omega : a < n), mul_zero]
  have hn1 : 1 ≤ n := by omega
  have hnN : n ≤ N := by omega
  have hsub : Ico n N ⊆ Ico 1 N := by
    intro a ha
    obtain ⟨hna, haN⟩ := mem_Ico.mp ha
    exact mem_Ico.mpr ⟨hn1.trans hna, haN⟩
  have hsum :
      (∑ a ∈ Ico 1 N, (f a - f (a + 1)) * prefixInd a n) =
        ∑ a ∈ Ico n N, (f a - f (a + 1)) := by
    calc
      _ = ∑ a ∈ Ico n N, (f a - f (a + 1)) * prefixInd a n := by
        symm
        apply Finset.sum_subset hsub
        intro a ha hnot
        have haN := (mem_Ico.mp ha).2
        have han : a < n := by
          by_contra h
          exact hnot (mem_Ico.mpr ⟨by omega, haN⟩)
        rw [prefixInd_of_gt han, mul_zero]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [prefixInd_eq_one hn1 (mem_Ico.mp ha).1, mul_one]
  rw [prefixInd_eq_one hn1 hnN, mul_one, hsum,
    sum_Ico_backward_difference f hnN]
  ring

/-- The zero total cancels the endpoint term, giving centered prefixes on all indices.
The empty internal interval when `N = 1` is included. -/
theorem zero_sum_centeredPrefix_expansion {N : ℕ} (f : ℕ → ℝ)
    (hN : 1 ≤ N) (hsupp : ∀ n, n = 0 ∨ N < n → f n = 0)
    (hsum : ∑ n ∈ Icc 1 N, f n = 0) (n : ℕ) :
    f n = ∑ a ∈ Ico 1 N, (f a - f (a + 1)) * centeredPrefix N a n := by
  have hNr : (N : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : N ≠ 0)
  have hmass := sum_Icc_eq_endpoint_add_weighted_difference f hN
  rw [hsum] at hmass
  have hcoefficient :
      (∑ a ∈ Ico 1 N, (f a - f (a + 1)) * ((a : ℝ) / (N : ℝ))) = -f N := by
    calc
      _ = (∑ a ∈ Ico 1 N, (a : ℝ) * (f a - f (a + 1))) / (N : ℝ) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ = -f N := by
        apply (div_eq_iff hNr).mpr
        nlinarith [hmass]
  have hcenter :
      (∑ a ∈ Ico 1 N, (f a - f (a + 1)) * centeredPrefix N a n) =
        (∑ a ∈ Ico 1 N, (f a - f (a + 1)) * prefixInd a n) -
          (∑ a ∈ Ico 1 N, (f a - f (a + 1)) * ((a : ℝ) / (N : ℝ))) *
            prefixInd N n := by
    simp only [centeredPrefix, mul_sub, Finset.sum_sub_distrib,
      Finset.sum_mul, mul_assoc]
  calc
    f n = f N * prefixInd N n +
        ∑ a ∈ Ico 1 N, (f a - f (a + 1)) * prefixInd a n :=
      supported_prefix_expansion f hsupp n
    _ = _ := by rw [hcenter, hcoefficient]; ring

/-- The prefix representation charges only the internal variation. -/
theorem zero_sum_repBounded_internalVariation {N : ℕ} (f : ℕ → ℝ)
    (hN : 1 ≤ N) (hsupp : ∀ n, n = 0 ∨ N < n → f n = 0)
    (hsum : ∑ n ∈ Icc 1 N, f n = 0) :
    RepBounded N
      (4 * Real.sqrt (N : ℝ) * ∑ a ∈ Ico 1 N, |f (a + 1) - f a|) f := by
  have hrep : RepBounded N
      (∑ a ∈ Ico 1 N, |f a - f (a + 1)| * (4 * Real.sqrt (N : ℝ)))
      (fun n => ∑ a ∈ Ico 1 N,
        (f a - f (a + 1)) * centeredPrefix N a n) := by
    apply RepBounded.finset_sum
    intro a ha
    exact RepBounded.smul (f a - f (a + 1))
      (centeredPrefix_repBounded hN (mem_Ico.mp ha).2.le)
  have hcost :
      (∑ a ∈ Ico 1 N, |f a - f (a + 1)| * (4 * Real.sqrt (N : ℝ))) =
        4 * Real.sqrt (N : ℝ) * ∑ a ∈ Ico 1 N, |f (a + 1) - f a| := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [abs_sub_comm (f a) (f (a + 1))]
    ring
  exact (hrep.mono_bound (le_of_eq hcost)).congr
    (fun n => (zero_sum_centeredPrefix_expansion f hN hsupp hsum n).symm)

/-- A convenient weakening retaining the full variation, including support jumps. -/
theorem zero_sum_repBounded_totalVariation {N : ℕ} (f : ℕ → ℝ)
    (hN : 1 ≤ N) (hsupp : ∀ n, n = 0 ∨ N < n → f n = 0)
    (hsum : ∑ n ∈ Icc 1 N, f n = 0) :
    RepBounded N (4 * Real.sqrt (N : ℝ) * totalVariation (N + 1) f) f := by
  have hvariation :
      (∑ a ∈ Ico 1 N, |f (a + 1) - f a|) ≤ totalVariation (N + 1) f := by
    unfold totalVariation
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro a ha
      exact mem_range.mpr ((mem_Ico.mp ha).2.trans (Nat.lt_succ_self N))
    · intro a _ _
      exact abs_nonneg _
  exact (zero_sum_repBounded_internalVariation f hN hsupp hsum).mono_bound
    (mul_le_mul_of_nonneg_left hvariation (by positivity))

end DesertTargetAudit.UnequalSplit
