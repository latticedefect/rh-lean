import V304Definitions
import V304Geometry
import V304Dual

/-! V304 aggregate tent test: under an explicit pairwise separation hypothesis
`hsep` on the tents indexed by `evenSquarefree M`, the aggregate `test x M`
satisfies the square-root envelope and the 1/4-Lipschitz bound, hence is
dual admissible; plus the single-tent integer mass bound. Source candidate,
pending compilation and independent review. -/

noncomputable section

open Finset

namespace DesertTargetAudit.V304
open UnequalSplit

/-! ### Uniqueness of the active tent under separation -/

theorem aggregate_unique {x M m k : ℕ} {t : ℝ}
    (hsep : ∀ m ∈ evenSquarefree M, ∀ k ∈ evenSquarefree M, m ≠ k →
      radius x m + radius x k ≤ |(center x m : ℝ) - (center x k : ℝ)|)
    (hm : m ∈ evenSquarefree M) (hk : k ∈ evenSquarefree M)
    (htm : tent x m t ≠ 0) (htk : tent x k t ≠ 0) : m = k := by
  by_contra hne
  have h1 := tent_ne_zero_imp htm
  have h2 := tent_ne_zero_imp htk
  have h3 := hsep m hm k hk hne
  have h4 : |(center x m : ℝ) - (center x k : ℝ)| ≤
      |t - (center x m : ℝ)| + |t - (center x k : ℝ)| := by
    have a1 := abs_sub_le (center x m : ℝ) t (center x k : ℝ)
    have a2 : |(center x m : ℝ) - t| = |t - (center x m : ℝ)| := abs_sub_comm _ _
    linarith
  linarith

theorem aggregate_test_eq_tent {x M m : ℕ} {t : ℝ}
    (hsep : ∀ m ∈ evenSquarefree M, ∀ k ∈ evenSquarefree M, m ≠ k →
      radius x m + radius x k ≤ |(center x m : ℝ) - (center x k : ℝ)|)
    (hm : m ∈ evenSquarefree M) (htm : tent x m t ≠ 0) :
    test x M t = tent x m t := by
  unfold test
  refine Finset.sum_eq_single m ?_ ?_
  · intro k hk hkm
    by_contra hne
    exact hkm (aggregate_unique hsep hk hm hne htm)
  · intro hnot
    exact absurd hm hnot

theorem aggregate_test_eq_zero {x M : ℕ} {t : ℝ}
    (h : ∀ m ∈ evenSquarefree M, tent x m t = 0) : test x M t = 0 := by
  unfold test
  exact Finset.sum_eq_zero h

theorem aggregate_cases (x M : ℕ)
    (hsep : ∀ m ∈ evenSquarefree M, ∀ k ∈ evenSquarefree M, m ≠ k →
      radius x m + radius x k ≤ |(center x m : ℝ) - (center x k : ℝ)|)
    (t : ℝ) :
    (∀ m ∈ evenSquarefree M, tent x m t = 0) ∨
      ∃ m ∈ evenSquarefree M, tent x m t ≠ 0 ∧ test x M t = tent x m t := by
  by_cases h : ∀ m ∈ evenSquarefree M, tent x m t = 0
  · exact Or.inl h
  · push_neg at h
    obtain ⟨m, hm, htm⟩ := h
    exact Or.inr ⟨m, hm, htm, aggregate_test_eq_tent hsep hm htm⟩

/-! ### Envelope -/

theorem aggregate_envelope (x M : ℕ)
    (hsep : ∀ m ∈ evenSquarefree M, ∀ k ∈ evenSquarefree M, m ≠ k →
      radius x m + radius x k ≤ |(center x m : ℝ) - (center x k : ℝ)|)
    (t : ℝ) (_ht : 0 ≤ t) : |test x M t| ≤ Real.sqrt t / 4 := by
  rcases aggregate_cases x M hsep t with h | ⟨m, -, -, heq⟩
  · rw [aggregate_test_eq_zero h, abs_zero]
    exact div_nonneg (Real.sqrt_nonneg t) (by norm_num)
  · rw [heq]
    exact abs_tent_le_sqrt x m t

/-! ### Gap bound for one tent -/

theorem aggregate_tent_le_gap (x m : ℕ) (t : ℝ) :
    |tent x m t| ≤ max (radius x m - |t - (center x m : ℝ)|) 0 / 4 := by
  have hw0 : 0 ≤ max (radius x m - |t - (center x m : ℝ)|) 0 := le_max_right _ _
  have heq : tent x m t =
      -V295.muAF m * (max (radius x m - |t - (center x m : ℝ)|) 0 / 4) := by
    unfold tent
    ring
  rw [heq, abs_mul, abs_neg,
    abs_of_nonneg (by linarith :
      (0 : ℝ) ≤ max (radius x m - |t - (center x m : ℝ)|) 0 / 4)]
  have hμ : |V295.muAF m| ≤ 1 := abs_mu_le_one m
  calc
    |V295.muAF m| * (max (radius x m - |t - (center x m : ℝ)|) 0 / 4)
        ≤ 1 * (max (radius x m - |t - (center x m : ℝ)|) 0 / 4) :=
          mul_le_mul_of_nonneg_right hμ (by linarith)
    _ = max (radius x m - |t - (center x m : ℝ)|) 0 / 4 := one_mul _

theorem aggregate_tent_le_of_ne {x m : ℕ} {t : ℝ} (h : tent x m t ≠ 0) :
    |tent x m t| ≤ (radius x m - |t - (center x m : ℝ)|) / 4 := by
  have hpos := tent_ne_zero_imp h
  have hg := aggregate_tent_le_gap x m t
  rwa [max_eq_left (by linarith : (0 : ℝ) ≤ radius x m - |t - (center x m : ℝ)|)] at hg

/-! ### Lipschitz bound -/

theorem aggregate_lipschitz (x M : ℕ)
    (hsep : ∀ m ∈ evenSquarefree M, ∀ k ∈ evenSquarefree M, m ≠ k →
      radius x m + radius x k ≤ |(center x m : ℝ) - (center x k : ℝ)|)
    (s t : ℝ) : |test x M s - test x M t| ≤ |s - t| / 4 := by
  rcases aggregate_cases x M hsep s with hs | ⟨m, hm, hms, hsm⟩ <;>
    rcases aggregate_cases x M hsep t with ht | ⟨k, hk, hkt, htk⟩
  · rw [aggregate_test_eq_zero hs, aggregate_test_eq_zero ht, sub_zero, abs_zero]
    exact div_nonneg (abs_nonneg _) (by norm_num)
  · have e : test x M s - test x M t = tent x k s - tent x k t := by
      rw [aggregate_test_eq_zero hs, htk, hs k hk]
    rw [e]
    exact abs_tent_sub_le x k s t
  · have e : test x M s - test x M t = tent x m s - tent x m t := by
      rw [hsm, aggregate_test_eq_zero ht, ht m hm]
    rw [e]
    exact abs_tent_sub_le x m s t
  · by_cases hmk : m = k
    · rw [hsm, htk, hmk]
      exact abs_tent_sub_le x k s t
    · have h1 := aggregate_tent_le_of_ne hms
      have h2 := aggregate_tent_le_of_ne hkt
      have h3 := hsep m hm k hk hmk
      have h4 : |(center x m : ℝ) - (center x k : ℝ)| ≤
          |s - (center x m : ℝ)| + |s - t| + |t - (center x k : ℝ)| := by
        have a1 := abs_sub_le (center x m : ℝ) s (center x k : ℝ)
        have a2 := abs_sub_le s t (center x k : ℝ)
        have a3 : |(center x m : ℝ) - s| = |s - (center x m : ℝ)| := abs_sub_comm _ _
        linarith
      have h5 : |tent x m s - tent x k t| ≤ |tent x m s| + |tent x k t| := by
        have h6 := abs_add_le (tent x m s) (-(tent x k t))
        rwa [← sub_eq_add_neg, abs_neg] at h6
      rw [hsm, htk]
      linarith

/-! ### Dual admissibility of the aggregate -/

theorem aggregate_dualAdmissible (x M : ℕ)
    (hsep : ∀ m ∈ evenSquarefree M, ∀ k ∈ evenSquarefree M, m ≠ k →
      radius x m + radius x k ≤ |(center x m : ℝ) - (center x k : ℝ)|) :
    DualAdmissible (test x M) :=
  dualAdmissible_of_bounds (test x M) (test_zero x M)
    (fun s t _ _ => aggregate_lipschitz x M hsep s t)
    (fun t ht => aggregate_envelope x M hsep t ht)

/-! ### Integer mass of one tent -/

theorem aggregate_radius_sq (x m : ℕ) :
    radius x m ^ 2 = (center x m : ℝ) / 64 := by
  unfold radius
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  norm_num

theorem tent_mass_le (x m L : ℕ) (hr : 1 ≤ radius x m) :
    ∑ n ∈ Icc 1 L, |tent x m (n : ℝ)| ≤ 5 * (center x m : ℝ) / 256 := by
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = ⌈radius x m⌉₊ := ⟨_, rfl⟩
  have hr0 : 0 ≤ radius x m := radius_nonneg x m
  have hRlt : (R : ℝ) < radius x m + 1 := by
    rw [hR]
    exact Nat.ceil_lt_add_one hr0
  have hrR : radius x m ≤ (R : ℝ) := by
    rw [hR]
    exact Nat.le_ceil _
  have hsupp : ∀ n : ℕ, tent x m (n : ℝ) ≠ 0 →
      n ∈ Icc (center x m - R) (center x m + R) := by
    intro n hn
    have hb := abs_lt.mp (tent_ne_zero_imp hn)
    have h1 : (n : ℝ) < (center x m : ℝ) + (R : ℝ) := by linarith [hb.2]
    have h2 : (center x m : ℝ) < (n : ℝ) + (R : ℝ) := by linarith [hb.1]
    have h1' : n < center x m + R := by exact_mod_cast h1
    have h2' : center x m < n + R := by exact_mod_cast h2
    rw [Finset.mem_Icc]
    omega
  have hsum1 : ∑ n ∈ Icc 1 L, |tent x m (n : ℝ)| =
      ∑ n ∈ (Icc 1 L).filter (fun n => n ∈ Icc (center x m - R) (center x m + R)),
        |tent x m (n : ℝ)| := by
    symm
    apply Finset.sum_filter_of_ne
    intro n _ hn
    exact hsupp n (abs_ne_zero.mp hn)
  have hsum2 :
      ∑ n ∈ (Icc 1 L).filter (fun n => n ∈ Icc (center x m - R) (center x m + R)),
        |tent x m (n : ℝ)| ≤
      ∑ n ∈ Icc (center x m - R) (center x m + R), |tent x m (n : ℝ)| := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      exact (Finset.mem_filter.mp hn).2
    · intro n _ _
      exact abs_nonneg _
  have hsum3 : ∑ n ∈ Icc (center x m - R) (center x m + R), |tent x m (n : ℝ)| ≤
      ((Icc (center x m - R) (center x m + R)).card : ℝ) * (radius x m / 4) := by
    have h := Finset.sum_le_card_nsmul (Icc (center x m - R) (center x m + R))
      (fun n : ℕ => |tent x m (n : ℝ)|) (radius x m / 4)
      (fun n _ => abs_tent_le_radius x m n)
    rw [nsmul_eq_mul] at h
    exact h
  have hcardN : (Icc (center x m - R) (center x m + R)).card ≤ 2 * R + 1 := by
    rw [Nat.card_Icc]
    omega
  have hcard : ((Icc (center x m - R) (center x m + R)).card : ℝ) ≤ 2 * (R : ℝ) + 1 := by
    have hc : ((Icc (center x m - R) (center x m + R)).card : ℝ) ≤
        ((2 * R + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hcardN
    have he : ((2 * R + 1 : ℕ) : ℝ) = 2 * (R : ℝ) + 1 := by norm_num
    linarith
  have hN : ((Icc (center x m - R) (center x m + R)).card : ℝ) ≤ 5 * radius x m := by
    linarith
  have hfin : ((Icc (center x m - R) (center x m + R)).card : ℝ) * (radius x m / 4) ≤
      5 * radius x m * (radius x m / 4) :=
    mul_le_mul_of_nonneg_right hN (by linarith)
  have heq : 5 * radius x m * (radius x m / 4) = 5 * (center x m : ℝ) / 256 := by
    have h : 5 * radius x m * (radius x m / 4) = 5 * radius x m ^ 2 / 4 := by ring
    rw [h, aggregate_radius_sq]
    ring
  rw [hsum1]
  exact hsum2.trans (hsum3.trans (hfin.trans heq.le))

end DesertTargetAudit.V304
