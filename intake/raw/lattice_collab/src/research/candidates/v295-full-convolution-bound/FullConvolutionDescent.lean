import FullConvolutionSupport

/-! Exact DESCENT for the original V282 reader and the complete lower column. -/

noncomputable section
open Finset ArithmeticFunction

namespace DesertTargetAudit.V295

/-- Removes just the coefficient at one from the truncated inverse product. -/
def tail_E (e : ℕ) : ArithmeticFunction ℝ := F_E e - 1

theorem tail_E_zero_of_le {e n : ℕ} (hn : n ≤ e) : tail_E e n = 0 := by
  change F_E e n - (1 : ArithmeticFunction ℝ) n = 0
  rw [F_E_eq_delta hn, sub_self]

theorem tail_E_eq_of_gt {e n : ℕ} (he : 1 ≤ e) (hn : e < n) :
    tail_E e n = F_E e n := by
  change F_E e n - (1 : ArithmeticFunction ℝ) n = F_E e n
  rw [ArithmeticFunction.one_apply_ne (by omega), sub_zero]

theorem convolution_split (e : ℕ) :
    vonMangoldt * F_E e = vonMangoldt + vonMangoldt * tail_E e := by
  unfold tail_E
  ring

/-- The bijection preserves ordered factor pairs and all Mangoldt indices. -/
theorem tail_reindex {x w : ℝ} (hx : 0 < x) (he : 1 ≤ E x) :
    V282.deltaW x w (fun n => (vonMangoldt * tail_E (E x)) n) =
      ∑ q ∈ Icc 2 (Q x w), vonMangoldt q * lowerColumn x w q := by
  unfold V282.deltaW lowerColumn
  simp_rw [ArithmeticFunction.mul_apply, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij_ne_zero (fun z _ _ => ⟨z.2.1, z.2.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨n, q, m⟩ hz hne
    simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal] at hz
    obtain ⟨hnA, hqm, hn0⟩ := hz
    have hq0 : q ≠ 0 := by
      intro hq
      subst q
      simp at hqm
      exact hn0 hqm.symm
    have hq1 : q ≠ 1 := by
      intro hq
      apply hne
      simp [hq]
    have hmE : E x < m := by
      by_contra h
      apply hne
      simp [tail_E_zero_of_le (Nat.le_of_not_gt h)]
    have hqmA : q * m ∈ V282.blk x w := by rwa [hqm]
    have hb := lower_support_bounds (by omega : 1 ≤ q) hmE hqmA
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by omega, hb.2⟩, ⟨⟨by omega, hb.1⟩, hqmA⟩⟩
  · rintro ⟨n, q, m⟩ hz _ ⟨n', q', m'⟩ hz' _ heq
    have hq : q = q' := congrArg (fun z : Σ _ : ℕ, ℕ => z.1) heq
    have hm : m = m' := congrArg (fun z : Σ _ : ℕ, ℕ => z.2) heq
    subst q'
    subst m'
    simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal] at hz hz'
    have hn : n = n' := hz.2.1.symm.trans hz'.2.1
    subst n'
    rfl
  · rintro ⟨q, m⟩ hz hne
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_Ico] at hz
    obtain ⟨⟨hq2, _⟩, ⟨⟨hmE, _⟩, hqmA⟩⟩ := hz
    have hmGt : E x < m := by omega
    have hqm0 : q * m ≠ 0 := by
      have hp := V282.pos_of_mem_blk hx hqmA
      exact_mod_cast ne_of_gt hp
    refine ⟨⟨q * m, (q, m)⟩, ?_, ?_, rfl⟩
    · simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal]
      exact ⟨hqmA, trivial, hqm0⟩
    · simpa [tail_E_eq_of_gt he hmGt, mul_assoc, mul_left_comm, mul_comm] using hne
  · rintro ⟨n, q, m⟩ hz hne
    simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal] at hz
    have hmE : E x < m := by
      by_contra h
      apply hne
      simp [tail_E_zero_of_le (Nat.le_of_not_gt h)]
    change V282.kW x w n * (vonMangoldt q * tail_E (E x) m) =
      vonMangoldt q * (V282.kW x w (q * m) * F_E (E x) m)
    rw [← hz.2.1, tail_E_eq_of_gt he hmE]
    ring

/-- Exact original-reader descent. It holds for every real width; in particular
it applies to both requested widths 2 and 4 without changing a coefficient. -/
theorem exact_descent {x : ℝ} (w : ℝ) (hx : 256 ≤ x) :
    V282.deltaW x w vonMangoldt +
      ∑ q ∈ Icc 2 (Q x w), vonMangoldt q * lowerColumn x w q = fullWeighted x w := by
  have he : 1 ≤ E x := le_trans (by norm_num) (sixteen_le_E hx)
  have ht := tail_reindex (w := w) (show 0 < x by linarith) he
  unfold fullWeighted
  rw [convolution_split]
  simp only [V282.deltaW, ArithmeticFunction.add_apply, mul_add, Finset.sum_add_distrib]
  change V282.deltaW x w vonMangoldt + _ = V282.deltaW x w vonMangoldt + _
  exact congrArg (fun t : ℝ => V282.deltaW x w vonMangoldt + t) ht.symm

end DesertTargetAudit.V295
