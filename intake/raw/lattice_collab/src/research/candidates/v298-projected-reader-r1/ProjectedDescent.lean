import ProjectedReader
import ProjectedArithmetic
import FullConvolutionSupport

/-! V298 source-only: complete projected lower column and exact descent.
The factor-pair reindexing is adapted from the accepted V295 source; it does
not use a cancellation estimate. All von Mangoldt weights remain literal.
-/
noncomputable section
open Finset ArithmeticFunction
namespace DesertTargetAudit.V298

def lowerColumn (x w : ℝ) (q : ℕ) : ℝ :=
  ∑ m ∈ Ico (V295.E x + 1) ⌈w * x⌉₊ with q * m ∈ V282.blk x w,
    ktilde x w (q * m) * P_E (V295.E x) m

def fullWeighted (x w : ℝ) : ℝ :=
  Dtilde x w (fun n => (vonMangoldt * P_E (V295.E x)) n)

/-- The bijection preserves ordered factor pairs and all Mangoldt indices. -/
theorem tail_reindex {x w : ℝ} (hx : 0 < x) (he : 1 ≤ V295.E x) :
    Dtilde x w (fun n => (vonMangoldt * tail_E (V295.E x)) n) =
      ∑ q ∈ Icc 2 (V295.Q x w), vonMangoldt q * lowerColumn x w q := by
  unfold Dtilde lowerColumn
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
    have hmE : V295.E x < m := by
      by_contra h
      apply hne
      simp [tail_E_zero_of_le (Nat.le_of_not_gt h)]
    have hqmA : q * m ∈ V282.blk x w := by rwa [hqm]
    have hb := V295.lower_support_bounds (by omega : 1 ≤ q) hmE hqmA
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
    have hmGt : V295.E x < m := by omega
    have hqm0 : q * m ≠ 0 := by
      have hp := V282.pos_of_mem_blk hx hqmA
      exact_mod_cast ne_of_gt hp
    refine ⟨⟨q * m, (q, m)⟩, ?_, ?_, rfl⟩
    · simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal]
      exact ⟨hqmA, trivial, hqm0⟩
    · simpa [tail_E_eq_of_gt he hmGt, mul_assoc, mul_left_comm, mul_comm] using hne
  · rintro ⟨n, q, m⟩ hz hne
    simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal] at hz
    have hmE : V295.E x < m := by
      by_contra h
      apply hne
      simp [tail_E_zero_of_le (Nat.le_of_not_gt h)]
    change ktilde x w n * (vonMangoldt q * tail_E (V295.E x) m) =
      vonMangoldt q * (ktilde x w (q * m) * P_E (V295.E x) m)
    rw [← hz.2.1, tail_E_eq_of_gt he hmE]
    ring

/-- Exact projected-reader descent. It holds for every real width; in particular
it applies to both requested widths 2 and 4 without changing a coefficient. -/
theorem exact_descent {x : ℝ} (w : ℝ) (hx : 256 ≤ x) :
    Dtilde x w vonMangoldt +
      ∑ q ∈ Icc 2 (V295.Q x w), vonMangoldt q * lowerColumn x w q = fullWeighted x w := by
  have he : 1 ≤ V295.E x := le_trans (by norm_num) (V295.sixteen_le_E hx)
  have ht := tail_reindex (w := w) (show 0 < x by linarith) he
  unfold fullWeighted
  rw [convolution_split]
  simp only [Dtilde, ArithmeticFunction.add_apply, mul_add, Finset.sum_add_distrib]
  change Dtilde x w vonMangoldt + _ = Dtilde x w vonMangoldt + _
  exact congrArg (fun t : ℝ => Dtilde x w vonMangoldt + t) ht.symm


/-- Both vanished moments leave the original Lambda-1 coefficient intact. -/
theorem exact_descent_centered {x : ℝ} (w : ℝ) (hx : 256 ≤ x) :
    Dtilde x w V282.f +
      ∑ q ∈ Icc 2 (V295.Q x w), vonMangoldt q * lowerColumn x w q =
        fullWeighted x w := by
  rw [Dtilde_f_eq_vonMangoldt w (by linarith)]
  exact exact_descent w hx

end DesertTargetAudit.V298
