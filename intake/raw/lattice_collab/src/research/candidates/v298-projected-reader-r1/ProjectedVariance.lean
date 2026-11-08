import ProjectedReader

/-! Source-only quantitative variance candidate. The same literal left and
right subblocks as the paper are retained. Splitting at the midpoint of their
log gap bounds one whole subblock; it avoids a pair-sum expansion.
This module is included in the source-only progressive compilation plan.
-/
noncomputable section
open Finset
namespace DesertTargetAudit.V298

def leftQuarter (x : ℝ) : Finset ℕ := Ico ⌈x⌉₊ ⌈5 * x / 4⌉₊
def rightQuarter (x : ℝ) : Finset ℕ := Ico ⌈7 * x / 4⌉₊ ⌈2 * x⌉₊

theorem real_Ico_card_lower {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    b - a - 1 ≤ ((Ico ⌈a⌉₊ ⌈b⌉₊).card : ℝ) := by
  rw [Nat.card_Ico, Nat.cast_sub (Nat.ceil_mono hab)]
  have hl := Nat.le_ceil b
  have hu := Nat.ceil_lt_add_one ha
  linarith

theorem leftQuarter_card {x : ℝ} (hx : 256 ≤ x) :
    x / 8 ≤ ((leftQuarter x).card : ℝ) := by
  have h := real_Ico_card_lower (a := x) (b := 5 * x / 4)
    (by linarith) (by linarith)
  change x / 8 ≤ ((Ico ⌈x⌉₊ ⌈5 * x / 4⌉₊).card : ℝ)
  linarith

theorem rightQuarter_card {x : ℝ} (hx : 256 ≤ x) :
    x / 8 ≤ ((rightQuarter x).card : ℝ) := by
  have h := real_Ico_card_lower (a := 7 * x / 4) (b := 2 * x)
    (by linarith) (by linarith)
  change x / 8 ≤ ((Ico ⌈7 * x / 4⌉₊ ⌈2 * x⌉₊).card : ℝ)
  linarith

theorem mem_leftQuarter (x : ℝ) (n : ℕ) :
    n ∈ leftQuarter x ↔ x ≤ n ∧ (n : ℝ) < 5 * x / 4 := by
  simp only [leftQuarter, Finset.mem_Ico, Nat.ceil_le, Nat.lt_ceil]

theorem mem_rightQuarter (x : ℝ) (n : ℕ) :
    n ∈ rightQuarter x ↔ 7 * x / 4 ≤ n ∧ (n : ℝ) < 2 * x := by
  simp only [rightQuarter, Finset.mem_Ico, Nat.ceil_le, Nat.lt_ceil]

theorem leftQuarter_subset {x w : ℝ} (hx : 0 ≤ x) (hw : 2 ≤ w) :
    leftQuarter x ⊆ V282.blk x w := by
  intro n hn
  obtain ⟨hl, hu⟩ := (mem_leftQuarter x n).mp hn
  apply (V282.mem_blk x w n).mpr
  have hwidth := mul_le_mul_of_nonneg_right hw hx
  exact ⟨hl, by linarith⟩

theorem rightQuarter_subset {x w : ℝ} (hx : 0 ≤ x) (hw : 2 ≤ w) :
    rightQuarter x ⊆ V282.blk x w := by
  intro n hn
  obtain ⟨hl, hu⟩ := (mem_rightQuarter x n).mp hn
  apply (V282.mem_blk x w n).mpr
  have hwidth := mul_le_mul_of_nonneg_right hw hx
  exact ⟨by linarith, by linarith⟩

theorem quarter_log_gap {x : ℝ} (hx : 0 < x) :
    Real.log (7 * x / 4) - Real.log (5 * x / 4) = Real.log (7 / 5 : ℝ) := by
  rw [← Real.log_div (by positivity) (by positivity)]
  congr 1
  field_simp

theorem variance_ge_of_subset {x w : ℝ} (S : Finset ℕ) (hS : S ⊆ V282.blk x w)
    (c : ℝ) (hc : ∀ n ∈ S, c ≤ (ell x w n)^2) :
    (S.card : ℝ) * c ≤ variance x w := by
  calc
    _ = ∑ n ∈ S, c := by simp
    _ ≤ ∑ n ∈ S, (ell x w n)^2 := Finset.sum_le_sum hc
    _ ≤ variance x w := Finset.sum_le_sum_of_subset_of_nonneg hS
      (fun _ _ _ => sq_nonneg _)

/-- The paper's deliberately loose uniform lower bound, at every real parent. -/
theorem variance_lower {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    x * (Real.log (7 / 5 : ℝ))^2 / 256 ≤ variance x w := by
  have hx0 : 0 < x := by linarith
  have hw2 : 2 ≤ w := by rcases hw with rfl | rfl <;> norm_num
  let γ : ℝ := Real.log (7 / 5 : ℝ)
  have hγ : 0 < γ := Real.log_pos (by norm_num)
  have hgap := quarter_log_gap hx0
  change Real.log (7 * x / 4) - Real.log (5 * x / 4) = γ at hgap
  have hgoal : x * γ^2 / 32 ≤ variance x w := by
    by_cases hm : logMean x w ≤ (Real.log (5 * x / 4) + Real.log (7 * x / 4)) / 2
    · have he : ∀ n ∈ rightQuarter x, γ^2 / 4 ≤ (ell x w n)^2 := by
        intro n hn
        have hn' := (mem_rightQuarter x n).mp hn
        have hl := Real.log_le_log (by positivity : 0 < 7 * x / 4) hn'.1
        have hd : γ / 2 ≤ ell x w n := by dsimp [ell]; linarith
        have hp : 0 ≤ (ell x w n - γ / 2) * (ell x w n + γ / 2) :=
          mul_nonneg (by linarith) (by linarith)
        nlinarith
      have hv := variance_ge_of_subset (rightQuarter x)
        (rightQuarter_subset hx0.le hw2) (γ^2 / 4) he
      have hc := mul_le_mul_of_nonneg_right (rightQuarter_card hx) (sq_nonneg γ)
      nlinarith
    · have he : ∀ n ∈ leftQuarter x, γ^2 / 4 ≤ (ell x w n)^2 := by
        intro n hn
        have hn' := (mem_leftQuarter x n).mp hn
        have hn0 : 0 < (n : ℝ) := hx0.trans_le hn'.1
        have hl := Real.log_le_log hn0 hn'.2.le
        have hd : ell x w n ≤ -γ / 2 := by dsimp [ell]; linarith
        have hp : 0 ≤ (-(ell x w n) - γ / 2) * (-(ell x w n) + γ / 2) :=
          mul_nonneg (by linarith) (by linarith)
        nlinarith
      have hv := variance_ge_of_subset (leftQuarter x)
        (leftQuarter_subset hx0.le hw2) (γ^2 / 4) he
      have hc := mul_le_mul_of_nonneg_right (leftQuarter_card hx) (sq_nonneg γ)
      nlinarith
  have hnonneg := mul_nonneg hx0.le (sq_nonneg γ)
  change x * γ^2 / 256 ≤ variance x w
  linarith

end DesertTargetAudit.V298
