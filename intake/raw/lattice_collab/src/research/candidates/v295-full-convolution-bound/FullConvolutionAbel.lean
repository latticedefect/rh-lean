import FullConvolutionPrefixes

/-! Finite summation by parts with both boundary terms retained. -/
noncomputable section
open Finset ArithmeticFunction
namespace DesertTargetAudit.V295

theorem abel_abs_le (f g : ℕ → ℝ) {m n : ℕ} (hmn : m < n) {B : ℝ}
    (hG : ∀ j ≤ n, |∑ i ∈ range j, g i| ≤ B) :
    |∑ i ∈ Ico m n, f i * g i| ≤
      B * (|f (n - 1)| + |f m| + ∑ i ∈ Ico m (n - 1), |f (i + 1) - f i|) := by
  have hid := Finset.sum_Ico_by_parts f g hmn
  simp only [smul_eq_mul] at hid
  rw [hid]
  calc
    _ ≤ |f (n - 1) * ∑ i ∈ range n, g i| + |f m * ∑ i ∈ range m, g i| +
        |∑ i ∈ Ico m (n - 1), (f (i + 1) - f i) * ∑ j ∈ range (i + 1), g j| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ |f (n - 1)| * B + |f m| * B +
        ∑ i ∈ Ico m (n - 1), |f (i + 1) - f i| * B := by
      apply add_le_add
      · apply add_le_add <;> rw [abs_mul]
        · exact mul_le_mul_of_nonneg_left (hG n le_rfl) (abs_nonneg _)
        · exact mul_le_mul_of_nonneg_left (hG m hmn.le) (abs_nonneg _)
      · apply (Finset.abs_sum_le_sum_abs _ _).trans
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hG (i + 1) (by have := mem_Ico.mp hi; omega)) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; ring

theorem antitone_variation (f : ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n)
    (hf : AntitoneOn f (Set.Icc m n)) :
    (∑ i ∈ Ico m n, |f (i + 1) - f i|) = f m - f n := by
  have he : ∀ i ∈ Ico m n, |f (i + 1) - f i| = -(f (i + 1) - f i) := by
    intro i hi
    have hi' := mem_Ico.mp hi
    exact abs_of_nonpos (sub_nonpos.mpr (hf ⟨hi'.1, hi'.2.le⟩ ⟨by omega, by omega⟩ (by omega)))
  rw [Finset.sum_congr rfl he, Finset.sum_neg_distrib, Finset.sum_Ico_sub _ hmn]
  ring

theorem abel_antitone_abs_le (f g : ℕ → ℝ) {m n : ℕ} {B κ : ℝ}
    (hB : 0 ≤ B) (hκ : 0 ≤ κ)
    (hG : ∀ j ≤ n, |∑ i ∈ range j, g i| ≤ B)
    (hf : AntitoneOn f (Set.Icc m (n - 1)))
    (hbound : ∀ i ∈ Ico m n, |f i| ≤ κ) :
    |∑ i ∈ Ico m n, f i * g i| ≤ 4 * B * κ := by
  by_cases hmn : m < n
  · have hm : m ∈ Ico m n := mem_Ico.mpr ⟨le_rfl, hmn⟩
    have hn : n - 1 ∈ Ico m n := mem_Ico.mpr ⟨by omega, by omega⟩
    have hb := abel_abs_le f g hmn hG
    rw [antitone_variation f (by omega) hf] at hb
    have hmB := hbound m hm
    have hnB := hbound (n - 1) hn
    have hv : |f (n - 1)| + |f m| + (f m - f (n - 1)) ≤ 4 * κ := by
      have hm' := (abs_le.mp hmB).2
      have hn' := (abs_le.mp hnB).1
      linarith
    exact hb.trans ((mul_le_mul_of_nonneg_left hv hB).trans_eq (by ring))
  · rw [Ico_eq_empty_of_le (by omega), sum_empty, abs_zero]
    positivity

theorem product_variation (f l : ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n)
    {κ L ell : ℝ} (hκ : 0 ≤ κ) (hL : 0 ≤ L)
    (hf : AntitoneOn f (Set.Icc m n)) (hl : MonotoneOn l (Set.Icc m n))
    (hfb : ∀ i ∈ Icc m n, |f i| ≤ κ)
    (hlb : ∀ i ∈ Icc m n, 0 ≤ l i ∧ l i ≤ L)
    (hspan : l n - l m ≤ ell) :
    (∑ i ∈ Ico m n, |f (i + 1) * l (i + 1) - f i * l i|) ≤
      2 * κ * L + κ * ell := by
  have hs : (∑ i ∈ Ico m n, |f (i + 1) * l (i + 1) - f i * l i|) ≤
      ∑ i ∈ Ico m n, ((-(f (i + 1) - f i)) * L + κ * (l (i + 1) - l i)) := by
    apply Finset.sum_le_sum
    intro i hi
    have hi' := mem_Ico.mp hi
    have hi0 : i ∈ Icc m n := mem_Icc.mpr ⟨hi'.1, hi'.2.le⟩
    have hi1 : i + 1 ∈ Icc m n := mem_Icc.mpr ⟨by omega, by omega⟩
    have hfd : f (i + 1) ≤ f i := hf (mem_Icc.mp hi0) (mem_Icc.mp hi1) (by omega)
    have hld : l i ≤ l (i + 1) := hl (mem_Icc.mp hi0) (mem_Icc.mp hi1) (by omega)
    calc
      _ = |(f (i + 1) - f i) * l i + f (i + 1) * (l (i + 1) - l i)| := by congr 1; ring
      _ ≤ |(f (i + 1) - f i) * l i| + |f (i + 1) * (l (i + 1) - l i)| := abs_add_le _ _
      _ = (-(f (i + 1) - f i)) * l i + |f (i + 1)| * (l (i + 1) - l i) := by
        rw [abs_mul, abs_mul, abs_of_nonpos (sub_nonpos.mpr hfd),
          abs_of_nonneg (hlb i hi0).1, abs_of_nonneg (sub_nonneg.mpr hld)]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hlb i hi0).2 (by linarith))
        (mul_le_mul_of_nonneg_right (hfb (i + 1) hi1) (by linarith))
  have ht : (∑ i ∈ Ico m n, ((-(f (i + 1) - f i)) * L + κ * (l (i + 1) - l i))) =
      (f m - f n) * L + κ * (l n - l m) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_neg_distrib, Finset.sum_Ico_sub _ hmn, Finset.sum_Ico_sub _ hmn]
    ring
  rw [ht] at hs
  have hfm := (abs_le.mp (hfb m (mem_Icc.mpr ⟨le_rfl, hmn⟩))).2
  have hfn := (abs_le.mp (hfb n (mem_Icc.mpr ⟨hmn, le_rfl⟩))).1
  calc
    _ ≤ (f m - f n) * L + κ * (l n - l m) := hs
    _ ≤ (2 * κ) * L + κ * ell := add_le_add
      (mul_le_mul_of_nonneg_right (by linarith) hL) (mul_le_mul_of_nonneg_left hspan hκ)
    _ = _ := by ring

end DesertTargetAudit.V295
