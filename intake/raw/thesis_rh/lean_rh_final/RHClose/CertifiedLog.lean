import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Brick 4a: two-sided certified enclosures of logarithms

For `r ≥ 1` and `x = (r−1)/(r+1)`, `log r = 2∑ₖ x^{2k+1}/(2k+1)` with nonnegative terms, so a partial sum is a lower
bound (`log_ge_artanh`, as in mo271/Zeta5 `Apery/EnergyConst.lean`), and the tail is at most the geometric majorant
`2x^{2m+1}/((2m+1)(1−x²))` (`log_le_artanh`). Instances: `log 2` from `x = 1/3`, `log(400/299)` from `x = 101/699`, and
`a = log(2.99)/2 = log 2 − ½ log(400/299)`, each to better than `10⁻¹⁵`.

Reuse: `Real.hasSum_log_sub_log_of_abs_lt_one`, `hasSum_geometric_of_lt_one`, `sum_add_tsum_nat_add`.
Shown search: two-sided artanh bounds — none in the five trees; mo271 has the lower bound only.
-/

namespace RHClose.CertifiedLog

open Finset

/-- The artanh partial sum `2∑_{k<m} x^{2k+1}/(2k+1)`. -/
noncomputable def artanhSum (x : ℝ) (m : ℕ) : ℝ :=
  2 * ∑ k ∈ range m, (1 / (2 * (k : ℝ) + 1)) * x ^ (2 * k + 1)

theorem hasSum_log {r : ℝ} (hr : 1 ≤ r) :
    HasSum (fun k : ℕ => 2 * ((1 / (2 * (k : ℝ) + 1)) * ((r - 1) / (r + 1)) ^ (2 * k + 1)))
      (Real.log r) := by
  set x : ℝ := (r - 1) / (r + 1) with hx
  have hr0 : 0 < r + 1 := by linarith
  have hx0 : 0 ≤ x := div_nonneg (by linarith) hr0.le
  have hx1 : x < 1 := by rw [hx, div_lt_one hr0]; linarith
  have habs : |x| < 1 := by rw [abs_of_nonneg hx0]; exact hx1
  have hsum := Real.hasSum_log_sub_log_of_abs_lt_one habs
  have hr' : (1 + x) / (1 - x) = r := by rw [hx]; field_simp; ring
  have hlog : Real.log (1 + x) - Real.log (1 - x) = Real.log r := by
    rw [← Real.log_div (by linarith) (by linarith), hr']
  rw [hlog] at hsum
  convert hsum using 1
  ext k; ring

theorem log_ge_artanh {r : ℝ} (hr : 1 ≤ r) (m : ℕ) :
    artanhSum ((r - 1) / (r + 1)) m ≤ Real.log r := by
  have hx0 : 0 ≤ (r - 1) / (r + 1) := div_nonneg (by linarith) (by linarith)
  have key := sum_le_hasSum (range m) (fun k _ => by positivity) (hasSum_log hr)
  unfold artanhSum; rw [Finset.mul_sum]; exact key

theorem log_le_artanh {r : ℝ} (hr : 1 ≤ r) (m : ℕ) :
    Real.log r ≤ artanhSum ((r - 1) / (r + 1)) m +
      2 / (2 * (m : ℝ) + 1) * ((r - 1) / (r + 1)) ^ (2 * m + 1) /
        (1 - ((r - 1) / (r + 1)) ^ 2) := by
  set x : ℝ := (r - 1) / (r + 1) with hx
  have hr0 : 0 < r + 1 := by linarith
  have hx0 : 0 ≤ x := div_nonneg (by linarith) hr0.le
  have hx1 : x < 1 := by rw [hx, div_lt_one hr0]; linarith
  have hx2 : x ^ 2 < 1 := by nlinarith
  set f : ℕ → ℝ := fun k => 2 * ((1 / (2 * (k : ℝ) + 1)) * x ^ (2 * k + 1)) with hf
  have hs := hasSum_log hr
  rw [← hx] at hs
  have hsplit := (hs.summable.sum_add_tsum_nat_add m)
  rw [hs.tsum_eq] at hsplit
  have hg : HasSum (fun k : ℕ => 2 / (2 * (m : ℝ) + 1) * x ^ (2 * m + 1) * (x ^ 2) ^ k)
      (2 / (2 * (m : ℝ) + 1) * x ^ (2 * m + 1) / (1 - x ^ 2)) := by
    have := (hasSum_geometric_of_lt_one (sq_nonneg x) hx2).mul_left
      (2 / (2 * (m : ℝ) + 1) * x ^ (2 * m + 1))
    simpa [div_eq_mul_inv] using this
  have hpos : 0 ≤ 2 / (2 * (m : ℝ) + 1) * x ^ (2 * m + 1) / (1 - x ^ 2) :=
    div_nonneg (by positivity) (by linarith)
  have htail : ∑' k, 2 * ((1 / (2 * ((k + m : ℕ) : ℝ) + 1)) * x ^ (2 * (k + m) + 1)) ≤
      2 / (2 * (m : ℝ) + 1) * x ^ (2 * m + 1) / (1 - x ^ 2) := by
    refine tsum_le_of_sum_le' hpos fun s => ?_
    calc ∑ k ∈ s, 2 * ((1 / (2 * ((k + m : ℕ) : ℝ) + 1)) * x ^ (2 * (k + m) + 1))
        ≤ ∑ k ∈ s, 2 / (2 * (m : ℝ) + 1) * x ^ (2 * m + 1) * (x ^ 2) ^ k := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hk : (1 / (2 * ((k + m : ℕ) : ℝ) + 1)) ≤ 1 / (2 * (m : ℝ) + 1) := by
            apply one_div_le_one_div_of_le (by positivity)
            push_cast; linarith [(k.cast_nonneg : (0:ℝ) ≤ k)]
          have hp : x ^ (2 * (k + m) + 1) = x ^ (2 * m + 1) * (x ^ 2) ^ k := by
            rw [← pow_mul]; ring_nf
          rw [hp]
          have hX : 0 ≤ x ^ (2 * m + 1) * (x ^ 2) ^ k := by positivity
          calc 2 * (1 / (2 * ((k + m : ℕ) : ℝ) + 1) * (x ^ (2 * m + 1) * (x ^ 2) ^ k))
              ≤ 2 * (1 / (2 * (m : ℝ) + 1) * (x ^ (2 * m + 1) * (x ^ 2) ^ k)) := by
                have := mul_le_mul_of_nonneg_right hk hX; linarith
            _ = 2 / (2 * (m : ℝ) + 1) * x ^ (2 * m + 1) * (x ^ 2) ^ k := by ring
      _ ≤ _ := sum_le_hasSum s (fun k _ => by positivity) hg
  unfold artanhSum
  rw [Finset.mul_sum]
  linarith [hsplit]

/-! ## Instances -/

/-- `log 2` to better than `10⁻¹⁵` (`x = 1/3`, 16 terms). -/
theorem log_two_mem :
    artanhSum (1 / 3) 16 ≤ Real.log 2 ∧
      Real.log 2 ≤ artanhSum (1 / 3) 16 + 2 / 33 * (1 / 3) ^ 33 / (1 - (1 / 3) ^ 2) := by
  have h1 := log_ge_artanh (r := 2) (by norm_num) 16
  have h2 := log_le_artanh (r := 2) (by norm_num) 16
  norm_num at h1 h2 ⊢
  exact ⟨h1, h2⟩

/-- `log(400/299)` to better than `10⁻¹⁵` (`x = 101/699`, 9 terms). -/
theorem log_400_299_mem :
    artanhSum (101 / 699) 9 ≤ Real.log (400 / 299) ∧
      Real.log (400 / 299) ≤ artanhSum (101 / 699) 9 +
        2 / 19 * (101 / 699) ^ 19 / (1 - (101 / 699) ^ 2) := by
  have h1 := log_ge_artanh (r := 400 / 299) (by norm_num) 9
  have h2 := log_le_artanh (r := 400 / 299) (by norm_num) 9
  norm_num at h1 h2 ⊢
  exact ⟨h1, h2⟩

/-- `log(2.99) = 2 log 2 − log(400/299)`. -/
theorem log_299_eq : Real.log (299 / 100) = 2 * Real.log 2 - Real.log (400 / 299) := by
  rw [show (299 / 100 : ℝ) = 2 ^ 2 / (400 / 299) by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  push_cast; ring

end RHClose.CertifiedLog

#print axioms RHClose.CertifiedLog.log_ge_artanh
#print axioms RHClose.CertifiedLog.log_le_artanh
#print axioms RHClose.CertifiedLog.log_two_mem
#print axioms RHClose.CertifiedLog.log_400_299_mem
#print axioms RHClose.CertifiedLog.log_299_eq
