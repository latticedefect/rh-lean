-- VENDORED from intake/raw/plans_2026-11-08/level_three/kernel_block/KernelBlock/HalfWidth.lean@9fa08b72 (whole file; commit 9fa08b72, the kernel check of the 70 x 70 block, module HalfWidth): the module laid out at Gate A as Plans.Nov08.Lvl3HalfWidth, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit50. Do not edit; regenerate.
import Vendor.Nov08.Lvl3FarFloor
import Vendor.Nov08.Lvl3WindowL2

/-!
# HalfWidth — the half-width `a = log(7/2)/2` to `6·10⁻⁶⁷`

The block's entries are power series in `a` whose terms cancel by about `10⁴⁰`, so the kernel needs `a` to about sixty digits.
`log(7/2) = log 2 + log(7/4) = log(1 + 1⁻¹) + log(1 + (4/3)⁻¹)`, each between a partial sum of its series and the same sum plus a
geometric tail (`FarFloor.sum_le_log_one_add_inv`, `FarFloor.log_one_add_inv_le`); the two sums are rounded outward to the
`2⁻²²⁰` grid (`aLo`, `aHi`; constants from `halfwidth_constants.py`).
-/

namespace RH.LevelThree.KernelBlock

open Finset

/-- `Σ_{k<K} 2/(2k+1) · x^{2k+1}`. -/
def sLog (x : ℚ) (K : ℕ) : ℚ := ∑ k ∈ range K, 2 * (1 / (2 * (k : ℚ) + 1)) * x ^ (2 * k + 1)

/-- The geometric tail `2/(2K+1) · x^{2K+1}/(1 − x²)`. -/
def tLog (x : ℚ) (K : ℕ) : ℚ := 2 * (1 / (2 * (K : ℚ) + 1)) * x ^ (2 * K + 1) / (1 - x ^ 2)

def aLo : ℚ := 1055450713038013698644718764357784781624682440042196856169480503707 / 2 ^ 220
def aHi : ℚ := 1055450713038013698644718764357784781624682440042196856169480503708 / 2 ^ 220

theorem aLo_le_sum : aLo ≤ (sLog (1 / 3) 70 + sLog (3 / 11) 60) / 2 := by
  unfold aLo sLog
  decide +kernel

theorem sum_le_aHi : (sLog (1 / 3) 70 + tLog (1 / 3) 70 + sLog (3 / 11) 60 + tLog (3 / 11) 60) / 2 ≤ aHi := by
  unfold aHi sLog tLog
  decide +kernel

theorem sLog_cast (a : ℝ) (q : ℚ) (hq : ((q : ℚ) : ℝ) = 1 / (2 * a + 1)) (K : ℕ) :
    ((sLog q K : ℚ) : ℝ) = ∑ k ∈ range K, (2 : ℝ) * (1 / (2 * k + 1)) * (1 / (2 * a + 1)) ^ (2 * k + 1) := by
  unfold sLog
  push_cast
  rw [hq]

theorem tLog_cast (a : ℝ) (q : ℚ) (hq : ((q : ℚ) : ℝ) = 1 / (2 * a + 1)) (K : ℕ) :
    ((tLog q K : ℚ) : ℝ) = 2 * (1 / (2 * (K : ℝ) + 1)) * (1 / (2 * a + 1)) ^ (2 * K + 1) / (1 - (1 / (2 * a + 1)) ^ 2) := by
  unfold tLog
  push_cast
  rw [hq]

/-- **`a = log(7/2)/2 ∈ [aLo, aHi]`**, width `6·10⁻⁶⁷`. -/
theorem halfWidth_mem : (aLo : ℝ) ≤ RiemannHypothesis.WindowL2.halfWidth (7 / 2) ∧
    RiemannHypothesis.WindowL2.halfWidth (7 / 2) ≤ (aHi : ℝ) := by
  have hlog : Real.log (7 / 2) = Real.log (1 + (1 : ℝ)⁻¹) + Real.log (1 + (4 / 3 : ℝ)⁻¹) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have h1 : ((1 / 3 : ℚ) : ℝ) = 1 / (2 * (1 : ℝ) + 1) := by norm_num
  have h2 : ((3 / 11 : ℚ) : ℝ) = 1 / (2 * (4 / 3 : ℝ) + 1) := by norm_num
  have l1 := sum_le_log_one_add_inv (a := (1 : ℝ)) one_pos 70
  have u1 := log_one_add_inv_le (a := (1 : ℝ)) one_pos 70
  have l2 := sum_le_log_one_add_inv (a := (4 / 3 : ℝ)) (by norm_num) 60
  have u2 := log_one_add_inv_le (a := (4 / 3 : ℝ)) (by norm_num) 60
  rw [← sLog_cast 1 _ h1] at l1 u1
  rw [← tLog_cast 1 _ h1] at u1
  rw [← sLog_cast (4 / 3) _ h2] at l2 u2
  rw [← tLog_cast (4 / 3) _ h2] at u2
  have hlo : ((aLo : ℚ) : ℝ) ≤ ((sLog (1 / 3) 70 : ℚ) : ℝ) / 2 + ((sLog (3 / 11) 60 : ℚ) : ℝ) / 2 := by
    have := aLo_le_sum
    have h : ((aLo : ℚ) : ℝ) ≤ (((sLog (1 / 3) 70 + sLog (3 / 11) 60) / 2 : ℚ) : ℝ) := by exact_mod_cast this
    push_cast at h
    linarith
  have hhi : ((sLog (1 / 3) 70 : ℚ) : ℝ) / 2 + ((tLog (1 / 3) 70 : ℚ) : ℝ) / 2 + ((sLog (3 / 11) 60 : ℚ) : ℝ) / 2
      + ((tLog (3 / 11) 60 : ℚ) : ℝ) / 2 ≤ ((aHi : ℚ) : ℝ) := by
    have := sum_le_aHi
    have h : (((sLog (1 / 3) 70 + tLog (1 / 3) 70 + sLog (3 / 11) 60 + tLog (3 / 11) 60) / 2 : ℚ) : ℝ) ≤ ((aHi : ℚ) : ℝ) := by
      exact_mod_cast this
    push_cast at h
    linarith
  unfold RiemannHypothesis.WindowL2.halfWidth
  rw [hlog]
  constructor <;> linarith

end RH.LevelThree.KernelBlock
