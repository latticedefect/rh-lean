-- VENDORED from intake/raw/plans_2026-11-19/block4_kernel/KernelBlock4/HalfWidth.lean@b0b596db5 (whole file, sealed as it is; source sha256 9c4fe2f5fdd482f5c835aa38c438e8f838ee9761ebfb9581e317275069648b97): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Vendor.Nov08.Lvl3FarFloor
import Vendor.Nov08.Lvl3HalfWidth
import Vendor.Nov08.Lvl3WindowL2

/-!
# HalfWidth — the half-width `a = halfWidth 4 = log 2` to `4·10⁻¹²⁷`

The level-4 block's entries are power series in `a` whose terms reach about `10⁷⁸` before they cancel, so the kernel needs `a` to
about a hundred digits. `halfWidth 4 = log 4 / 2 = log 2 = log(1 + 1⁻¹)`, between a partial sum of its series in `1/3` and the
same sum plus a geometric tail (the level-3 `sum_le_log_one_add_inv`, `log_one_add_inv_le`, `sLog`, `tLog`, used as they are),
rounded outward to the `2⁻⁴²⁰` grid (`aLo`, `aHi`; constants from `halfwidth4_constants.py`).
-/

namespace RH.LevelFour.KernelBlock

open Finset
open RH.LevelThree.KernelBlock (sLog tLog sLog_cast tLog_cast sum_le_log_one_add_inv log_one_add_inv_le)

def aLo : ℚ := 1876824395609227333012827928779323266191743313097702438946411434594075065122341625559620327432671006135712522364620446458635100 / 2 ^ 420
def aHi : ℚ := 1876824395609227333012827928779323266191743313097702438946411434594075065122341625559620327432671006135712522364620446458635101 / 2 ^ 420

theorem aLo_le_sum : aLo ≤ sLog (1 / 3) 140 := by
  unfold aLo sLog
  decide +kernel

theorem sum_le_aHi : sLog (1 / 3) 140 + tLog (1 / 3) 140 ≤ aHi := by
  unfold aHi sLog tLog
  decide +kernel

theorem halfWidth_four_eq : RiemannHypothesis.WindowL2.halfWidth 4 = Real.log 2 := by
  unfold RiemannHypothesis.WindowL2.halfWidth
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast
  ring

/-- **`a = halfWidth 4 = log 2 ∈ [aLo, aHi]`**, width `4·10⁻¹²⁷`. -/
theorem halfWidth_mem : (aLo : ℝ) ≤ RiemannHypothesis.WindowL2.halfWidth 4 ∧
    RiemannHypothesis.WindowL2.halfWidth 4 ≤ (aHi : ℝ) := by
  have h1 : ((1 / 3 : ℚ) : ℝ) = 1 / (2 * (1 : ℝ) + 1) := by norm_num
  have l1 := sum_le_log_one_add_inv (a := (1 : ℝ)) one_pos 140
  have u1 := log_one_add_inv_le (a := (1 : ℝ)) one_pos 140
  rw [← sLog_cast 1 _ h1] at l1 u1
  rw [← tLog_cast 1 _ h1] at u1
  have e : Real.log (1 + (1 : ℝ)⁻¹) = Real.log 2 := by norm_num
  rw [e] at l1 u1
  rw [halfWidth_four_eq]
  have hlo : ((aLo : ℚ) : ℝ) ≤ ((sLog (1 / 3) 140 : ℚ) : ℝ) := by exact_mod_cast aLo_le_sum
  have hhi : ((sLog (1 / 3) 140 : ℚ) : ℝ) + ((tLog (1 / 3) 140 : ℚ) : ℝ) ≤ ((aHi : ℚ) : ℝ) := by
    have := sum_le_aHi
    have h : (((sLog (1 / 3) 140 + tLog (1 / 3) 140) : ℚ) : ℝ) ≤ ((aHi : ℚ) : ℝ) := by exact_mod_cast this
    push_cast at h
    linarith
  constructor <;> linarith

end RH.LevelFour.KernelBlock
