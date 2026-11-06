-- VENDORED from intake/raw/plans_2026-11-05/hammer/WidenTwoTail.lean@c7492c41 (whole file; commit c7492c41, K2 >= 0.02 for tau >= 24): the module laid out at Gate A as Plans.Nov05.Hammer.WidenTwoTail, minus the
-- declarations frozen in ['Def_RH_Widen_WidenTwoTail'], namespaces {'RH.Plans.Hammer': 'RH.Hammer', 'SonnetGrind.SquareWave': 'RH.SquareWave'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit36. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_CC
import Theorems.Thm_RH_Thesis_CC_archKernel_ge_partial
import Theorems.Thm_RH_Thesis_CC_archKernel_zero_gt2
import Theorems.Thm_RH_ArchEnclosure_archKernel_mono
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.Def_RH_Widen_WidenTwoTail

-- Intake (not built), 2026-11-05: scratch file work_hammer/WidenTwoTail.lean of the hammer session (Tom: "hammer in lean",
-- "scratch pad is dangerous intake is our layer"), laid under namespace RH.Hammer.WidenTwoTail; `#print axioms` lines dropped.

namespace RH.Hammer.WidenTwoTail

open RH.Thesis RH.Thesis.CC




lemma partial_24_vendored : (6.4 : ℝ) ≤ ∑ n ∈ Finset.range 20, termK n 24 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, termK]
  norm_num

lemma k_24_vendored : (1.01 : ℝ) ≤ archKernel 24 := by
  have := archKernel_ge_partial 24 20
  have := archKernel_zero_gt2
  linarith [partial_24_vendored]

lemma sqrt2_log2_lt_vendored : Real.sqrt 2 * Real.log 2 < 0.99 := by
  have hs : Real.sqrt 2 < 1.4143 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hl : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith [Real.sqrt_nonneg 2]

/-- **The n = 2 kernel is nonnegative above τ = 24**, with margin. -/
theorem K2_tail_vendored {τ : ℝ} (hτ : 24 ≤ τ) : 0.02 ≤ K2 τ := by
  unfold K2
  have hk := RH.ArchEnclosure.archKernel_mono (by norm_num : (0:ℝ) ≤ 24) hτ
  have hc := Real.cos_le_one (τ * Real.log 2)
  have hp : 0 ≤ Real.sqrt 2 * Real.log 2 := by positivity
  have := sqrt2_log2_lt_vendored
  nlinarith [k_24_vendored]

end RH.Hammer.WidenTwoTail
