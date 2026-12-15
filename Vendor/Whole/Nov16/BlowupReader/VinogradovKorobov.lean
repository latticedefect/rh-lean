-- MOVED from intake/raw/plans_2026-11-16/blowup_reader/VinogradovKorobov.lean@b75b7a677 (whole file, raw).
-- rh-lean's own. Ford's explicit Vinogradov–Korobov zero-free region as a cited input, what it gives in the rung
-- coordinates of the Ward route (a zero-free band `Re s > 1 − η(T)` up to each height `T`, so rung `4(1 − η(T))` up to `T`),
-- and why it does not reach any fixed rung below `4`: its width `η(T)` tends to `0`.
import Mathlib

set_option autoImplicit false
noncomputable section

namespace RH.BlowupReader.VK

open Filter Topology Complex

/-- The width of the Vinogradov–Korobov region at height `t`: `η(t) = 1/(57.54 (log t)^{2/3} (log log t)^{1/3})`.
Proof path: the distance from `Re s = 1` the region keeps clear of zeros at height `t`, i.e. how far below rung `4` it
reaches there. -/
def vkWidth (t : ℝ) : ℝ := 1 / (57.54 * Real.log t ^ ((2 : ℝ) / 3) * Real.log (Real.log t) ^ ((1 : ℝ) / 3))

/-- Ford's explicit Vinogradov–Korobov zero-free region (K. Ford, *Zero-free regions for the Riemann zeta function*, 2002):
`ζ(σ + it) ≠ 0` for `|t| ≥ 3` and `σ ≥ 1 − η(|t|)`. A cited input, not proved here.
Proof path: the best known unconditional region in the rung coordinates of the Ward route. -/
def VKRegion : Prop :=
  ∀ s : ℂ, 3 ≤ |s.im| → 1 - vkWidth |s.im| ≤ s.re → riemannZeta s ≠ 0

/-- `ζ` has no zero with `Re s > θ` and `T₀ ≤ |Im s| ≤ T`. Proof path: a rung below `4` up to a finite height. -/
def ZeroFreeBand (θ T₀ T : ℝ) : Prop :=
  ∀ s : ℂ, θ < s.re → T₀ ≤ |s.im| → |s.im| ≤ T → riemannZeta s ≠ 0

/-- For `t ≥ 3`, `log log t > 0`. Proof path: the width `η` is positive and well defined from height `3`. -/
lemma loglog_pos {t : ℝ} (ht : 3 ≤ t) : 0 < Real.log (Real.log t) := by
  have h1 : 1 < Real.log t := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]; exact (Real.exp_one_lt_d9.trans (by norm_num)).trans_le ht
  exact Real.log_pos h1

/-- For `3 ≤ t ≤ T`, `η(T) ≤ η(t)`: the region narrows with height. Proof path: a band up to `T` has the width at `T`. -/
lemma vkWidth_anti {t T : ℝ} (ht : 3 ≤ t) (htT : t ≤ T) : vkWidth T ≤ vkWidth t := by
  have hT : 3 ≤ T := ht.trans htT
  have ht0 : 0 < t := by linarith
  have hlt : 0 < Real.log t := Real.log_pos (by linarith)
  have hlT : Real.log t ≤ Real.log T := Real.log_le_log ht0 htT
  have hllt := loglog_pos ht
  have hllT : Real.log (Real.log t) ≤ Real.log (Real.log T) := Real.log_le_log hlt hlT
  unfold vkWidth
  apply one_div_le_one_div_of_le
  · positivity
  · gcongr
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg (hlt.le.trans hlT) _)

/-- **What Vinogradov–Korobov gives at each height:** for every `T`, `ζ` has no zero with `Re s > 1 − η(T)` and
`3 ≤ |Im s| ≤ T`. Proof path: rung `4(1 − η(T))` holds up to height `T`, from the cited region. -/
theorem zeroFreeBand_of_VK (hVK : VKRegion) (T : ℝ) : ZeroFreeBand (1 - vkWidth T) 3 T := by
  intro s hs h3 hT'
  exact hVK s h3 (by linarith [vkWidth_anti h3 hT'])

/-- **Why it stops at the top rung:** the width `η(T)` tends to `0` as `T → ∞`, so the bands of Vinogradov–Korobov contain no
fixed strip `Re s > 1 − ε`. Proof path: a uniform rung below `4` needs a width bounded below, the quasi-Riemann hypothesis. -/
theorem vkWidth_tendsto_zero : Tendsto vkWidth atTop (𝓝 0) := by
  have hl : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have h1 : Tendsto (fun t => Real.log t ^ ((2 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hl
  have h2 : Tendsto (fun t => Real.log (Real.log t) ^ ((1 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp (hl.comp hl)
  have h3 : Tendsto (fun t => 57.54 * Real.log t ^ ((2 : ℝ) / 3) * Real.log (Real.log t) ^ ((1 : ℝ) / 3))
      atTop atTop :=
    ((h1.const_mul_atTop (by norm_num))).atTop_mul_atTop₀ h2
  have := h3.inv_tendsto_atTop
  refine this.congr fun t => ?_
  simp [vkWidth]

/-- For every `ε > 0` some height `T ≥ 3` has `η(T) < ε`: no fixed rung `4 − 4ε` is reached by the bands at every height.
Proof path: the exact gap between the Vinogradov–Korobov frontier and a rung below `4`. -/
theorem exists_height_width_lt {ε : ℝ} (hε : 0 < ε) : ∃ T : ℝ, 3 ≤ T ∧ vkWidth T < ε := by
  obtain ⟨T, hT⟩ := (vkWidth_tendsto_zero.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop 3) |>.exists
  exact ⟨T, hT.2, hT.1⟩

end RH.BlowupReader.VK

#print axioms RH.BlowupReader.VK.loglog_pos
#print axioms RH.BlowupReader.VK.vkWidth_anti
#print axioms RH.BlowupReader.VK.zeroFreeBand_of_VK
#print axioms RH.BlowupReader.VK.vkWidth_tendsto_zero
#print axioms RH.BlowupReader.VK.exists_height_width_lt
