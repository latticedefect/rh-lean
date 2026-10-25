import OAI.Bridge.TailEventually
import OAI.Bridge.ConnectPhoton
import OAI.Bridge.PoleCheck
import OAI.NumberTheory.DirichletL.Detector.FinalAssemblyUnconditional
import OAI.NumberTheory.DirichletL.Hecke.ReciprocalGrowth

/-!
# OpenAI's region carried into the window tail (2026-10-22)

`TailEventually` (the input of `riemannHypothesis_of_tailEventually`) asks, for each `ω ∈ (0, 1]`, for one `M` such that
on each fixed box `[½ + ω, 3] × [−Y, Y]`, eventually in `k`, the level's reciprocal `1/R_k` continues analytically and
stays below `M e^{(Im w)²/2}`. This file proves it for every `ω > 17999/48000`, i.e. on boxes inside OpenAI's region
`Re s > 41999/48000`, from OpenAI's own theorems:

* `beta_le` (**proved**, unconditional): OpenAI's `β ≤ 41999/48000`, from `detector_certified_bands` through
  `chosen_moments_of_certified`, `common_probe_of_chosen_moments` and `beta_le_seven_eighths`.
* **the height:** OpenAI's `polynomial_reciprocal_bound` (needs `β < a`): `‖reciprocal η₀ s‖ ≤ C(1 + |Im s|²)` on
  `Re s ≥ a`.
* **the photon pole:** `G̃_k = (s − 1)/(regularizedL η₀ + (s − 1)D_k)`. At `s = 1` the photon becomes a zero, and the
  denominator is the residue `L(1, χ₋₃) ≠ 0` (`PoleCheck.regularizedL_eta0_one_ne_zero`).
* **the zero-free region:** `regularizedL η₀ ≠ 0` on the box (`ConnectPhoton.eta0_ne_zero_openai`, `L(η₀) = ζ·L(χ₋₃)`).

The levels enter through one classical input, `LevelContinuation`: `R_k − L(η₀)` continues to `D_k`, analytic on
`0 < Re s < 4`, with `D_k → 0` locally uniformly. By `PhotonLevel.R_sub_L_eq`, `D_k` is
`(Δ/6 − λ^{−s} farTail(s) − λ^{s−2} farTail(2 − s))/(X^s Γ(s))`. For the constructed levels
(`PhotonLevelCM.photonLevels`) it is proved in `PhotonContinuation`.

* `tail_above_openai` (**proved**, given `LevelContinuation`): `TailEventually`'s clause for every `ω > 17999/48000`, with
  `M = 4C`.
* `tailEventually_of_strip`, `riemannHypothesis_of_strip` (**proved**): with `LevelContinuation`, `TailEventually` and
  RH reduce to the strip `0 < ω ≤ 17999/48000`, i.e. boxes reaching into `½ < Re s ≤ 41999/48000`.
-/

namespace OAI

noncomputable section
open Filter Topology Complex

namespace Bridge.TailOpenAI
open SevenEighths SevenEighths.HeckeFamily Bridge.PhotonWallBox Bridge.PhotonLevels Bridge.PhotonEta0
  Bridge.TailEventually Bridge.ConnectPhoton Bridge.PoleCheck Bridge.PhotonLevelSignal Bridge.Hurwitz

/-- **OpenAI's unconditional `β ≤ 41999/48000`.** -/
theorem beta_le : HeckeZeroSupremum.beta ≤ 41999 / 48000 :=
  HeckeCommonProbe.beta_le_seven_eighths
    (ProbeFinalAssembly.common_probe_of_chosen_moments
      (ProbeFinalAssemblyCertifiedBands.chosen_moments_of_certified
        ProbeFinalAssemblyUnconditional.detector_certified_bands))

/-- The strip `0 < Re s < 4` (it contains every box `[½ + ω, 3] × [−Y, Y]`). -/
abbrev H0 : Set ℂ := {s : ℂ | 0 < s.re ∧ s.re < 4}

theorem isOpen_H0 : IsOpen H0 :=
  (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)

/-- **The levels continue analytically:** `R_k − L(η₀)` extends to `D_k`, analytic on `0 < Re s < 4`, with `D_k → 0`
locally uniformly there. (Proved for the constructed levels in `PhotonContinuation`.) -/
def LevelContinuation (levels : ℕ → PhotonLevel photonTargetEta0) : Prop :=
  ∃ D : ℕ → ℂ → ℂ, (∀ k, DifferentiableOn ℂ (D k) H0) ∧
    (∀ k s, 0 < s.re → s ≠ 1 → s ≠ 2 → (levels k).R s = LFunction η₀ s + D k s) ∧
    TendstoLocallyUniformlyOn D (fun _ => 0) atTop H0

theorem mem_box {a Y : ℝ} (ha : a ≤ 3) (hY : 0 ≤ Y) {w : ℂ} (hw : w ∈ box a 0 Y) :
    a ≤ w.re ∧ w.re ≤ 3 ∧ |w.im| ≤ Y := by
  rw [box, Complex.mem_reProdIm, Set.uIcc_of_le ha, Set.uIcc_of_le (by linarith)] at hw
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hw
  exact ⟨h1, h2, abs_le.mpr ⟨by linarith, by linarith⟩⟩

theorem box_isCompact (a Y : ℝ) : IsCompact (box a 0 Y) := by
  rw [box]
  exact (isCompact_uIcc.reProdIm isCompact_uIcc)

theorem one_add_sq_le_exp (x : ℝ) : 1 + x ^ 2 ≤ 2 * Real.exp (x ^ 2 / 2) := by
  have := Real.add_one_le_exp (x ^ 2 / 2)
  linarith

/-- **`TailEventually`'s clause inside OpenAI's region.** -/
theorem tail_above_openai (levels : ℕ → PhotonLevel photonTargetEta0) (hcont : LevelContinuation levels)
    {ω : ℝ} (hω : 17999 / 48000 < ω) (hω1 : ω ≤ 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ Y : ℝ, 0 ≤ Y → ∀ᶠ k in atTop, ∃ Gt : ℂ → ℂ,
      DifferentiableOn ℂ Gt (box (1 / 2 + ω) 0 Y) ∧
      (∀ y : ℝ, Gt (((3 : ℝ) : ℂ) + y * I) = ((levels k).R (((3 : ℝ) : ℂ) + y * I))⁻¹) ∧
      ∀ w ∈ box (1 / 2 + ω) 0 Y, ‖Gt w‖ ≤ M * Real.exp (w.im ^ 2 / 2) := by
  obtain ⟨D, hDd, hDe, hDt⟩ := hcont
  set a : ℝ := 1 / 2 + ω with ha_def
  have ha : (41999 / 48000 : ℝ) < a := by rw [ha_def]; linarith
  have ha3 : a ≤ 3 := by rw [ha_def]; linarith
  obtain ⟨C, hC, hCb⟩ := HeckeReciprocalGrowth.polynomial_reciprocal_bound η₀ a (by linarith [beta_le])
  refine ⟨4 * C, by positivity, fun Y hY => ?_⟩
  set B := box a 0 Y with hB_def
  have hBre : ∀ w ∈ B, a ≤ w.re ∧ w.re ≤ 3 ∧ |w.im| ≤ Y := fun w hw => mem_box ha3 hY hw
  have hBH : B ⊆ H0 := fun w hw => by
    show 0 < w.re ∧ w.re < 4; constructor <;> linarith [(hBre w hw).1, (hBre w hw).2.1]
  have hB0 : ∀ w ∈ B, w ≠ 0 := fun w hw h => by
    have := (hBre w hw).1; rw [h] at this; simp at this; linarith
  -- `regularizedL η₀` is nonzero and continuous on the box
  have hreg_ne : ∀ w ∈ B, HeckeReciprocal.regularizedL η₀ w ≠ 0 := fun w hw => by
    by_cases h1 : w = 1
    · rw [h1]; exact regularizedL_eta0_one_ne_zero
    · rw [HeckeReciprocal.regularizedL_eq η₀ (hB0 w hw) h1]
      exact mul_ne_zero (sub_ne_zero.mpr h1) (eta0_ne_zero_openai (by linarith [(hBre w hw).1]) h1)
  have hreg_d : ∀ w ∈ B, DifferentiableAt ℂ (HeckeReciprocal.regularizedL η₀) w := fun w hw =>
    HeckeReciprocal.regularizedL_differentiableAt η₀ (hB0 w hw)
  have hinv_c : ContinuousOn (fun w => (HeckeReciprocal.regularizedL η₀ w)⁻¹) B :=
    ContinuousOn.inv₀ (fun w hw => (hreg_d w hw).continuousAt.continuousWithinAt) hreg_ne
  obtain ⟨Bi, hBi⟩ := (box_isCompact a Y).exists_bound_of_continuousOn hinv_c
  set m : ℝ := (max Bi 1)⁻¹ with hm_def
  have hm0 : 0 < m := inv_pos.mpr (lt_of_lt_of_le one_pos (le_max_right _ _))
  have hm : ∀ w ∈ B, m ≤ ‖HeckeReciprocal.regularizedL η₀ w‖ := fun w hw => by
    have h := (hBi w hw).trans (le_max_left Bi 1)
    rw [norm_inv] at h
    have hpos := norm_pos_iff.mpr (hreg_ne w hw)
    rw [hm_def]
    exact (inv_le_comm₀ (lt_of_lt_of_le one_pos (le_max_right _ _)) hpos).mpr h
  -- `‖w − 1‖ ≤ 3 + Y` on the box
  have hw1 : ∀ w ∈ B, ‖w - 1‖ ≤ 3 + Y := fun w hw => by
    obtain ⟨h1, h2, h3⟩ := hBre w hw
    calc ‖w - 1‖ ≤ |(w - 1).re| + |(w - 1).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 3 + Y := by
        simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
        have : |w.re - 1| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
        linarith
  have hY3 : 0 < 3 + Y := by linarith
  -- uniform smallness of `D_k` on the box
  have hHo : IsOpen H0 := isOpen_H0
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact hHo).mp hDt B hBH (box_isCompact a Y)
  rw [Metric.tendstoUniformlyOn_iff] at hu
  filter_upwards [hu (m / (2 * (3 + Y))) (by positivity)] with k hk
  have hsmall : ∀ w ∈ B, ‖(w - 1) * D k w‖ ≤ m / 2 := fun w hw => by
    have h := hk w hw
    rw [dist_zero_left] at h
    rw [norm_mul]
    calc ‖w - 1‖ * ‖D k w‖ ≤ (3 + Y) * (m / (2 * (3 + Y))) :=
          mul_le_mul (hw1 w hw) h.le (norm_nonneg _) hY3.le
      _ = m / 2 := by field_simp
  have hden : ∀ w ∈ B, ‖HeckeReciprocal.regularizedL η₀ w‖ / 2 ≤
      ‖HeckeReciprocal.regularizedL η₀ w + (w - 1) * D k w‖ := fun w hw => by
    have h1 := norm_sub_norm_le (HeckeReciprocal.regularizedL η₀ w) (-((w - 1) * D k w))
    simp only [sub_neg_eq_add, norm_neg] at h1
    have := hsmall w hw
    have := hm w hw
    linarith
  have hden0 : ∀ w ∈ B, HeckeReciprocal.regularizedL η₀ w + (w - 1) * D k w ≠ 0 := fun w hw h => by
    have h1 := hden w hw
    rw [h, norm_zero] at h1
    have := norm_pos_iff.mpr (hreg_ne w hw)
    linarith
  refine ⟨fun w => (w - 1) / (HeckeReciprocal.regularizedL η₀ w + (w - 1) * D k w), ?_, ?_, ?_⟩
  · -- analytic on the box
    intro w hw
    have hD := ((hDd k) w (hBH hw)).differentiableAt (hHo.mem_nhds (hBH hw))
    exact ((differentiableAt_id.sub_const 1).div ((hreg_d w hw).add
      ((differentiableAt_id.sub_const 1).mul hD)) (hden0 w hw)).differentiableWithinAt
  · -- equal to `1/R_k` on `Re w = 3`
    intro y
    set w : ℂ := ((3 : ℝ) : ℂ) + y * I
    have hre : w.re = 3 := by simp [w]
    have h0 : w ≠ 0 := fun h => by rw [h] at hre; simp at hre
    have h1 : w ≠ 1 := fun h => by rw [h] at hre; norm_num at hre
    have h2 : w ≠ 2 := fun h => by rw [h] at hre; norm_num at hre
    show (w - 1) / (HeckeReciprocal.regularizedL η₀ w + (w - 1) * D k w) = ((levels k).R w)⁻¹
    rw [HeckeReciprocal.regularizedL_eq η₀ h0 h1, ← mul_add,
      ← hDe k w (by rw [hre]; norm_num) h1 h2, div_mul_cancel_left₀ (sub_ne_zero.mpr h1)]
  · -- the bound
    intro w hw
    show ‖(w - 1) / (HeckeReciprocal.regularizedL η₀ w + (w - 1) * D k w)‖ ≤ 4 * C * Real.exp (w.im ^ 2 / 2)
    have hE : 0 ≤ 4 * C * Real.exp (w.im ^ 2 / 2) := by positivity
    by_cases h1 : w = 1
    · rw [sub_eq_zero.mpr h1, zero_div, norm_zero]; exact hE
    have hre := hBre w hw
    have hpos := norm_pos_iff.mpr (hreg_ne w hw)
    have hrec : ‖(w - 1) / HeckeReciprocal.regularizedL η₀ w‖ ≤ C * (1 + |w.im| ^ 2) := by
      rw [HeckeReciprocal.regularizedL_eq η₀ (hB0 w hw) h1, div_mul_cancel_left₀ (sub_ne_zero.mpr h1),
        ← HeckeReciprocal.reciprocal_eq_inv η₀ (hB0 w hw) h1]
      exact hCb w hre.1
    rw [norm_div] at hrec ⊢
    have hd := hden w hw
    have hdpos : 0 < ‖HeckeReciprocal.regularizedL η₀ w + (w - 1) * D k w‖ := by linarith
    calc ‖w - 1‖ / ‖HeckeReciprocal.regularizedL η₀ w + (w - 1) * D k w‖
        ≤ ‖w - 1‖ / (‖HeckeReciprocal.regularizedL η₀ w‖ / 2) :=
          div_le_div_of_nonneg_left (norm_nonneg _) (by linarith) hd
      _ = 2 * (‖w - 1‖ / ‖HeckeReciprocal.regularizedL η₀ w‖) := by field_simp
      _ ≤ 2 * (C * (1 + |w.im| ^ 2)) := by gcongr
      _ ≤ 4 * C * Real.exp (w.im ^ 2 / 2) := by
          rw [sq_abs]
          have := one_add_sq_le_exp w.im
          nlinarith

/-- **With the continuation, `TailEventually` reduces to the strip** `0 < ω ≤ 17999/48000`. -/
theorem tailEventually_of_strip (levels : ℕ → PhotonLevel photonTargetEta0) (hcont : LevelContinuation levels)
    (hstrip : ∀ ω : ℝ, 0 < ω → ω ≤ 17999 / 48000 → ∃ M : ℝ, 0 ≤ M ∧ ∀ Y : ℝ, 0 ≤ Y → ∀ᶠ k in atTop,
      ∃ Gt : ℂ → ℂ, DifferentiableOn ℂ Gt (box (1 / 2 + ω) 0 Y) ∧
        (∀ y : ℝ, Gt (((3 : ℝ) : ℂ) + y * I) = ((levels k).R (((3 : ℝ) : ℂ) + y * I))⁻¹) ∧
        ∀ w ∈ box (1 / 2 + ω) 0 Y, ‖Gt w‖ ≤ M * Real.exp (w.im ^ 2 / 2)) :
    TailEventually levels := fun ω hω hω1 => by
  rcases le_or_gt ω (17999 / 48000) with h | h
  · exact hstrip ω hω h
  · exact tail_above_openai levels hcont h hω1

/-- **RH from the strip alone**, given the continuation: OpenAI's region supplies everything above `41999/48000`. -/
theorem riemannHypothesis_of_strip (levels : ℕ → PhotonLevel photonTargetEta0) {A α : ℝ} (hα : α < 2)
    (hS : ∀ k n, 1 ≤ n → ‖(levels k).S n‖ ≤ A * (n : ℝ) ^ α)
    (hN : Tendsto (fun k => (levels k).N) atTop atTop)
    (hq : Tendsto (fun k => (levels k).q) atTop atTop)
    (hcont : LevelContinuation levels)
    (hstrip : ∀ ω : ℝ, 0 < ω → ω ≤ 17999 / 48000 → ∃ M : ℝ, 0 ≤ M ∧ ∀ Y : ℝ, 0 ≤ Y → ∀ᶠ k in atTop,
      ∃ Gt : ℂ → ℂ, DifferentiableOn ℂ Gt (box (1 / 2 + ω) 0 Y) ∧
        (∀ y : ℝ, Gt (((3 : ℝ) : ℂ) + y * I) = ((levels k).R (((3 : ℝ) : ℂ) + y * I))⁻¹) ∧
        ∀ w ∈ box (1 / 2 + ω) 0 Y, ‖Gt w‖ ≤ M * Real.exp (w.im ^ 2 / 2)) :
    RiemannHypothesis :=
  riemannHypothesis_of_tailEventually levels hα hS hN hq (tailEventually_of_strip levels hcont hstrip)

end Bridge.TailOpenAI

end

end OAI

#print axioms OAI.Bridge.TailOpenAI.beta_le
#print axioms OAI.Bridge.TailOpenAI.tail_above_openai
#print axioms OAI.Bridge.TailOpenAI.riemannHypothesis_of_strip
