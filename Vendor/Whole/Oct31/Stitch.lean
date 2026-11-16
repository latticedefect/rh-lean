-- VENDORED from intake/raw/plans_2026-10-31/sonnet_grind/Stitch.lean@a0af13f0 (whole file, sealed as it is; source sha256 1fd95de1d03428829792fc63e79a451f7d1a6109aa0aeb35278483c39aa11917): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Data.Real.ConjExponents
import Mathlib.MeasureTheory.Group.Integral

open RH.Thesis MeasureTheory

namespace RH.Thesis.SonnetGrind

lemma window_hasCompactSupport {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) : HasCompactSupport g := by
  apply HasCompactSupport.intro (isCompact_Icc (a := -(Real.log x / 2)) (b := Real.log x / 2))
  intro w hw
  apply hg.support
  simp only [Set.mem_Icc, not_and_or, not_le] at hw
  rcases hw with h | h
  · linarith [neg_le_abs w]
  · linarith [le_abs_self w]

/-- Stitch lemma: Cauchy-Schwarz bound for the autocorrelation of a window. -/
theorem autocorr_abs_le {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) {t : ℝ} (ht : 0 ≤ t) :
    |autocorr g t| ≤
      Real.sqrt (∫ w in Set.Icc (-(Real.log x / 2)) (Real.log x / 2 - t), g w ^ 2) *
      Real.sqrt (∫ w in Set.Icc (t - Real.log x / 2) (Real.log x / 2), g w ^ 2) := by
  set a := Real.log x / 2 with ha
  set S : Set ℝ := Set.Icc (-a) (a - t) with hS
  set T : Set ℝ := Set.Icc (t - a) a with hT
  have hSm : MeasurableSet S := measurableSet_Icc
  have hTm : MeasurableSet T := measurableSet_Icc
  have hcont : Continuous (fun w => |g w|) := hg.smooth.continuous.abs
  have hcs : HasCompactSupport (fun w => |g w|) := by
    show HasCompactSupport ((fun t : ℝ => |t|) ∘ g)
    exact (window_hasCompactSupport hg).comp_left abs_zero
  have hgm : MemLp (fun w => |g w|) (ENNReal.ofReal 2) volume := hcont.memLp_of_hasCompactSupport hcs
  set u : ℝ → ℝ := S.indicator (fun w => |g w|) with hu
  set v0 : ℝ → ℝ := T.indicator (fun w => |g w|) with hv0
  set v : ℝ → ℝ := fun w => v0 (w + t) with hv
  have hum : MemLp u (ENNReal.ofReal 2) volume := hgm.indicator hSm
  have hv0m : MemLp v0 (ENNReal.ofReal 2) volume := hgm.indicator hTm
  have hvm : MemLp v (ENNReal.ofReal 2) volume :=
    hv0m.comp_measurePreserving (measurePreserving_add_right volume t)
  have hu0 : 0 ≤ᵐ[volume] u := Filter.Eventually.of_forall
    (fun w => Set.indicator_nonneg (fun _ _ => abs_nonneg _) w)
  have hv00 : 0 ≤ᵐ[volume] v := Filter.Eventually.of_forall
    (fun w => Set.indicator_nonneg (fun _ _ => abs_nonneg _) (w + t))
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two hu0 hv00 hum hvm
  -- pointwise identity
  have hpt : ∀ w, |g w * g (w + t)| = u w * v w := by
    intro w
    by_cases hw : w ∈ S
    · have hw2 : w + t ∈ T := by
        simp only [hS, hT, Set.mem_Icc] at hw ⊢; constructor <;> linarith [hw.1, hw.2]
      simp [hu, hv, hv0, hw, hw2, abs_mul]
    · have : g w * g (w + t) = 0 := by
        simp only [hS, Set.mem_Icc, not_and_or, not_le] at hw
        rcases hw with h1 | h1
        · rw [hg.support w (by linarith [neg_abs_le w])]; simp
        · rw [hg.support (w + t) (by linarith [le_abs_self (w + t)])]; simp
      have hw2 : w + t ∉ T := by
        simp only [hS, hT, Set.mem_Icc, not_and_or, not_le] at hw ⊢
        rcases hw with h1 | h1
        · left; linarith
        · right; linarith
      simp [this, hu, hv, hv0, hw, hw2]
  have hint : ∫ w, |g w * g (w + t)| = ∫ w, u w * v w := by
    congr 1; funext w; exact hpt w
  have hu2 : ∫ w, u w ^ (2:ℝ) = ∫ w in S, g w ^ 2 := by
    rw [← integral_indicator hSm]
    congr 1; funext w
    by_cases hw : w ∈ S
    · simp [hu, hw, sq_abs]
    · simp [hu, hw]
  have hv2 : ∫ w, v w ^ (2:ℝ) = ∫ w in T, g w ^ 2 := by
    rw [← integral_indicator hTm]
    have : (fun w => v w ^ (2:ℝ)) = fun w => (T.indicator (fun w => g w ^ 2)) (w + t) := by
      funext w
      by_cases hw : w + t ∈ T
      · simp [hv, hv0, hw, sq_abs]
      · simp [hv, hv0, hw]
    rw [this]
    exact integral_add_right_eq_self (fun w => (T.indicator (fun w => g w ^ 2)) w) t
  rw [hu2, hv2] at hH
  have hsq1 : ∀ s : ℝ, s ^ (1 / (2:ℝ)) = Real.sqrt s := fun s => by
    rw [Real.sqrt_eq_rpow]
  rw [hsq1, hsq1] at hH
  calc |autocorr g t| = |∫ w, g w * g (w + t)| := rfl
    _ ≤ ∫ w, |g w * g (w + t)| := abs_integral_le_integral_abs
    _ = ∫ w, u w * v w := hint
    _ ≤ _ := hH

/-- Corollary: the autocorrelation of a window at level x vanishes beyond `log x`. -/
theorem autocorr_eq_zero_of_log_lt {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) {t : ℝ}
    (ht : Real.log x < t) : autocorr g t = 0 := by
  by_cases hl : 0 ≤ Real.log x
  · have ht0 : 0 ≤ t := by linarith
    have h := autocorr_abs_le hg ht0
    have hemp : Set.Icc (-(Real.log x / 2)) (Real.log x / 2 - t) = ∅ := by
      apply Set.Icc_eq_empty
      linarith
    rw [hemp] at h
    simp at h
    exact h
  · rw [not_le] at hl
    have : ∀ w, g w = 0 := fun w => hg.support w (by linarith [abs_nonneg w])
    simp [autocorr, this]

end RH.Thesis.SonnetGrind
