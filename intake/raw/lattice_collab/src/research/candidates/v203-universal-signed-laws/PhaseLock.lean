import ShellRatio
import PolylogWindow

/-! Joint norm/height corollaries for the full uncarried signed shell.
The original carrier and the separate signed-height/RH obligations remain. -/
noncomputable section
namespace DesertOctavian.V203

/-- One norm threshold and one absolute-height threshold precede every shell
in the polylogarithmic window. Both signs of height are included. -/
theorem actual_uncarriedShell_uniform_relative_polylog :
    ∀ a : ℝ, 0 < a → ∀ η : ℝ, 0 < η →
      ∃ (N : ℕ) (_hN : 2 ≤ N), ∃ T : ℝ, 1 < T ∧
        ∀ (n : ℕ) (hn : N ≤ n) (t : ℝ), T ≤ |t| →
          (n : ℝ) ≤ (Real.log |t|)^a →
          ‖uncarriedShell n (by omega) t / (V159.c_id : ℂ) - 1‖ ≤ η := by
  intro a ha η hη
  obtain ⟨C, hC, K, hK, hbound⟩ := actual_uncarriedShell_relative_bound
  let δ : ℝ := 5 * η / 336
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (C / δ)
  let F : ℝ → ℝ → ℝ := fun X t => K * X^5 * (X^16 / |t|)^(1 / 7681 : ℝ)
  have hF : ∀ X : ℝ, 2 ≤ X → ∀ t : ℝ, 1 ≤ |t| →
      |F X t| ≤ K * X^5 * (X^16 / |t|)^(1 / 7681 : ℝ) := by
    intro X hX t ht
    dsimp [F]
    rw [abs_of_nonneg (by positivity)]
  obtain ⟨T, hT, hsmall⟩ := V199.polylog_window_small_of_bound F K hK.le hF a ha δ hδ
  refine ⟨max 2 N, le_max_left _ _, T, hT, ?_⟩
  intro n hn t ht hwindow
  have hn2 : 2 ≤ n := (le_max_left 2 N).trans hn
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hnpos : (0 : ℝ) < n := by linarith
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast ((le_max_right 2 N).trans hn)
  have hres : C / (n : ℝ) ≤ δ := by
    apply (div_le_iff₀ hnpos).mpr
    have := (div_lt_iff₀ hδ).mp (hN.trans_le hNn)
    nlinarith
  have ht1 : 1 ≤ |t| := (le_of_lt hT).trans ht
  have hpowers : (n : ℝ)^4 ≤ (n : ℝ)^5 := by
    have hp : 0 ≤ (n : ℝ)^4 := by positivity
    rw [pow_succ]
    nlinarith
  have hoff : K * (n : ℝ)^4 * ((n : ℝ)^16 / |t|)^(1 / 7681 : ℝ) ≤ δ := by
    calc
      _ ≤ K * (n : ℝ)^5 * ((n : ℝ)^16 / |t|)^(1 / 7681 : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpowers hK.le) (by positivity)
      _ = F n |t| := by simp only [F, abs_abs]
      _ ≤ |F n (|t|)| := le_abs_self _
      _ ≤ δ := hsmall |t| ht n hnR hwindow
  calc
    _ ≤ (168 / 5 : ℝ) * (C / (n : ℝ) +
        K * (n : ℝ)^4 * ((n : ℝ)^16 / |t|)^(1 / 7681 : ℝ)) := hbound n hn2 t ht1
    _ ≤ (168 / 5 : ℝ) * (δ + δ) :=
      mul_le_mul_of_nonneg_left (add_le_add hres hoff) (by norm_num)
    _ = η := by dsimp [δ]; ring

/-- A half-relative-error ball about the actual negative baseline forces a
negative real part and nonzero norm for the literal uncarried source. -/
theorem uncarriedShell_gap_of_half_relative (n : ℕ) (hn : 1 ≤ n) (t : ℝ)
    (h : ‖uncarriedShell n hn t / (V159.c_id : ℂ) - 1‖ ≤ (1 / 2 : ℝ)) :
    (uncarriedShell n hn t).re ≤ -(5 / 336 : ℝ) ∧
      (5 / 336 : ℝ) ≤ ‖uncarriedShell n hn t‖ := by
  rw [relative_error_norm] at h
  have habs : 0 < |V159.c_id| := abs_pos.mpr (ne_of_lt V201.actual_c_id_neg)
  have herror := (div_le_iff₀ habs).mp h
  rw [abs_of_neg V201.actual_c_id_neg] at herror
  have hre := Complex.re_le_norm (uncarriedShell n hn t - (V159.c_id : ℂ))
  simp only [Complex.sub_re, Complex.ofReal_re] at hre
  have hneg : (uncarriedShell n hn t).re ≤ -(5 / 336 : ℝ) := by
    linarith [V201.actual_c_id_le_neg_five_div_168]
  refine ⟨hneg, ?_⟩
  have hnorm := Complex.abs_re_le_norm (uncarriedShell n hn t)
  have hab := neg_le_abs (uncarriedShell n hn t).re
  linarith

/-- Uniform eventual phase lock and norm gap throughout the same joint window.
This is an uncarried-shell corollary, not a signed gate or RH estimate. -/
theorem actual_uncarriedShell_uniform_polylog_gap :
    ∀ a : ℝ, 0 < a → ∃ (N : ℕ) (_hN : 2 ≤ N), ∃ T : ℝ, 1 < T ∧
      ∀ (n : ℕ) (hn : N ≤ n) (t : ℝ), T ≤ |t| →
        (n : ℝ) ≤ (Real.log |t|)^a →
        (uncarriedShell n (by omega) t).re ≤ -(5 / 336 : ℝ) ∧
          (5 / 336 : ℝ) ≤ ‖uncarriedShell n (by omega) t‖ := by
  intro a ha
  obtain ⟨N, hN, T, hT, hb⟩ :=
    actual_uncarriedShell_uniform_relative_polylog a ha (1 / 2) (by norm_num)
  exact ⟨N, hN, T, hT, fun n hn t ht hw =>
    uncarriedShell_gap_of_half_relative n (by omega) t (hb n hn t ht hw)⟩

end DesertOctavian.V203
