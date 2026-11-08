import PairDecay
import WeightedTransfer
import PolylogWindow

noncomputable section
namespace DesertOctavian.V200

/-- The unchanged actual H-G difference: one constant precedes every cutoff
and every real height with |t| at least one. -/
theorem actualReturnGate_transfer_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ∀ t : ℝ, 1 ≤ |t| →
      |actualReturnGate X t - originalMangoldtGate X t| ≤
        C * X ^ 5 * (X ^ 16 / |t|) ^ (1 / 7681 : ℝ) := by
  obtain ⟨C, hC, hpair⟩ := actual_pairOverlap_uniform_decay
  exact original_transfer_bound_of_pair_decay C hC hpair

/-- Original actual uniform transfer throughout every positive polylog window. -/
theorem actualReturnGate_uniform_polylog_transfer :
    ∀ a : ℝ, 0 < a → ∀ η : ℝ, 0 < η → ∃ T : ℝ, 1 < T ∧
      ∀ t : ℝ, T ≤ t → ∀ X : ℝ, 2 ≤ X → X ≤ (Real.log t) ^ a →
        |actualReturnGate X t - originalMangoldtGate X t| ≤ η := by
  obtain ⟨C, hC, hbound⟩ := actualReturnGate_transfer_bound
  exact V199.polylog_window_small_of_bound
    (fun X t => actualReturnGate X t - originalMangoldtGate X t) C hC.le hbound

/-- The same uniform transfer at both signs of height, matching the original
absolute-height window obligation. No evenness assumption is needed. -/
theorem actualReturnGate_uniform_abs_polylog_transfer :
    ∀ a : ℝ, 0 < a → ∀ η : ℝ, 0 < η → ∃ T : ℝ, 1 < T ∧
      ∀ t : ℝ, T ≤ |t| → ∀ X : ℝ, 2 ≤ X → X ≤ (Real.log |t|) ^ a →
        |actualReturnGate X t - originalMangoldtGate X t| ≤ η := by
  intro a ha η hη
  obtain ⟨C, hC, hbound⟩ := actualReturnGate_transfer_bound
  obtain ⟨Tpos, hTpos, hpos⟩ := actualReturnGate_uniform_polylog_transfer a ha η hη
  have hnegative : ∀ X : ℝ, 2 ≤ X → ∀ t : ℝ, 1 ≤ |t| →
      |actualReturnGate X (-t) - originalMangoldtGate X (-t)| ≤
        C * X ^ 5 * (X ^ 16 / |t|) ^ (1 / 7681 : ℝ) := by
    intro X hX t ht
    simpa only [abs_neg] using hbound X hX (-t) (by simpa only [abs_neg] using ht)
  obtain ⟨Tneg, hTneg, hneg⟩ := V199.polylog_window_small_of_bound
    (fun X t => actualReturnGate X (-t) - originalMangoldtGate X (-t))
    C hC.le hnegative a ha η hη
  refine ⟨max Tpos Tneg, hTpos.trans_le (le_max_left _ _), ?_⟩
  intro t ht X hX hwindow
  by_cases hsign : 0 ≤ t
  · rw [abs_of_nonneg hsign] at ht hwindow
    exact hpos t ((le_max_left _ _).trans ht) X hX hwindow
  · have hsign' : t ≤ 0 := (lt_of_not_ge hsign).le
    rw [abs_of_nonpos hsign'] at ht hwindow
    simpa only [neg_neg] using hneg (-t) ((le_max_right _ _).trans ht) X hX hwindow

end DesertOctavian.V200
