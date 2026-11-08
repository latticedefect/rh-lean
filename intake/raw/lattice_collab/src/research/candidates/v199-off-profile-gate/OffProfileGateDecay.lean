import GateBounds
import PolylogWindow

/-! The actual original gate instantiates the scalar envelope theorem.
This unit controls the independent complementary source; no identification
with the original H-G pair error or signed-height conclusion is asserted. -/
noncomputable section
namespace DesertOctavian.V199

/-- Every positive logarithmic cutoff exponent admits uniform eventual control
of the unchanged V176 offProfileGate, for all cutoffs in the entire window. -/
theorem actual_offProfileGate_uniform_polylog_decay :
    ∀ a : ℝ, 0 < a → ∀ η : ℝ, 0 < η →
      ∃ T : ℝ, 1 < T ∧ ∀ t : ℝ, T ≤ t → ∀ X : ℝ,
        2 ≤ X → X ≤ (Real.log t)^a → |V176.offProfileGate X t| ≤ η := by
  obtain ⟨C, hC, hbound⟩ := actual_offProfileGate_uniform_bound
  exact polylog_window_small_of_bound V176.offProfileGate C hC.le hbound

end DesertOctavian.V199
