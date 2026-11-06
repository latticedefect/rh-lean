import Definitions.Def_RH_Thesis_CC
import Theorems.Thm_RH_Thesis_CC_exists_Qpre
import Theorems.Thm_RH_Thesis_CC_cosTransform_Q
import Theorems.Thm_RH_Thesis_CC_window_hasCompactSupport

-- Intake (not built), 2026-11-05: scratch file work_hammer/WidenTwoQ.lean of the hammer session (Tom: "hammer in lean",
-- "scratch pad is dangerous intake is our layer"), laid under namespace RH.Plans.Hammer.WidenTwoQ; `#print axioms` lines dropped.

namespace RH.Plans.Hammer.WidenTwoQ

open RH.Thesis RH.Thesis.CC MeasureTheory

noncomputable def K2 (τ : ℝ) : ℝ := archKernel τ - Real.sqrt 2 * Real.log 2 * Real.cos (τ * Real.log 2)

/-- **Complex time compressed out**: on a photon-free level-3 window, `ĝ = (τ² + ¼) ĥ` for a level-3 window `h`, so the
n = 2 rung is the sign of `∫₀^∞ ĥ(τ)² (τ² + ¼)² K₂(τ) dτ` over *all* level-3 windows `h`. -/
theorem rung_two_Q {g : ℝ → ℝ} (hg : IsWindow 3 g) (hM : poleMoment g = 0) :
    ∃ h : ℝ → ℝ, IsWindow 3 h ∧
      ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * K2 τ
        = ∫ τ in Set.Ioi (0:ℝ), cosTransform h τ ^ 2 * ((τ ^ 2 + 1 / 4) ^ 2 * K2 τ) := by
  obtain ⟨h, hh, hgh⟩ := exists_Qpre (by norm_num) hg hM
  refine ⟨h, hh, ?_⟩
  have hg' : g = fun w => h w / 4 - deriv (deriv h) w := funext hgh
  have hc : HasCompactSupport h := window_hasCompactSupport hh
  congr 1; ext τ
  rw [hg', cosTransform_Q hh.smooth hc τ]
  ring

end RH.Plans.Hammer.WidenTwoQ
