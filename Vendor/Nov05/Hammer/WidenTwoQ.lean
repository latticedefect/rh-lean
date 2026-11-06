-- VENDORED from intake/raw/plans_2026-11-05/hammer/WidenTwoQ.lean@c7492c41 (whole file; commit c7492c41, the n = 2 rung on photon-free level-3 windows): the module laid out at Gate A as Plans.Nov05.Hammer.WidenTwoQ, minus the
-- declarations frozen in ['Def_RH_Widen_WidenTwoQ'], namespaces {'RH.Plans.Hammer': 'RH.Hammer', 'SonnetGrind.SquareWave': 'RH.SquareWave'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit36. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_CC
import Theorems.Thm_RH_Thesis_CC_exists_Qpre
import Theorems.Thm_RH_Thesis_CC_cosTransform_Q
import Theorems.Thm_RH_Thesis_CC_window_hasCompactSupport
import Definitions.Def_RH_Widen_WidenTwoQ

-- Intake (not built), 2026-11-05: scratch file work_hammer/WidenTwoQ.lean of the hammer session (Tom: "hammer in lean",
-- "scratch pad is dangerous intake is our layer"), laid under namespace RH.Hammer.WidenTwoQ; `#print axioms` lines dropped.

namespace RH.Hammer.WidenTwoQ

open RH.Thesis RH.Thesis.CC MeasureTheory




/-- **Complex time compressed out**: on a photon-free level-3 window, `ĝ = (τ² + ¼) ĥ` for a level-3 window `h`, so the
n = 2 rung is the sign of `∫₀^∞ ĥ(τ)² (τ² + ¼)² K₂(τ) dτ` over *all* level-3 windows `h`. -/
theorem rung_two_Q_vendored {g : ℝ → ℝ} (hg : IsWindow 3 g) (hM : poleMoment g = 0) :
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

end RH.Hammer.WidenTwoQ
