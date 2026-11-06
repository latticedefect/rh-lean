import Mathlib.MeasureTheory.Integral.Gamma

-- Intake (not built), 2026-11-05: scratch file work_hammer/GaussBoundary.lean of the hammer session (Tom: "hammer in lean",
-- "there is some pretty big stuff there...", "Yes, intake them"), laid under namespace RH.Plans.Hammer.GaussBoundary; `#print axioms` lines dropped.

namespace RH.Plans.Hammer.GaussBoundary

/-! # The Gaussian is the exact boundary of the d = 3 rung

`b^G_m = ∫_{u>0} u^{2m} e^{−u²} = Γ(m + ½)/2`, and for these moments the d = 3 shift-0 inequality
`3(5b₁b₂ − b₀b₃)² ≤ 20(3b₁² − b₀b₂)(5b₂² − 3b₁b₃)` holds with equality: both sides vanish. -/

open Real MeasureTheory

noncomputable def bG (m : ℕ) : ℝ := ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * m : ℝ) * exp (-1 * u ^ (2 : ℝ))

theorem bG_eq (m : ℕ) : bG m = Gamma ((m : ℝ) + 1 / 2) / 2 := by
  unfold bG
  have h0 : (0 : ℝ) ≤ 2 * m := by positivity
  have hq : (-1 : ℝ) < 2 * m := by linarith
  rw [integral_rpow_mul_exp_neg_mul_rpow (by norm_num) hq (by norm_num), one_rpow, one_mul,
    show (2 * (m : ℝ) + 1) / 2 = (m : ℝ) + 1 / 2 by ring]
  ring

theorem bG_succ (m : ℕ) : bG (m + 1) = ((m : ℝ) + 1 / 2) * bG m := by
  rw [bG_eq, bG_eq, show ((m + 1 : ℕ) : ℝ) + 1 / 2 = ((m : ℝ) + 1 / 2) + 1 by push_cast; ring,
    Gamma_add_one (by positivity)]
  ring

/-- **Exact equality at the Gaussian, d = 3, shift 0.** -/
theorem gauss_rung_three_exact :
    3 * (5 * bG 1 * bG 2 - bG 0 * bG 3) ^ 2 = 0 ∧
    20 * (3 * bG 1 ^ 2 - bG 0 * bG 2) * (5 * bG 2 ^ 2 - 3 * bG 1 * bG 3) = 0 := by
  have h1 := bG_succ 0
  have h2 := bG_succ 1
  have h3 := bG_succ 2
  push_cast at h1 h2 h3
  constructor
  · rw [h3, h2, h1]; ring
  · rw [h3, h2, h1]; ring

/-- **And the d = 2 rung (Turán) is exact there too**: `(2n+1) b_n b_{n+2} = (2n+3) b_{n+1}²`. -/
theorem gauss_turan_exact (n : ℕ) :
    (2 * (n : ℝ) + 1) * bG n * bG (n + 2) = (2 * n + 3) * bG (n + 1) ^ 2 := by
  rw [bG_succ (n + 1), bG_succ n]; push_cast; ring

end RH.Plans.Hammer.GaussBoundary
