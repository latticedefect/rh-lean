-- MOVED from intake/raw/plans_2026-11-05/hammer/EulerPoisson.lean@b75b7a677 (whole file, raw).
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

-- Intake (not built), 2026-11-05: scratch file work_hammer/EulerPoisson.lean of the hammer session (Tom: "hammer in lean",
-- "there is some pretty big stuff there...", "Yes, intake them"), laid under namespace RH.Plans.Hammer.EulerPoisson; `#print axioms` lines dropped.

namespace RH.Plans.Hammer.EulerPoisson

/-! # One prime's whole tower is a Poisson kernel

A prime `p` contributes to Weil's kernel through all its powers, `−2 log p Σ_{k≥1} p^{−k/2} cos(kτ log p)`.  With
`r = p^{−1/2} < 1` (Ramanujan's bound for the trivial character) the tower sums to `log p · (1 − P_r(τ log p))`, `P_r` the
Poisson kernel `(1 − r²)/(1 − 2r cos θ + r²) > 0`.  At `r = 1` the denominator vanishes at `θ = 0`: the tower explodes. -/

open Complex

/-- The Poisson kernel. -/
noncomputable def poissonK (r θ : ℝ) : ℝ := (1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2)

lemma poisson_denom_pos {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (θ : ℝ) : 0 < 1 - 2 * r * Real.cos θ + r ^ 2 := by
  have hc := Real.cos_le_one θ
  nlinarith [sq_nonneg (r - 1)]

/-- **The local factor is positive** (`0 ≤ r < 1`), and squeezed between `(1−r)/(1+r)` and `(1+r)/(1−r)`. -/
theorem poissonK_pos {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (θ : ℝ) : 0 < poissonK r θ :=
  div_pos (by nlinarith) (poisson_denom_pos h0 h1 θ)

theorem poissonK_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (θ : ℝ) : poissonK r θ ≤ (1 + r) / (1 - r) := by
  unfold poissonK
  have hd := poisson_denom_pos h0 h1 θ
  rw [div_le_div_iff₀ hd (by linarith)]
  have hc := Real.cos_le_one θ
  nlinarith [mul_nonneg (mul_nonneg h0 (by linarith : (0:ℝ) ≤ 1 + r)) (by linarith : (0:ℝ) ≤ 1 - Real.cos θ)]

theorem le_poissonK {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (θ : ℝ) : (1 - r) / (1 + r) ≤ poissonK r θ := by
  unfold poissonK
  have hd := poisson_denom_pos h0 h1 θ
  rw [div_le_div_iff₀ (by linarith) hd]
  have hc := Real.neg_one_le_cos θ
  nlinarith [mul_nonneg (mul_nonneg h0 (by linarith : (0:ℝ) ≤ 1 - r)) (by linarith : (0:ℝ) ≤ 1 + Real.cos θ)]

/-- **The tower identity**: `1 + 2 Σ_{k≥1} r^k cos(kθ) = P_r(θ)` for `0 ≤ r < 1`. -/
theorem hasSum_tower {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (θ : ℝ) :
    HasSum (fun k : ℕ => r ^ (k + 1) * Real.cos ((k + 1 : ℕ) * θ)) ((poissonK r θ - 1) / 2) := by
  set z : ℂ := (r : ℂ) * Complex.exp (θ * Complex.I)
  have hz : ‖z‖ < 1 := by
    simp only [z, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg h0]; exact h1
  have hg := (hasSum_geometric_of_norm_lt_one hz).mul_left z
  have hre := Complex.hasSum_re hg
  have hterm : ∀ k : ℕ, (z * z ^ k).re = r ^ (k + 1) * Real.cos ((k + 1 : ℕ) * θ) := by
    intro k
    rw [← pow_succ']
    simp only [z, mul_pow, ← Complex.exp_nat_mul]
    rw [show ((k + 1 : ℕ) : ℂ) * (θ * Complex.I) = (((k + 1 : ℕ) : ℝ) * θ : ℝ) * Complex.I by push_cast; ring]
    rw [← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  simp only [hterm] at hre
  convert hre using 1
  -- (z (1 − z)⁻¹).re = (P − 1)/2
  have hd := poisson_denom_pos h0 h1 θ
  have hne : (1 : ℂ) - z ≠ 0 := by
    intro h
    have h' : z = 1 := (sub_eq_zero.mp h).symm
    rw [h', norm_one] at hz; exact lt_irrefl _ hz
  have hzre : z.re = r * Real.cos θ := by simp [z, Complex.exp_ofReal_mul_I_re]
  have hzim : z.im = r * Real.sin θ := by simp [z, Complex.exp_ofReal_mul_I_im]
  rw [Complex.mul_re, Complex.inv_re, Complex.inv_im, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, hzre, hzim]
  have hs := Real.sin_sq_add_cos_sq θ
  have hden : (1 - r * Real.cos θ) * (1 - r * Real.cos θ) + (0 - r * Real.sin θ) * (0 - r * Real.sin θ)
      = 1 - 2 * r * Real.cos θ + r ^ 2 := by nlinarith
  rw [hden]
  unfold poissonK
  have hD : (1 - r * 2 * Real.cos θ + r ^ 2) ≠ 0 := by nlinarith
  field_simp
  linear_combination (2 * r ^ 2) * hs

end RH.Plans.Hammer.EulerPoisson
