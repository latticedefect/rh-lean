import Mathlib

/-!
# What one rod draws (V59)

A single Euler factor ("rod") `(1 - a e^{-iλu})⁻¹` with `0 ≤ a < 1` (for the prime `p`: `a = p^{-1/2}`, `λ = log p`) used as
the velocity of a trail.

* `oneRodTrail_eq`: the trail is exactly `t + (i/λ)·(log(1-a) - log(1 - a e^{-iλt}))`: the drift plus the rod's own
  logarithm, turned a quarter turn and scaled by `1/λ`.
* `oneRodTrail_periodic`: it repeats every `2π/λ`, shifted by `2π/λ` along the drift: an arcade with one arch per rod
  period.
* `oneRod_speed_ge`: it never stops (speed `≥ 1/(1+a)`); the slowest points are where the rod points backwards
  (`e^{-iλt} = -1`): "ghost touchdowns".
* `oneRodTrail_im_mem`: it stays in the strip `-(log((1+a)/(1-a)))/λ ≤ Im ≤ 0` (for `λ > 0`), so the arches have height
  `log((1+a)/(1-a))/λ` (for `p = 2`: `2.54`).
-/

open Complex Real Set intervalIntegral

namespace Generations

/-- The rod's velocity factor. -/
noncomputable def rodVel (a lam u : ℝ) : ℂ := (1 - (a : ℂ) * exp (-(lam : ℂ) * (u : ℂ) * I))⁻¹

lemma norm_rod_exp (lam u : ℝ) : ‖exp (-(lam : ℂ) * (u : ℂ) * I)‖ = 1 := by
  have : -(lam : ℂ) * (u : ℂ) * I = ((-(lam * u) : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma rod_re_pos {a : ℝ} (ha0 : 0 ≤ a) (ha : a < 1) (lam u : ℝ) :
    0 < (1 - (a : ℂ) * exp (-(lam : ℂ) * (u : ℂ) * I)).re := by
  have h1 : |((a : ℂ) * exp (-(lam : ℂ) * (u : ℂ) * I)).re| ≤ a := by
    calc |((a : ℂ) * exp (-(lam : ℂ) * (u : ℂ) * I)).re| ≤ ‖(a : ℂ) * exp (-(lam : ℂ) * (u : ℂ) * I)‖ :=
          Complex.abs_re_le_norm _
      _ = a := by rw [norm_mul, norm_rod_exp, mul_one, Complex.norm_real, Real.norm_of_nonneg ha0]
  have h2 := (abs_le.mp h1).2
  simp only [Complex.sub_re, Complex.one_re]
  linarith

lemma rod_ne_zero {a : ℝ} (ha0 : 0 ≤ a) (ha : a < 1) (lam u : ℝ) :
    1 - (a : ℂ) * exp (-(lam : ℂ) * (u : ℂ) * I) ≠ 0 := by
  intro h; have := rod_re_pos ha0 ha lam u; rw [h] at this; simp at this

lemma hasDerivAt_rodLog {a : ℝ} (ha0 : 0 ≤ a) (ha : a < 1) (lam u : ℝ) :
    HasDerivAt (fun u : ℝ => Complex.log (1 - (a : ℂ) * exp (-(lam : ℂ) * (u : ℂ) * I)))
      ((-(a : ℂ) * (exp (-(lam : ℂ) * (u : ℂ) * I) * (-(lam : ℂ) * 1 * I))) /
        (1 - (a : ℂ) * exp (-(lam : ℂ) * (u : ℂ) * I))) u := by
  have h1 : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 u := (hasDerivAt_id u).ofReal_comp
  have h2 : HasDerivAt (fun u : ℝ => -(lam : ℂ) * (u : ℂ) * I) (-(lam : ℂ) * 1 * I) u :=
    (h1.const_mul _).mul_const _
  have h3 := ((h2.cexp).const_mul (a : ℂ)).const_sub 1
  have hslit : (1 - (a : ℂ) * exp (-(lam : ℂ) * (u : ℂ) * I)) ∈ slitPlane :=
    Or.inl (rod_re_pos ha0 ha lam u)
  have := h3.clog_real hslit
  convert this using 1
  ring

/-- **What one rod draws.** -/
theorem oneRodTrail_eq {a lam : ℝ} (ha0 : 0 ≤ a) (ha : a < 1) (hlam : lam ≠ 0) (t : ℝ) :
    ∫ u in (0 : ℝ)..t, rodVel a lam u =
      (t : ℂ) + I / lam * (Complex.log (1 - a) - Complex.log (1 - (a : ℂ) * exp (-(lam : ℂ) * (t : ℂ) * I))) := by
  have hlam' : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam
  set F : ℝ → ℂ := fun u => (u : ℂ) - I / lam * Complex.log (1 - (a : ℂ) * exp (-(lam : ℂ) * (u : ℂ) * I))
    with hF
  have hderiv : ∀ u, HasDerivAt F (rodVel a lam u) u := by
    intro u
    have h1 : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 u := (hasDerivAt_id u).ofReal_comp
    have := h1.sub ((hasDerivAt_rodLog ha0 ha lam u).const_mul (I / lam))
    have key : ∀ e : ℂ, 1 - (a : ℂ) * e ≠ 0 →
        (1 - (a : ℂ) * e)⁻¹ = 1 - I / lam * (-(a : ℂ) * (e * (-(lam : ℂ) * 1 * I)) / (1 - (a : ℂ) * e)) := by
      intro e he
      field_simp
      ring_nf
      rw [Complex.I_sq]
      ring
    convert this using 1
    exact key _ (rod_ne_zero ha0 ha lam u)
  have hcont : Continuous (rodVel a lam) := by
    unfold rodVel
    exact Continuous.inv₀ (by fun_prop) (fun u => rod_ne_zero ha0 ha lam u)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u) (hcont.intervalIntegrable _ _)]
  simp only [hF]
  push_cast
  simp only [mul_zero, zero_mul, Complex.exp_zero, mul_one]
  ring

/-- The arcade repeats every rod period `2π/λ`, shifted by `2π/λ` along the drift. -/
theorem oneRodTrail_periodic {a lam : ℝ} (ha0 : 0 ≤ a) (ha : a < 1) (hlam : lam ≠ 0) (t : ℝ) :
    ∫ u in (0 : ℝ)..(t + 2 * π / lam), rodVel a lam u =
      (∫ u in (0 : ℝ)..t, rodVel a lam u) + ((2 * π / lam : ℝ) : ℂ) := by
  have hlam' : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam
  rw [oneRodTrail_eq ha0 ha hlam, oneRodTrail_eq ha0 ha hlam]
  have hper : exp (-(lam : ℂ) * (((t + 2 * π / lam : ℝ)) : ℂ) * I) = exp (-(lam : ℂ) * (t : ℂ) * I) := by
    have : -(lam : ℂ) * (((t + 2 * π / lam : ℝ)) : ℂ) * I = -(lam : ℂ) * (t : ℂ) * I + (-1 : ℤ) * (2 * π * I) := by
      push_cast; field_simp; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hper]; push_cast; ring

/-- **It never stops**: speed `≥ 1/(1+a)`. -/
theorem oneRod_speed_ge {a : ℝ} (ha0 : 0 ≤ a) (ha : a < 1) (lam u : ℝ) :
    1 / (1 + a) ≤ ‖rodVel a lam u‖ := by
  unfold rodVel
  rw [norm_inv]
  have hpos : 0 < ‖1 - (a : ℂ) * exp (-(lam : ℂ) * (u : ℂ) * I)‖ := norm_pos_iff.mpr (rod_ne_zero ha0 ha lam u)
  have hle : ‖1 - (a : ℂ) * exp (-(lam : ℂ) * (u : ℂ) * I)‖ ≤ 1 + a := by
    calc ‖1 - (a : ℂ) * exp (-(lam : ℂ) * (u : ℂ) * I)‖ ≤ ‖(1 : ℂ)‖ + ‖(a : ℂ) * exp (-(lam : ℂ) * (u : ℂ) * I)‖ :=
          norm_sub_le _ _
      _ = 1 + a := by rw [norm_one, norm_mul, norm_rod_exp, mul_one, Complex.norm_real, Real.norm_of_nonneg ha0]
  rw [one_div]
  exact inv_anti₀ hpos hle

/-- **The arcade's height**: for `λ > 0` the trail stays in `-(log((1+a)/(1-a)))/λ ≤ Im ≤ 0`. -/
theorem oneRodTrail_im_mem {a lam : ℝ} (ha0 : 0 ≤ a) (ha : a < 1) (hlam : 0 < lam) (t : ℝ) :
    (∫ u in (0 : ℝ)..t, rodVel a lam u).im ∈ Icc (-(Real.log ((1 + a) / (1 - a))) / lam) 0 := by
  rw [oneRodTrail_eq ha0 ha hlam.ne']
  set w : ℂ := 1 - (a : ℂ) * exp (-(lam : ℂ) * (t : ℂ) * I) with hw
  have hw0 : w ≠ 0 := rod_ne_zero ha0 ha lam t
  have h1a : (0 : ℝ) < 1 - a := by linarith
  have hlog1 : Complex.log (1 - (a : ℂ)) = ((Real.log (1 - a) : ℝ) : ℂ) := by
    rw [show (1 - (a : ℂ)) = ((1 - a : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_log h1a.le]
  have him : ((t : ℂ) + I / lam * (Complex.log (1 - a) - Complex.log w)).im =
      (Real.log (1 - a) - Real.log ‖w‖) / lam := by
    rw [hlog1]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.div_re, Complex.div_im,
      Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.log_re,
      Complex.normSq_ofReal]
    field_simp
    ring
  have hnw_le : ‖w‖ ≤ 1 + a := by
    calc ‖w‖ ≤ ‖(1 : ℂ)‖ + ‖(a : ℂ) * exp (-(lam : ℂ) * (t : ℂ) * I)‖ := norm_sub_le _ _
      _ = 1 + a := by rw [norm_one, norm_mul, norm_rod_exp, mul_one, Complex.norm_real, Real.norm_of_nonneg ha0]
  have hnw_ge : 1 - a ≤ ‖w‖ := by
    have := norm_sub_norm_le (1 : ℂ) ((a : ℂ) * exp (-(lam : ℂ) * (t : ℂ) * I))
    rw [norm_one, norm_mul, norm_rod_exp, mul_one, Complex.norm_real, Real.norm_of_nonneg ha0] at this
    linarith
  have hnw_pos : 0 < ‖w‖ := by linarith
  rw [him]
  constructor
  · rw [div_le_div_iff_of_pos_right hlam, Real.log_div (by linarith) h1a.ne']
    have := Real.log_le_log hnw_pos hnw_le
    linarith
  · rw [div_nonpos_iff]
    right
    exact ⟨by linarith [Real.log_le_log h1a hnw_ge], hlam.le⟩

end Generations
