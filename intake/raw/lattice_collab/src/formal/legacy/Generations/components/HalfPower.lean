import Mathlib

open Real Complex

namespace Generations

/-!
# The half-power map on prime clocks (2026-10-29 (44))

The clock of `x > 0` at height `t` is `x^{−it} = e^{−it log x}`. The half-power map sends it to the clock at half height,
`x^{−it/2}`.

* `halfClock_sq`: it squares to the clock. `halfClock_mul`: it is multiplicative (cross-prime, consistent on all integers).
* **`halfClock_pm_one_of_anchored`**: on an anchored point (clock = 1) it is `±1`, a quadratic character on the aligned
  points, the role of `g^{(q−1)/2}` in Stepanov's proof.
* `sin_sq_half_eq_im_sq`: `sin²(t log x/2) = (Im of the half clock)²`, so the gate's sine floor (`Gate.lean`) is the
  imaginary mass of the half-clocks.
* **`halfClock_deriv_norm`**: it is STEEP, `|d/du e^{−itu/2}| = |t|/2` at every `u = log x`. Stepanov's half-Frobenius is
  inseparable (derivative 0); the half-height clock is its opposite, which is the exact missing property.
-/

/-- The clock of `x` at height `t` (as a function of `u = log x`). -/
noncomputable def clockU (t u : ℝ) : ℂ := Complex.exp (-(t * u) * Complex.I)

/-- The half-height clock. -/
noncomputable def halfClockU (t u : ℝ) : ℂ := Complex.exp (-(t / 2 * u) * Complex.I)

/-- **It squares to the clock.** -/
theorem halfClock_sq (t u : ℝ) : halfClockU t u ^ 2 = clockU t u := by
  unfold halfClockU clockU
  rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

/-- **It is multiplicative**: the half-clock of a product (`u + v = log(xy)`) is the product of half-clocks. -/
theorem halfClock_mul (t u v : ℝ) : halfClockU t (u + v) = halfClockU t u * halfClockU t v := by
  unfold halfClockU; rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- **On anchored points it is `±1`.** -/
theorem halfClock_pm_one_of_anchored {t u : ℝ} (h : clockU t u = 1) :
    halfClockU t u = 1 ∨ halfClockU t u = -1 := by
  have h2 : halfClockU t u ^ 2 = 1 := by rw [halfClock_sq, h]
  have : (halfClockU t u - 1) * (halfClockU t u + 1) = 0 := by linear_combination h2
  rcases mul_eq_zero.mp this with h' | h'
  · left; linear_combination h'
  · right; linear_combination h'

/-- **The sine floor is the imaginary mass of the half-clocks:** `sin²(t u/2) = (Im halfClock)²`. -/
theorem sin_sq_half_eq_im_sq (t u : ℝ) : Real.sin (t * u / 2) ^ 2 = (halfClockU t u).im ^ 2 := by
  unfold halfClockU
  rw [show -(↑t / 2 * ↑u) * Complex.I = ((-(t / 2 * u) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  rw [show t / 2 * u = t * u / 2 by ring]; ring

/-- **It is steep:** `d/du halfClock = −(it/2)·halfClock`, of modulus `|t|/2`. -/
theorem halfClock_hasDerivAt (t u : ℝ) :
    HasDerivAt (fun u : ℝ => halfClockU t u) (-(t / 2 : ℂ) * Complex.I * halfClockU t u) u := by
  unfold halfClockU
  have h : HasDerivAt (fun u : ℝ => -(t / 2 * (u : ℂ)) * Complex.I) (-(t / 2 : ℂ) * Complex.I) u := by
    have := ((hasDerivAt_id (u : ℝ)).ofReal_comp).const_mul (-(t / 2 : ℂ) * Complex.I)
    convert this using 1
    · funext x; simp; ring
    · simp
  have := h.cexp
  convert this using 1
  ring

theorem halfClock_deriv_norm (t u : ℝ) : ‖-(t / 2 : ℂ) * Complex.I * halfClockU t u‖ = |t| / 2 := by
  unfold halfClockU
  rw [norm_mul, norm_mul, Complex.norm_I, mul_one,
    show -(↑t / 2 * ↑u) * Complex.I = ((-(t / 2 * u) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one, norm_neg]
  rw [show ((t : ℂ) / 2) = ((t / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_div]
  norm_num

end Generations
