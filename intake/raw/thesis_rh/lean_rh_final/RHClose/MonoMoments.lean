import RiemannHypothesis.MatrixBlock

/-!
# MonoMoments -- closed recurrences for the block-pencil moments

`MatrixBlock.blockMat_eq` writes every entry of the block pencil through the
moments

* `monoCosh a j = ∫_{−a}^{a} w^{2j} cosh(w/2) dw`,
* `monoCos a j τ = ∫_{−a}^{a} w^{2j} cos(τw) dw`.

No corpus has closed forms for them (searched `monoCos`, `monoCosh`,
`integral_pow_mul_cos`, `integral_pow_mul_cosh`, `integral_mul_cos`).  Two
integrations by parts give exact recurrences in `j`, which make every moment an
explicit elementary expression in `a`, `τ`, `sin(aτ)`, `cos(aτ)`, `sinh(a/2)`,
`cosh(a/2)` — the first input of a certified pencil.

For `a ≥ 0`:

* `monoCosh a 0 = 4 sinh(a/2)`;
* `monoCosh a (j+1) = 4a^{2j+2} sinh(a/2) − 16(j+1)a^{2j+1} cosh(a/2)
    + 8(j+1)(2j+1) · monoCosh a j`;
* `monoCos a j 0 = 2a^{2j+1}/(2j+1)`;
* for `τ ≠ 0`: `monoCos a 0 τ = 2 sin(aτ)/τ` and
  `monoCos a (j+1) τ = 2a^{2j+2} sin(aτ)/τ + 4(j+1)a^{2j+1} cos(aτ)/τ²
    − (2j+2)(2j+1)/τ² · monoCos a j τ`.

Checked by Taylor expansion at `j = 1`: `2a³/3 + a⁵/20` and `→ 2a³/3` as `τ → 0`.
-/

namespace RHClose.MonoMoments

open RiemannHypothesis RiemannHypothesis.WindowL2 RiemannHypothesis.MatrixBlock
open MeasureTheory

noncomputable section

variable {a : ℝ}

/-! ## §0 Helpers: box integral as an interval integral, and the four antiderivatives -/

/-- The box set-integral of an arbitrary integrand is the interval integral over `[-a,a]`.
Same route as `RHClose.LegendreBlock.integral_box_pow`. -/
theorem integral_box_eq (ha : 0 ≤ a) (f : ℝ → ℝ) :
    (∫ w in box a, f w) = ∫ w in (-a)..a, f w := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -a ≤ a)]

/-- `2 sinh(w/2)` is the antiderivative of `cosh(w/2)`. -/
theorem hasDerivAt_two_sinh_half (w : ℝ) :
    HasDerivAt (fun w : ℝ => 2 * Real.sinh (w / 2)) (Real.cosh (w / 2)) w := by
  have h : HasDerivAt (fun w : ℝ => 2 * Real.sinh (w / 2))
      (2 * (Real.cosh (w / 2) * (1 / 2))) w :=
    (((hasDerivAt_id' (x := w)).div_const 2)).sinh.const_mul 2
  have heq : (2 : ℝ) * (Real.cosh (w / 2) * (1 / 2)) = Real.cosh (w / 2) := by ring
  rwa [heq] at h

/-- `2 cosh(w/2)` is the antiderivative of `sinh(w/2)`. -/
theorem hasDerivAt_two_cosh_half (w : ℝ) :
    HasDerivAt (fun w : ℝ => 2 * Real.cosh (w / 2)) (Real.sinh (w / 2)) w := by
  have h : HasDerivAt (fun w : ℝ => 2 * Real.cosh (w / 2))
      (2 * (Real.sinh (w / 2) * (1 / 2))) w :=
    (((hasDerivAt_id' (x := w)).div_const 2)).cosh.const_mul 2
  have heq : (2 : ℝ) * (Real.sinh (w / 2) * (1 / 2)) = Real.sinh (w / 2) := by ring
  rwa [heq] at h

/-- `sin(τw)/τ` is the antiderivative of `cos(τw)`, for `τ ≠ 0`. -/
theorem hasDerivAt_sin_div (τ w : ℝ) (hτ : τ ≠ 0) :
    HasDerivAt (fun w : ℝ => Real.sin (τ * w) / τ) (Real.cos (τ * w)) w := by
  have h : HasDerivAt (fun w : ℝ => Real.sin (τ * w) / τ)
      (Real.cos (τ * w) * (τ * 1) / τ) w :=
    (((hasDerivAt_id' (x := w)).const_mul τ)).sin.div_const τ
  have heq : Real.cos (τ * w) * (τ * 1) / τ = Real.cos (τ * w) := by field_simp
  rwa [heq] at h

/-- `-cos(τw)/τ` is the antiderivative of `sin(τw)`, for `τ ≠ 0`. -/
theorem hasDerivAt_neg_cos_div (τ w : ℝ) (hτ : τ ≠ 0) :
    HasDerivAt (fun w : ℝ => - Real.cos (τ * w) / τ) (Real.sin (τ * w)) w := by
  have h : HasDerivAt (fun w : ℝ => - Real.cos (τ * w) / τ)
      (-(-Real.sin (τ * w) * (τ * 1)) / τ) w :=
    ((((hasDerivAt_id' (x := w)).const_mul τ)).cos.neg).div_const τ
  have heq : -(-Real.sin (τ * w) * (τ * 1)) / τ = Real.sin (τ * w) := by field_simp
  rwa [heq] at h

/-! ## §0b Two generic integration-by-parts steps (`w^n` against `cosh(w/2)`, `sinh(w/2)`)

Both proved once, for an arbitrary exponent `n`, via
`intervalIntegral.integral_mul_deriv_eq_deriv_mul` (Mathlib's IBP, cited in the mandate).
`monoCosh_succ` chains them twice and closes the parity/constant bookkeeping. -/

theorem ibp_pow_cosh (a : ℝ) (n : ℕ) :
    (∫ w in (-a)..a, w ^ n * Real.cosh (w / 2))
      = a ^ n * (2 * Real.sinh (a / 2)) - (-a) ^ n * (2 * Real.sinh ((-a) / 2))
        - (n : ℝ) * ∫ w in (-a)..a, w ^ (n - 1) * (2 * Real.sinh (w / 2)) := by
  have hu' : IntervalIntegrable (fun w : ℝ => (n : ℝ) * w ^ (n - 1)) volume (-a) a :=
    (continuous_const.mul (continuous_pow _)).intervalIntegrable _ _
  have hv' : IntervalIntegrable (fun w : ℝ => Real.cosh (w / 2)) volume (-a) a :=
    (Real.continuous_cosh.comp (continuous_id.div_const 2)).intervalIntegrable _ _
  have H := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun w : ℝ => w ^ n) (v := fun w : ℝ => 2 * Real.sinh (w / 2))
    (u' := fun w : ℝ => (n : ℝ) * w ^ (n - 1)) (v' := fun w : ℝ => Real.cosh (w / 2))
    (fun w _ => hasDerivAt_pow n w) (fun w _ => hasDerivAt_two_sinh_half w) hu' hv'
  rw [H]
  simp only [mul_assoc]
  rw [intervalIntegral.integral_const_mul]

theorem ibp_pow_sinh (a : ℝ) (n : ℕ) :
    (∫ w in (-a)..a, w ^ n * Real.sinh (w / 2))
      = a ^ n * (2 * Real.cosh (a / 2)) - (-a) ^ n * (2 * Real.cosh ((-a) / 2))
        - (n : ℝ) * ∫ w in (-a)..a, w ^ (n - 1) * (2 * Real.cosh (w / 2)) := by
  have hu' : IntervalIntegrable (fun w : ℝ => (n : ℝ) * w ^ (n - 1)) volume (-a) a :=
    (continuous_const.mul (continuous_pow _)).intervalIntegrable _ _
  have hv' : IntervalIntegrable (fun w : ℝ => Real.sinh (w / 2)) volume (-a) a :=
    (Real.continuous_sinh.comp (continuous_id.div_const 2)).intervalIntegrable _ _
  have H := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun w : ℝ => w ^ n) (v := fun w : ℝ => 2 * Real.cosh (w / 2))
    (u' := fun w : ℝ => (n : ℝ) * w ^ (n - 1)) (v' := fun w : ℝ => Real.sinh (w / 2))
    (fun w _ => hasDerivAt_pow n w) (fun w _ => hasDerivAt_two_cosh_half w) hu' hv'
  rw [H]
  simp only [mul_assoc]
  rw [intervalIntegral.integral_const_mul]

theorem monoCosh_zero (ha : 0 ≤ a) : monoCosh a 0 = 4 * Real.sinh (a / 2) := by
  unfold monoCosh
  simp only [mul_zero, pow_zero, one_mul]
  rw [integral_box_eq ha]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun w _ => hasDerivAt_two_sinh_half w)
    ((Real.continuous_cosh.comp (continuous_id.div_const 2)).intervalIntegrable _ _)]
  rw [neg_div, Real.sinh_neg]
  ring

theorem monoCosh_succ (ha : 0 ≤ a) (j : ℕ) :
    monoCosh a (j + 1) =
      4 * a ^ (2 * j + 2) * Real.sinh (a / 2)
        - 16 * ((j : ℝ) + 1) * a ^ (2 * j + 1) * Real.cosh (a / 2)
        + 8 * ((j : ℝ) + 1) * (2 * (j : ℝ) + 1) * monoCosh a j := by
  unfold monoCosh
  simp only [show 2 * (j + 1) = 2 * j + 2 from by ring]
  simp only [integral_box_eq ha]
  have h1 := ibp_pow_cosh a (2 * j + 2)
  have e1 : (2 * j + 2) - 1 = 2 * j + 1 := by omega
  rw [e1] at h1
  have h2 := ibp_pow_sinh a (2 * j + 1)
  have e2 : (2 * j + 1) - 1 = 2 * j := by omega
  rw [e2] at h2
  have hev : ((-a) : ℝ) ^ (2 * j + 2) = a ^ (2 * j + 2) := by
    have hE : Even (2 * j + 2) := ⟨j + 1, by ring⟩
    exact hE.neg_pow a
  have hodd : ((-a) : ℝ) ^ (2 * j + 1) = -a ^ (2 * j + 1) := by
    have hO : Odd (2 * j + 1) := ⟨j, by ring⟩
    exact hO.neg_pow a
  rw [hev, show ((-a) : ℝ) / 2 = -(a / 2) from by ring, Real.sinh_neg] at h1
  rw [hodd, show ((-a) : ℝ) / 2 = -(a / 2) from by ring, Real.cosh_neg] at h2
  have hc1 : (∫ w in (-a)..a, w ^ (2 * j) * (2 * Real.cosh (w / 2)))
      = 2 * ∫ w in (-a)..a, w ^ (2 * j) * Real.cosh (w / 2) := by
    simp only [show ∀ x y : ℝ, x * (2 * y) = 2 * (x * y) from fun x y => by ring]
    rw [intervalIntegral.integral_const_mul]
  rw [hc1] at h2
  have hc2 : (∫ w in (-a)..a, w ^ (2 * j + 1) * (2 * Real.sinh (w / 2)))
      = 2 * ∫ w in (-a)..a, w ^ (2 * j + 1) * Real.sinh (w / 2) := by
    simp only [show ∀ x y : ℝ, x * (2 * y) = 2 * (x * y) from fun x y => by ring]
    rw [intervalIntegral.integral_const_mul]
  rw [hc2, h2] at h1
  rw [h1]
  push_cast
  ring

/-! ## §0c Two more generic integration-by-parts steps (`w^n` against `cos(τw)`, `sin(τw)`,
`τ ≠ 0`), same route as §0b. -/

theorem ibp_pow_cos (a τ : ℝ) (hτ : τ ≠ 0) (n : ℕ) :
    (∫ w in (-a)..a, w ^ n * Real.cos (τ * w))
      = a ^ n * (Real.sin (τ * a) / τ) - (-a) ^ n * (Real.sin (τ * (-a)) / τ)
        - (n : ℝ) * ∫ w in (-a)..a, w ^ (n - 1) * (Real.sin (τ * w) / τ) := by
  have hu' : IntervalIntegrable (fun w : ℝ => (n : ℝ) * w ^ (n - 1)) volume (-a) a :=
    (continuous_const.mul (continuous_pow _)).intervalIntegrable _ _
  have hv' : IntervalIntegrable (fun w : ℝ => Real.cos (τ * w)) volume (-a) a :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have H := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun w : ℝ => w ^ n) (v := fun w : ℝ => Real.sin (τ * w) / τ)
    (u' := fun w : ℝ => (n : ℝ) * w ^ (n - 1)) (v' := fun w : ℝ => Real.cos (τ * w))
    (fun w _ => hasDerivAt_pow n w) (fun w _ => hasDerivAt_sin_div τ w hτ) hu' hv'
  rw [H]
  simp only [mul_assoc]
  rw [intervalIntegral.integral_const_mul]

theorem ibp_pow_sin (a τ : ℝ) (hτ : τ ≠ 0) (n : ℕ) :
    (∫ w in (-a)..a, w ^ n * Real.sin (τ * w))
      = a ^ n * (- Real.cos (τ * a) / τ) - (-a) ^ n * (- Real.cos (τ * (-a)) / τ)
        - (n : ℝ) * ∫ w in (-a)..a, w ^ (n - 1) * (- Real.cos (τ * w) / τ) := by
  have hu' : IntervalIntegrable (fun w : ℝ => (n : ℝ) * w ^ (n - 1)) volume (-a) a :=
    (continuous_const.mul (continuous_pow _)).intervalIntegrable _ _
  have hv' : IntervalIntegrable (fun w : ℝ => Real.sin (τ * w)) volume (-a) a :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have H := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun w : ℝ => w ^ n) (v := fun w : ℝ => - Real.cos (τ * w) / τ)
    (u' := fun w : ℝ => (n : ℝ) * w ^ (n - 1)) (v' := fun w : ℝ => Real.sin (τ * w))
    (fun w _ => hasDerivAt_pow n w) (fun w _ => hasDerivAt_neg_cos_div τ w hτ) hu' hv'
  rw [H]
  simp only [mul_assoc]
  rw [intervalIntegral.integral_const_mul]

theorem monoCos_at_zero (ha : 0 ≤ a) (j : ℕ) :
    monoCos a j 0 = 2 * a ^ (2 * j + 1) / (2 * (j : ℝ) + 1) := by
  unfold monoCos
  simp only [zero_mul, Real.cos_zero, mul_one]
  rw [integral_box_eq ha, integral_pow, (odd_two_mul_add_one j).neg_pow a]
  push_cast
  ring

theorem monoCos_zero {τ : ℝ} (ha : 0 ≤ a) (hτ : τ ≠ 0) :
    monoCos a 0 τ = 2 * Real.sin (a * τ) / τ := by
  unfold monoCos
  simp only [mul_zero, pow_zero, one_mul]
  rw [integral_box_eq ha]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun w _ => hasDerivAt_sin_div τ w hτ)
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  rw [mul_neg, Real.sin_neg, mul_comm τ a]
  ring

theorem monoCos_succ {τ : ℝ} (ha : 0 ≤ a) (hτ : τ ≠ 0) (j : ℕ) :
    monoCos a (j + 1) τ =
      2 * a ^ (2 * j + 2) * Real.sin (a * τ) / τ
        + 4 * ((j : ℝ) + 1) * a ^ (2 * j + 1) * Real.cos (a * τ) / τ ^ 2
        - (2 * (j : ℝ) + 2) * (2 * (j : ℝ) + 1) / τ ^ 2 * monoCos a j τ := by
  unfold monoCos
  simp only [show 2 * (j + 1) = 2 * j + 2 from by ring]
  simp only [integral_box_eq ha]
  have h1 := ibp_pow_cos a τ hτ (2 * j + 2)
  have e1 : (2 * j + 2) - 1 = 2 * j + 1 := by omega
  rw [e1] at h1
  have h2 := ibp_pow_sin a τ hτ (2 * j + 1)
  have e2 : (2 * j + 1) - 1 = 2 * j := by omega
  rw [e2] at h2
  have hev : ((-a) : ℝ) ^ (2 * j + 2) = a ^ (2 * j + 2) := by
    have hE : Even (2 * j + 2) := ⟨j + 1, by ring⟩
    exact hE.neg_pow a
  have hodd : ((-a) : ℝ) ^ (2 * j + 1) = -a ^ (2 * j + 1) := by
    have hO : Odd (2 * j + 1) := ⟨j, by ring⟩
    exact hO.neg_pow a
  rw [hev, show τ * (-a) = -(τ * a) from by ring, Real.sin_neg] at h1
  rw [hodd, show τ * (-a) = -(τ * a) from by ring, Real.cos_neg] at h2
  have hc1 : (∫ w in (-a)..a, w ^ (2 * j + 1) * (Real.sin (τ * w) / τ))
      = (1 / τ) * ∫ w in (-a)..a, w ^ (2 * j + 1) * Real.sin (τ * w) := by
    simp only [show ∀ x y : ℝ, x * (y / τ) = (1 / τ) * (x * y) from fun x y => by ring]
    rw [intervalIntegral.integral_const_mul]
  rw [hc1] at h1
  have hc2 : (∫ w in (-a)..a, w ^ (2 * j) * (- Real.cos (τ * w) / τ))
      = (-1 / τ) * ∫ w in (-a)..a, w ^ (2 * j) * Real.cos (τ * w) := by
    simp only [show ∀ x y : ℝ, x * (- y / τ) = (-1 / τ) * (x * y) from fun x y => by ring]
    rw [intervalIntegral.integral_const_mul]
  rw [hc2] at h2
  rw [h2] at h1
  rw [h1, mul_comm τ a]
  push_cast
  field_simp
  ring

#print axioms monoCosh_zero
#print axioms monoCosh_succ
#print axioms monoCos_at_zero
#print axioms monoCos_zero
#print axioms monoCos_succ

end

end RHClose.MonoMoments
