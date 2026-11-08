import Mathlib

open Quaternion Real

namespace Generations

/-!
# Imaginary calculus (2026-10-28 (35))

* 2D: `deriv_along_imaginary` — for a complex-differentiable `f`, the derivative along the imaginary direction is
  `i·f'(z)` (Cauchy–Riemann). `complex_sq_quotient`: `((z+h)² − z²)/h = 2z + h` in every direction `h`.
* 4D: `quat_sq_dir_i`, `quat_sq_dir_j` — for `q²` at `q = i` the difference quotient is `(2+t)i` along `i` but `t·j`
  along `j`: `2i` versus `0`, so `q²` has no quaternion derivative. Depth breaks naive calculus.
  `quat_sq_dir_limit`: along `u = c·i + s·j` the limit is `2c·u`, so the directional derivatives fill a circle
  through `0` and `2i`.
* Imaginary order: `imag_order_clock` — `(−i·L)^{iβ} = e^{βπ/2}·L^{iβ}` (`L > 0`): an order-`iβ` derivative of the
  clock `e^{−it log p}` multiplies it by `e^{βπ/2}(log p)^{iβ}`, a second clock running at `log log p`.
  `second_clock_two_backwards` (`log log 2 < 0`), `second_clock_forward` (`log log p > 0` for `p ≥ 3`).
* Across the line: `re_inv_sub` — `Re 1/(s − ρ) = (Re s − Re ρ)/|s − ρ|²`: each zero adds to `∂_σ log|ξ|` a term that is
  positive exactly to its right (the wall; dipole in `WallLaw`).
-/

/-- **The derivative along the imaginary direction is `i` times the derivative** (Cauchy–Riemann). -/
theorem deriv_along_imaginary {f : ℂ → ℂ} {z f' : ℂ} (hf : HasDerivAt f f' z) :
    HasDerivAt (fun y : ℝ => f (z + (y : ℂ) * Complex.I)) (Complex.I * f') 0 := by
  have h1 : HasDerivAt (fun y : ℝ => z + (y : ℂ) * Complex.I) Complex.I 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const Complex.I
    simpa using this.const_add z
  have h2 : HasDerivAt f f' ((fun y : ℝ => z + (y : ℂ) * Complex.I) 0) := by simpa using hf
  have := h2.comp (0 : ℝ) h1
  rw [mul_comm] at this
  exact this

/-- In `ℂ` the difference quotient of `z²` is `2z + h` whatever the direction of `h`. -/
theorem complex_sq_quotient (z h : ℂ) (hh : h ≠ 0) : ((z + h) ^ 2 - z ^ 2) / h = 2 * z + h := by
  field_simp; ring

/-- **Quaternions: `q²` at `i`, direction `i`.** With `h = t·i` and its inverse `h⁻¹ = −(1/t)·i` (`h·h⁻¹ = 1`), the
quotient `((i + h)² − i²)·h⁻¹` is `(2 + t)·i`. -/
theorem quat_sq_dir_i (t : ℝ) (ht : t ≠ 0) :
    (⟨0, t, 0, 0⟩ : ℍ[ℝ]) * ⟨0, -(1 / t), 0, 0⟩ = 1 ∧
      ((⟨0, 1 + t, 0, 0⟩ : ℍ[ℝ]) ^ 2 - (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) ^ 2) * ⟨0, -(1 / t), 0, 0⟩ = ⟨0, 2 + t, 0, 0⟩ := by
  constructor
  · ext <;> simp; field_simp
  · rw [pow_two, pow_two]; ext <;> simp; field_simp; ring

/-- **Quaternions: `q²` at `i`, direction `j`.** With `h = t·j`, `h⁻¹ = −(1/t)·j`, the quotient is `t·j → 0`, not `2i`:
`q²` has no quaternion derivative. -/
theorem quat_sq_dir_j (t : ℝ) (ht : t ≠ 0) :
    (⟨0, 0, t, 0⟩ : ℍ[ℝ]) * ⟨0, 0, -(1 / t), 0⟩ = 1 ∧
      ((⟨0, 1, t, 0⟩ : ℍ[ℝ]) ^ 2 - (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) ^ 2) * ⟨0, 0, -(1 / t), 0⟩ = ⟨0, 0, t, 0⟩ := by
  constructor
  · ext <;> simp; field_simp
  · rw [pow_two, pow_two]; ext <;> simp

/-- **Imaginary-order derivative of a clock**: `(−i·L)^{iβ} = e^{βπ/2}·L^{iβ}` for `L > 0`. -/
theorem imag_order_clock {L : ℝ} (hL : 0 < L) (β : ℝ) :
    (-Complex.I * (L : ℂ)) ^ (Complex.I * β) = (Real.exp (β * π / 2) : ℂ) * (L : ℂ) ^ (Complex.I * β) := by
  have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hlog : Complex.log (-Complex.I * L) = -(π / 2 : ℝ) * Complex.I + (Real.log L : ℂ) := by
    rw [Complex.log_mul (by simp) hL0, Complex.log_neg_I, Complex.ofReal_log hL.le]
    · push_cast; ring
    · rw [Complex.arg_neg_I, Complex.arg_ofReal_of_nonneg hL.le]
      constructor <;> linarith [pi_pos]
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (by simp) hL0), Complex.cpow_def_of_ne_zero hL0, hlog,
    ← Complex.ofReal_log hL.le, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **Each zero's share of the derivative across the line**: `Re 1/(s − ρ) = (Re s − Re ρ)/|s − ρ|²`. -/
theorem re_inv_sub (s ρ : ℂ) : (1 / (s - ρ)).re = (s.re - ρ.re) / Complex.normSq (s - ρ) := by
  rw [one_div, Complex.inv_re]; simp

/-- It is positive exactly to the right of the zero (for `s ≠ ρ`). -/
theorem re_inv_sub_pos_iff {s ρ : ℂ} (h : s ≠ ρ) : 0 < (1 / (s - ρ)).re ↔ ρ.re < s.re := by
  rw [re_inv_sub]
  have : 0 < Complex.normSq (s - ρ) := Complex.normSq_pos.mpr (sub_ne_zero.mpr h)
  rw [div_pos_iff_of_pos_right this, sub_pos]

/-- **The directional derivatives of `q²` at `i` fill a circle.** For a unit direction `u = c·i + s·j`, the limit of the
difference quotient is `(i·u + u·i)·u⁻¹` with `u⁻¹ = −u`, which equals `2c·u = (2c², 2cs)`: a circle through `0` and `2i`. -/
theorem quat_sq_dir_limit (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    (⟨0, c, s, 0⟩ : ℍ[ℝ]) * (-(⟨0, c, s, 0⟩ : ℍ[ℝ])) = 1 ∧
      ((⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * ⟨0, c, s, 0⟩ + (⟨0, c, s, 0⟩ : ℍ[ℝ]) * ⟨0, 1, 0, 0⟩) * (-(⟨0, c, s, 0⟩ : ℍ[ℝ])) =
        ⟨0, 2 * c * c, 2 * c * s, 0⟩ := by
  constructor
  · ext <;> simp <;> nlinarith [h]
  · ext <;> simp <;> ring

/-- **The second clock of 2 runs backwards**: `log log 2 < 0` (because `2 < e`). -/
theorem second_clock_two_backwards : Real.log (Real.log 2) < 0 := by
  apply Real.log_neg (Real.log_pos (by norm_num))
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have := Real.exp_one_gt_d9; linarith
/-- **Every other prime's second clock runs forwards**: `log log p > 0` for `p ≥ 3` (because `3 > e`). -/
theorem second_clock_forward {p : ℝ} (hp : 3 ≤ p) : 0 < Real.log (Real.log p) := by
  apply Real.log_pos
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  have := Real.exp_one_lt_d9; linarith

end Generations
