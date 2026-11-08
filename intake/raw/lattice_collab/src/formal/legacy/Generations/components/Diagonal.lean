import Mathlib

open Complex
open scoped Real

namespace Generations

/-!
# The diagonal and the rotation–energy lock (2026-10-29 (61))

Owner: "let's test the L-functions exactly on that diagonal. I was also wondering if we can't see this from the quadratic
and we have to step out to the quartic to see it".

**The diagonal: one place goes clockless.** For a split prime `p = ππ′` of a real quadratic field, with half-logs
`u = log|π|`, `u′ = log|π′|` (`u + u′ = log p`), the hyperbolic character `|π/π′|^{ir}` times ζ's clock `p^{−it}` is
`exp(−i((t − r)u + (t + r)u′))` (`diagonal_clock`). On the diagonal `t = r` the first place is at real height: it has
no clock, and the second runs at double speed (`diagonal_clockless`). This is the conductor drop, read prime by prime.

**The quartic field `ℚ(ζ₈) = ℚ(i, √2)`.** Its two complex places are `σ₁ : ζ₈ ↦ ζ₈` and `σ₂ : ζ₈ ↦ ζ₈³`, with
`σ₁(√2) = √2` and `σ₂(√2) = −√2` (`sigma1_sqrt2`, `sigma2_sqrt2`); hence `σ₂(1 + √2) = 1 − √2 < 0` (`conj_eps_neg`),
and `|1 − √2| = (1 + √2)⁻¹` (`abs_conj_eps`). The units are `ζ₈` (rotation) times `ε = 1 + √2` (energy).
* `eps_place_value`: a character of infinity type `(a₁, a₂; τ₁, τ₂)` takes the value
  `(−1)^{a₂}·exp(2i(τ₁ − τ₂) log ε)` at `ε`: the sign of `ε` at `σ₂` becomes the rotation `(−1)^{a₂}`.
* `zeta8_rotation_lock`: trivial on `ζ₈` forces `8 ∣ a₁ + 3a₂`, so `a₁ ≡ a₂ (mod 2)`.
* `parity_lock`, `parity_lock_ne`: `(−1)^m·exp(ix) = 1` forces `x ∈ π(2ℤ − m)`; for odd `m`, `x ≠ 0`.
* `zeta8_lock`: an unramified character of `ℚ(ζ₈)` has `2(τ₁ − τ₂) log ε ∈ π(2ℤ − a₂)`. An odd rotation forces a
  nonzero, half-quantum energy split: rotation and energy cannot be separated.
* `zeta8_lock_nonvacuous`: PARI's basis character `(a₁, a₂) = (1, −3)`, `τ₁ = −τ₂ = π/(4 log ε)` satisfies both unit
  conditions (so the lock is attained).

Findings recorded with this file (numerics are discovery only; see OBLIGATIONS (61)):
* the loop method (Hecke L as Fourier modes of the Epstein zeta along the closed geodesic) validated for `k ≥ 1`
  to 1e-9 against the direct series, and against PARI (all zeros of `L(ξ_k)`, `ℚ(√2)`, inside the zeros of the
  base change to `ℚ(ζ₈)`);
* on the diagonal, quadratic and quartic, the values are generic and the zero gap widens (the conductor drop): no
  constraint on ζ's clocks (KILL as a route);
* up the tower `ℚ(ζ₈), ℚ(ζ₁₆), ℚ(ζ₃₂)` the frequency along `ε` stays in `(π/log ε)ℤ`, the same set as for `ℚ(√2)` with
  its sign characters. What the quartic field changes is where the half-quantum lives: in `ℚ(√2)` on the sign, from
  `ℚ(ζ₈)` on an odd rotation.
-/

/-- The hyperbolic character times ζ's clock at a split prime: the two places run at heights `t − r` and `t + r`. -/
theorem diagonal_clock (u u' t r : ℝ) :
    exp (I * r * (u - u')) * exp (-I * t * (u + u')) = exp (-I * ((t - r) * u + (t + r) * u')) := by
  rw [← Complex.exp_add]; congr 1; ring

/-- On the diagonal `t = r` the first place is clockless and the second runs at double speed. -/
theorem diagonal_clockless (u u' r : ℝ) :
    exp (I * r * (u - u')) * exp (-I * r * (u + u')) = exp (-I * (2 * r * u')) := by
  rw [diagonal_clock]; congr 1; ring

theorem sqrt2_gt_one : (1 : ℝ) < √2 := by
  rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem eps_mul_conj : (1 + √2) * (1 - √2) = -1 := by
  have h := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  calc (1 + √2) * (1 - √2) = 1 - √2 * √2 := by ring
    _ = -1 := by rw [h]; norm_num

theorem eps_pos : (0 : ℝ) < 1 + √2 := by have := sqrt2_gt_one; linarith

theorem conj_eps_neg : (1 : ℝ) - √2 < 0 := by have := sqrt2_gt_one; linarith

theorem abs_conj_eps : |(1 : ℝ) - √2| = (1 + √2)⁻¹ := by
  rw [abs_of_neg conj_eps_neg]
  exact eq_inv_of_mul_eq_one_left (by linear_combination -eps_mul_conj)

theorem log_abs_conj_eps : Real.log |(1 : ℝ) - √2| = -Real.log (1 + √2) := by
  rw [abs_conj_eps, Real.log_inv]

/-- `σ₁(√2) = ζ₈ + ζ₈⁻¹ = √2`. -/
theorem sigma1_sqrt2 : exp (2 * π * I / 8) + exp (-(2 * π * I / 8)) = (√2 : ℂ) := by
  have h : 2 * Complex.cos (π / 4) = exp (2 * π * I / 8) + exp (-(2 * π * I / 8)) := by
    rw [Complex.cos]; ring_nf
  rw [← h, show ((π : ℂ) / 4) = ((π / 4 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cos, Real.cos_pi_div_four]
  push_cast; ring

/-- `σ₂(√2) = ζ₈³ + ζ₈⁻³ = −√2`. -/
theorem sigma2_sqrt2 : exp (3 * (2 * π * I / 8)) + exp (-(3 * (2 * π * I / 8))) = -(√2 : ℂ) := by
  have h : 2 * Complex.cos (3 * π / 4) = exp (3 * (2 * π * I / 8)) + exp (-(3 * (2 * π * I / 8))) := by
    rw [Complex.cos]; ring_nf
  have hc : Real.cos (3 * π / 4) = -(√2 / 2) := by
    rw [show 3 * π / 4 = π - π / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
  rw [← h, show (3 * (π : ℂ) / 4) = ((3 * π / 4 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cos, hc]
  push_cast; ring

/-- The value at `ε = 1 + √2` of a character of infinity type `(a₁, a₂; τ₁, τ₂)` on `ℚ(ζ₈)`
(`σ₁ε = 1 + √2 > 0`, `σ₂ε = 1 − √2 < 0`): `(−1)^{a₂}·exp(2i(τ₁ − τ₂) log ε)`. -/
theorem eps_place_value (a₁ a₂ : ℤ) (τ₁ τ₂ : ℝ) :
    (((1 + √2) / |1 + √2| : ℝ) : ℂ) ^ a₁ * (((1 - √2) / |1 - √2| : ℝ) : ℂ) ^ a₂ *
      exp (2 * I * τ₁ * Real.log |1 + √2|) * exp (2 * I * τ₂ * Real.log |1 - √2|) =
    (-1) ^ a₂ * exp (2 * I * (τ₁ - τ₂) * Real.log (1 + √2)) := by
  have h1 : (1 + √2) / |1 + √2| = 1 := by rw [abs_of_pos eps_pos, div_self eps_pos.ne']
  have h2 : (1 - √2) / |1 - √2| = -1 := by
    rw [abs_of_neg conj_eps_neg, div_neg, div_self conj_eps_neg.ne]
  rw [h1, h2, log_abs_conj_eps, abs_of_pos eps_pos]
  have e : exp (2 * I * τ₁ * ((Real.log (1 + √2) : ℝ) : ℂ)) * exp (2 * I * τ₂ * ((-Real.log (1 + √2) : ℝ) : ℂ)) =
      exp (2 * I * (τ₁ - τ₂) * Real.log (1 + √2)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [mul_assoc, e]; simp

/-- The parity lock: `(−1)^m·exp(ix) = 1` forces `x = π(2n − m)`. -/
theorem parity_lock (m : ℤ) (x : ℝ) (h : (-1 : ℂ) ^ m * exp (I * x) = 1) : ∃ n : ℤ, x = π * (2 * n - m) := by
  rw [← Complex.exp_pi_mul_I, ← Complex.exp_int_mul, ← Complex.exp_add, Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  have hc : ((x : ℂ) + m * π) = 2 * π * n := by
    linear_combination (-I) * hn + ((x : ℂ) + m * π - 2 * π * n) * Complex.I_sq
  have hr : x + m * π = 2 * π * n := by exact_mod_cast hc
  linarith

/-- For an odd rotation the energy phase cannot vanish. -/
theorem parity_lock_ne (m : ℤ) (hm : Odd m) (x : ℝ) (h : (-1 : ℂ) ^ m * exp (I * x) = 1) : x ≠ 0 := by
  obtain ⟨n, hn⟩ := parity_lock m x h
  intro hx
  rw [hx] at hn
  have h0 : (2 * n - m : ℝ) = 0 := by
    rcases mul_eq_zero.1 hn.symm with h | h
    · exact absurd h Real.pi_ne_zero
    · exact h
  have : m = 2 * n := by exact_mod_cast (by linarith : (m : ℝ) = 2 * n)
  exact (Int.not_even_iff_odd.2 hm) ⟨n, by omega⟩

/-- The rotation lock: a character trivial on `ζ₈` has `8 ∣ a₁ + 3a₂`, so `a₁ ≡ a₂ (mod 2)`. -/
theorem zeta8_rotation_lock (a₁ a₂ : ℤ)
    (h : exp (2 * π * I / 8) ^ a₁ * (exp (2 * π * I / 8) ^ 3) ^ a₂ = 1) :
    (8 : ℤ) ∣ a₁ + 3 * a₂ ∧ (2 : ℤ) ∣ a₁ - a₂ := by
  have hp : IsPrimitiveRoot (exp (2 * π * I / 8)) 8 := by exact_mod_cast Complex.isPrimitiveRoot_exp 8 (by norm_num)
  have hne : exp (2 * π * I / 8) ≠ 0 := Complex.exp_ne_zero _
  have h8 : (8 : ℤ) ∣ a₁ + 3 * a₂ := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hne] at h
    have := (hp.zpow_eq_one_iff_dvd _).1 h
    exact_mod_cast this
  exact ⟨h8, by omega⟩

/-- The rotation–energy lock for `ℚ(ζ₈)`: a character trivial on both units `ζ₈` and `ε = 1 + √2` has
`a₁ ≡ a₂ (mod 2)` and `2(τ₁ − τ₂) log ε ∈ π(2ℤ − a₂)`; an odd rotation forces `τ₁ ≠ τ₂`. -/
theorem zeta8_lock (a₁ a₂ : ℤ) (τ₁ τ₂ : ℝ)
    (hrot : exp (2 * π * I / 8) ^ a₁ * (exp (2 * π * I / 8) ^ 3) ^ a₂ = 1)
    (heps : (((1 + √2) / |1 + √2| : ℝ) : ℂ) ^ a₁ * (((1 - √2) / |1 - √2| : ℝ) : ℂ) ^ a₂ *
      exp (2 * I * τ₁ * Real.log |1 + √2|) * exp (2 * I * τ₂ * Real.log |1 - √2|) = 1) :
    (2 : ℤ) ∣ a₁ - a₂ ∧ (∃ n : ℤ, 2 * (τ₁ - τ₂) * Real.log (1 + √2) = π * (2 * n - a₂)) ∧
      (Odd a₂ → τ₁ ≠ τ₂) := by
  rw [eps_place_value] at heps
  have heps' : (-1 : ℂ) ^ a₂ * exp (I * ((2 * (τ₁ - τ₂) * Real.log (1 + √2) : ℝ) : ℂ)) = 1 := by
    rw [show I * ((2 * (τ₁ - τ₂) * Real.log (1 + √2) : ℝ) : ℂ) = 2 * I * (τ₁ - τ₂) * Real.log (1 + √2) by
      push_cast; ring]
    exact heps
  refine ⟨(zeta8_rotation_lock a₁ a₂ hrot).2, parity_lock a₂ _ heps', fun hodd heq => ?_⟩
  apply parity_lock_ne a₂ hodd _ heps'
  rw [heq]; ring

/-- Non-vacuity: PARI's basis character of `ℚ(ζ₈)` (`a₁ = 1`, `a₂ = −3`, `τ₁ = −τ₂ = π/(4 log ε)`) satisfies both unit
conditions; its rotation is odd, so its energy split is the half quantum `π/(2 log ε)`. -/
theorem zeta8_lock_nonvacuous :
    exp (2 * π * I / 8) ^ (1 : ℤ) * (exp (2 * π * I / 8) ^ 3) ^ (-3 : ℤ) = 1 ∧
    (((1 + √2) / |1 + √2| : ℝ) : ℂ) ^ (1 : ℤ) * (((1 - √2) / |1 - √2| : ℝ) : ℂ) ^ (-3 : ℤ) *
      exp (2 * I * ((π / (4 * Real.log (1 + √2)) : ℝ) : ℂ) * Real.log |1 + √2|) *
      exp (2 * I * ((-(π / (4 * Real.log (1 + √2))) : ℝ) : ℂ) * Real.log |1 - √2|) = 1 := by
  have hl : Real.log (1 + √2) ≠ 0 := (Real.log_pos (by linarith [sqrt2_gt_one])).ne'
  constructor
  · have hp : IsPrimitiveRoot (exp (2 * π * I / 8)) 8 := by
      exact_mod_cast Complex.isPrimitiveRoot_exp 8 (by norm_num)
    have hne : exp (2 * π * I / 8) ≠ 0 := Complex.exp_ne_zero _
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hne]
    exact (hp.zpow_eq_one_iff_dvd _).2 (by norm_num)
  · rw [eps_place_value]
    have hx : (2 : ℂ) * I * (((π / (4 * Real.log (1 + √2)) : ℝ) : ℂ) - ((-(π / (4 * Real.log (1 + √2))) : ℝ) : ℂ)) *
        (Real.log (1 + √2) : ℂ) = π * I := by
      have hlc : (Real.log (1 + √2) : ℂ) ≠ 0 := by exact_mod_cast hl
      push_cast; field_simp; ring
    rw [hx, Complex.exp_pi_mul_I]
    norm_num

end Generations
