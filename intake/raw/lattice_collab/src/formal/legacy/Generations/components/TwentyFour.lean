import Mathlib

open Complex

namespace Generations

/-!
# Twenty-four, depth, and the two heights (2026-10-29 (54))

Owner: "primes up to 24 are key. There is some ratio transcendental … lower dimensional lattices have values that map
to multiple values in the higher dimensional lattice. This gives our lattices a depth … angle, rotation, speed,
+energy, −energy, neutral energy. There is an identity we just don't have … our task, to describe it."

**Twenty-four.**
* `units_mod_24`: every unit mod 24 is `1` or a prime: the units are `1, 5, 7, 11, 13, 17, 19, 23`, so the primes
  `5, …, 23` are exactly the nontrivial residue classes mod 24.
* `prime_sq_mod_24`: every prime `p ≥ 5` has `p² ≡ 1 (mod 24)`. Every prime beyond 3 is a square root of `1` mod 24; with
  `unitsSquareOne_iff_dvd_24` (TrianglePentagon), 24 is the largest modulus with this property: the deepest the half level
  (square roots) reaches.

**Depth: one clock, two heights.** `clockPair p z = p^{iz} + p^{−iz}` (the `+` and `−` half of each prime's clock) is one
entire function of the height `z`.
* `clockPair_eq_cos`, `clockPair_real`: at real height `t` it is `2cos(t log p)`: ζ's clock, oscillating ("neutral",
  modulus one).
* `clockPair_imag`, `clockPair_imag_pos`: at imaginary height `z = −iτ` it is `2cosh(τ log p) > 0`: always positive.
* `lattice_depth`: `p^τ·2cosh(τ log p) = p^{2τ} + 1`. At `τ = ½`: `p + 1` (`depth_quaternion`); at `τ = 3/2`: `p³ + 1`
  (`depth_octonion`). These are the Eisenstein factors in the number of lifts of `p` to the Hurwitz quaternions
  (`24·(p+1)`) and to `E₈` (`240·(1 + p³)`) [STD: Jacobi, the `E₈` theta series]. The lattices' depth is ζ's clock at
  imaginary heights `i/2` and `3i/2`, where it is a positive count; at real heights it is the oscillating clock.
* `clockPair_complex`: at a complex height `t − iτ` the clock is `2cosh(τL)cos(tL) + 2i sinh(τL) sin(tL)`: angle from `t`,
  energy from `τ`. The imaginary height of a lattice count is the same `τ` as its displacement off the critical line at
  real height.
* `depth_three`, `depth_three_irrational`: at `τ = ¼` (dimension 3) the depth factor would be `√p + 1`, which is
  irrational for a prime, so it cannot be a lattice count.
-/

theorem units_mod_24 : ∀ r ∈ Finset.range 24, Nat.Coprime r 24 → r = 1 ∨ r.Prime := by decide

theorem prime_sq_mod_24 {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : p ^ 2 % 24 = 1 := by
  have h2 : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have h3 : p % 3 ≠ 0 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have key : ∀ r < 24, r % 2 = 1 → r % 3 ≠ 0 → r ^ 2 % 24 = 1 := by decide
  rw [Nat.pow_mod]
  apply key (p % 24) (Nat.mod_lt _ (by norm_num))
  · rw [Nat.mod_mod_of_dvd p (by norm_num : 2 ∣ 24)]; exact h2
  · rw [Nat.mod_mod_of_dvd p (by norm_num : 3 ∣ 24)]; exact h3

/-- Each prime's clock as one entire function of the height `z`: the `+` and `−` parts `p^{±iz}`. -/
noncomputable def clockPair (p : ℝ) (z : ℂ) : ℂ := (p : ℂ) ^ (I * z) + (p : ℂ) ^ (-(I * z))

theorem clockPair_eq_cos {p : ℝ} (hp : 0 < p) (z : ℂ) : clockPair p z = 2 * Complex.cos (z * Real.log p) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold clockPair
  rw [Complex.cpow_def_of_ne_zero hp0, Complex.cpow_def_of_ne_zero hp0, ← Complex.ofReal_log hp.le,
    Complex.two_cos]
  congr 1 <;> congr 1 <;> ring

theorem clockPair_real {p : ℝ} (hp : 0 < p) (t : ℝ) : clockPair p t = 2 * Real.cos (t * Real.log p) := by
  rw [clockPair_eq_cos hp]; push_cast; ring

theorem clockPair_imag {p : ℝ} (hp : 0 < p) (τ : ℝ) :
    clockPair p (-I * τ) = 2 * Real.cosh (τ * Real.log p) := by
  rw [clockPair_eq_cos hp, show -I * (τ : ℂ) * (Real.log p : ℂ) = -(((τ * Real.log p : ℝ) : ℂ) * I) by
    push_cast; ring, Complex.cos_neg, Complex.cos_mul_I]
  push_cast; ring

theorem clockPair_imag_pos (p τ : ℝ) : 0 < 2 * Real.cosh (τ * Real.log p) := by
  have := Real.cosh_pos (τ * Real.log p); linarith

/-- **Depth:** `p^τ·2cosh(τ log p) = p^{2τ} + 1`. -/
theorem lattice_depth {p : ℝ} (hp : 0 < p) (τ : ℝ) :
    p ^ τ * (2 * Real.cosh (τ * Real.log p)) = p ^ (2 * τ) + 1 := by
  have e1 : p ^ τ = Real.exp (τ * Real.log p) := by rw [Real.rpow_def_of_pos hp, mul_comm]
  have e2 : p ^ (2 * τ) = Real.exp (τ * Real.log p) ^ 2 := by
    rw [Real.rpow_def_of_pos hp, show Real.log p * (2 * τ) = ((2 : ℕ) : ℝ) * (τ * Real.log p) by push_cast; ring,
      Real.exp_nat_mul]
  have h : Real.exp (τ * Real.log p) * Real.exp (-(τ * Real.log p)) = 1 := by
    rw [← Real.exp_add]; simp
  rw [e1, e2, Real.cosh_eq]
  linear_combination h

theorem depth_quaternion {p : ℝ} (hp : 0 < p) :
    p ^ (1 / 2 : ℝ) * (2 * Real.cosh ((1 / 2 : ℝ) * Real.log p)) = p + 1 := by
  rw [lattice_depth hp, show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]

theorem depth_octonion {p : ℝ} (hp : 0 < p) :
    p ^ (3 / 2 : ℝ) * (2 * Real.cosh ((3 / 2 : ℝ) * Real.log p)) = p ^ 3 + 1 := by
  rw [lattice_depth hp, show (2 : ℝ) * (3 / 2) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- **The clock at a complex height `t − iτ`:** `2cosh(τ log p)·cos(t log p) + 2i·sinh(τ log p)·sin(t log p)`. The real
height `t` gives the angle, the imaginary part `τ` the energy (`τ = 0`: ζ's clock; `t = 0`: a lattice's depth). -/
theorem clockPair_complex {p : ℝ} (hp : 0 < p) (t τ : ℝ) :
    clockPair p (t - I * τ) = 2 * Real.cosh (τ * Real.log p) * Real.cos (t * Real.log p) +
      2 * Real.sinh (τ * Real.log p) * Real.sin (t * Real.log p) * I := by
  rw [clockPair_eq_cos hp, show ((t : ℂ) - I * τ) * (Real.log p : ℂ) =
    ((t * Real.log p : ℝ) : ℂ) - ((τ * Real.log p : ℝ) : ℂ) * I by push_cast; ring,
    Complex.cos_sub, Complex.cos_mul_I, Complex.sin_mul_I]
  push_cast
  ring

/-- **The missing dimension's depth.** At displacement `τ = ¼` (dimension 3, between the composition dimensions 2 and
4) the depth factor would be `p^{2τ} + 1 = √p + 1`. -/
theorem depth_three {p : ℝ} (hp : 0 < p) :
    p ^ (1 / 4 : ℝ) * (2 * Real.cosh ((1 / 4 : ℝ) * Real.log p)) = Real.sqrt p + 1 := by
  rw [lattice_depth hp, show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]

/-- …and for a prime `p` it is irrational, so it cannot be a count of lattice points. -/
theorem depth_three_irrational {p : ℕ} (hp : p.Prime) : Irrational (Real.sqrt p + 1) := by
  simpa using Irrational.add_natCast hp.irrational_sqrt 1

end Generations
