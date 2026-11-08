import Mathlib

open Quaternion

namespace Generations

/-!
# Depth: imaginary numbers in 1D, 2D, 3D, 4D (2026-10-28 (34))

* 1D: `complex_sq_eq_neg_one_iff` (only ±i). 3D: `pure_unit_sq` (a sphere of i's), `pure_mul_dot_cross` (uv = −u·v + u×v);
  2D is not closed: `plane_mul_leaves_plane`.
* Which primes stay closed: `square_stays` (p ≡ 3 mod 4), `triangle_stays` (p ≡ 2 mod 3), `three_d_stays` (p ≡ 7 mod 8).
  Which open: `square_opens` (Fermat), `four_d_opens` (Lagrange: all). `triangle_235_in_3d`.
-/

/-- **1D: only two square roots of −1.** In `ℂ`, `z² = −1 ⇔ z = i ∨ z = −i`. -/
theorem complex_sq_eq_neg_one_iff (z : ℂ) : z ^ 2 = -1 ↔ z = Complex.I ∨ z = -Complex.I := by
  constructor
  · intro h
    have : (z - Complex.I) * (z + Complex.I) = 0 := by
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination h - hI
    rcases mul_eq_zero.mp this with h1 | h1
    · left; linear_combination h1
    · right; linear_combination h1
  · rintro (rfl | rfl) <;> simp [Complex.I_sq]

/-- **3D: a sphere of square roots of −1.** Every pure quaternion of unit length squares to `−1`. -/
theorem pure_unit_sq (b c d : ℝ) (h : b ^ 2 + c ^ 2 + d ^ 2 = 1) :
    (⟨0, b, c, d⟩ : ℍ[ℝ]) ^ 2 = -1 := by
  rw [pow_two]
  ext <;> simp <;> nlinarith [h]

/-- **The product of two imaginary vectors is −(dot) + (cross)**: `uv = −u·v + u×v`. -/
theorem pure_mul_dot_cross (b c d b' c' d' : ℝ) :
    (⟨0, b, c, d⟩ : ℍ[ℝ]) * ⟨0, b', c', d'⟩ =
      ⟨-(b * b' + c * c' + d * d'), c * d' - d * c', d * b' - b * d', b * c' - c * b'⟩ := by
  ext <;> simp <;> ring

/-- **2D imaginary is not closed**: two imaginary vectors in the `i, j` plane multiply to a real part and a `k` part. -/
theorem plane_mul_leaves_plane (b c b' c' : ℝ) :
    (⟨0, b, c, 0⟩ : ℍ[ℝ]) * ⟨0, b', c', 0⟩ = ⟨-(b * b' + c * c'), 0, 0, b * c' - c * b'⟩ := by
  simpa using pure_mul_dot_cross b c 0 b' c' 0

/-- **2D square world: p ≡ 3 (mod 4) stays on the line** (is never `a² + b²`). -/
theorem square_stays (a b k : ℤ) : a ^ 2 + b ^ 2 ≠ 4 * k + 3 := by
  intro h
  have h' := congrArg (Int.cast : ℤ → ZMod 4) h
  push_cast at h'
  have h4 : ((4 : ℤ) : ZMod 4) = 0 := by decide
  rw [show ((4 : ZMod 4)) = 0 by decide, zero_mul, zero_add] at h'
  generalize (a : ZMod 4) = x at h'
  generalize (b : ZMod 4) = y at h'
  revert x y; decide

/-- **2D triangle world: p ≡ 2 (mod 3) stays on the line** (is never `a² − ab + b²`). -/
theorem triangle_stays (a b k : ℤ) : a ^ 2 - a * b + b ^ 2 ≠ 3 * k + 2 := by
  intro h
  have h' := congrArg (Int.cast : ℤ → ZMod 3) h
  push_cast at h'
  rw [show ((3 : ZMod 3)) = 0 by decide, zero_mul, zero_add] at h'
  generalize (a : ZMod 3) = x at h'
  generalize (b : ZMod 3) = y at h'
  revert x y; decide

/-- **3D imaginary: p ≡ 7 (mod 8) stays closed** (is never `a² + b² + c²`); 23 and 47 among them. -/
theorem three_d_stays (a b c k : ℤ) : a ^ 2 + b ^ 2 + c ^ 2 ≠ 8 * k + 7 := by
  intro h
  have h' := congrArg (Int.cast : ℤ → ZMod 8) h
  push_cast at h'
  rw [show ((8 : ZMod 8)) = 0 by decide, zero_mul, zero_add] at h'
  generalize (a : ZMod 8) = x at h'
  generalize (b : ZMod 8) = y at h'
  generalize (c : ZMod 8) = z at h'
  revert x y z; decide

/-- **2D: every prime not ≡ 3 (mod 4) opens** (Fermat; Mathlib `Nat.Prime.sq_add_sq`). -/
theorem square_opens {p : ℕ} [Fact p.Prime] (hp : p % 4 ≠ 3) : ∃ a b : ℕ, a ^ 2 + b ^ 2 = p :=
  Nat.Prime.sq_add_sq hp

/-- **4D: every prime opens** (Lagrange; Mathlib `Nat.sum_four_squares`). -/
theorem four_d_opens (p : ℕ) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = p :=
  Nat.sum_four_squares p

/-- The triangle over 2, 3, 5 in 3D: `i + j`, `i + j + k`, `i + 2j` have squared lengths 2, 3, 5 and are not collinear
(the cross product of the two edges is non-zero). -/
theorem triangle_235_in_3d :
    (1 : ℤ) ^ 2 + 1 ^ 2 + 0 ^ 2 = 2 ∧ (1 : ℤ) ^ 2 + 1 ^ 2 + 1 ^ 2 = 3 ∧ (1 : ℤ) ^ 2 + 2 ^ 2 + 0 ^ 2 = 5 ∧
      -- edges e₁ = (0,0,1), e₂ = (0,1,0); e₁ × e₂ = (−1, 0, 0) ≠ 0
      ((0 : ℤ) * 0 - 1 * 1, (1 : ℤ) * 0 - 0 * 0, (0 : ℤ) * 1 - 0 * 0) ≠ (0, 0, 0) := by decide

end Generations
