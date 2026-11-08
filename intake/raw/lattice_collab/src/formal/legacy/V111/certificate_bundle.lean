import Mathlib


/- Arithmetic lemmas used in the angular-front proof. Integral formulas,
orthogonal projections, and gamma identities remain separate paper inputs. -/
namespace DesertAngularFront

theorem wallis_step (n a : ℝ) (hn : 0 ≤ n)
    (ha : (3 * n + 1) * a ^ 2 ≤ 1) :
    (3 * n + 4) * (a * ((2 * n + 1) / (2 * n + 2))) ^ 2 ≤ 1 := by
  have hd : 0 < 2 * n + 2 := by linarith
  have hc : (3 * n + 4) * (2 * n + 1) ^ 2 ≤
      (3 * n + 1) * (2 * n + 2) ^ 2 := by nlinarith
  have h₁ := mul_le_mul_of_nonneg_right hc (sq_nonneg a)
  have h₂ := mul_le_mul_of_nonneg_right ha (sq_nonneg (2 * n + 2))
  have he : (3 * n + 4) * (a * ((2 * n + 1) / (2 * n + 2))) ^ 2 =
      ((3 * n + 4) * (2 * n + 1) ^ 2 * a ^ 2) / (2 * n + 2) ^ 2 := by
    field_simp [ne_of_gt hd]
  rw [he]
  apply (div_le_iff₀ (sq_pos_of_pos hd)).2
  nlinarith

noncomputable def wallis : ℕ → ℝ
  | 0 => 1
  | n + 1 => wallis n * ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2))

theorem wallis_square (n : ℕ) : (3 * (n : ℝ) + 1) * wallis n ^ 2 ≤ 1 := by
  induction n with
  | zero => norm_num [wallis]
  | succ n ih =>
    have h := wallis_step (n : ℝ) (wallis n) (Nat.cast_nonneg n) ih
    simpa only [wallis, Nat.cast_add, Nat.cast_one, mul_add, mul_one,
      add_assoc, show (3 : ℝ) + 1 = 4 by norm_num] using h

theorem legendre_weight (n a : ℝ)
    (ha : (3 * n + 1) * a ^ 2 ≤ 1) :
    (4 * n + 1) * a ^ 2 ≤ 4 / 3 := by
  nlinarith [sq_nonneg a]

theorem gegenbauer_weight (n a : ℝ) (hn : 0 ≤ n)
    (ha : (3 * n + 1) * a ^ 2 ≤ 1) :
    2 * (2 * n + 1) * (4 * n + 3) * a ^ 2 ≤ 3 * (2 * n + 2) := by
  have hcoef : 2 * (2 * n + 1) * (4 * n + 3) ≤
      3 * (2 * n + 2) * (3 * n + 1) := by nlinarith
  have h₁ := mul_le_mul_of_nonneg_right hcoef (sq_nonneg a)
  have h₂ := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 3 * (2 * n + 2))
  nlinarith

theorem tensor_constant (p t : ℝ) (ht : t ≠ 0) :
    (9 * p / (32 * (t / 8))) * (p / (3 * (t / 8))) ^ 2 =
      16 * p ^ 3 / t ^ 3 := by
  field_simp
  ring

theorem subdimension_factorization (x v w : ℝ) :
    256 * (x * v) * (x * (1 - v)) * ((1 - x) * w) * ((1 - x) * (1 - w)) =
      (4 * x * (1 - x)) ^ 2 * (4 * v * (1 - v)) * (4 * w * (1 - w)) := by
  ring

end DesertAngularFront

#print axioms DesertAngularFront.wallis_step
#print axioms DesertAngularFront.wallis_square
#print axioms DesertAngularFront.legendre_weight
#print axioms DesertAngularFront.gegenbauer_weight
#print axioms DesertAngularFront.tensor_constant
#print axioms DesertAngularFront.subdimension_factorization


/- Polynomial certificate in the exact spherical Mellin coefficient.
This does not formalize harmonic projection, beta integrals or gamma theory. -/
namespace DesertMellin

def numeratorP (z : ℂ) : ℂ :=
  1094112841 * z ^ 8 + 4376451364 * z ^ 7 - 12118827902 * z ^ 6 -
  51674063480 * z ^ 5 + 144062067109 * z ^ 4 + 379353433276 * z ^ 3 +
  158346639312 * z ^ 2 - 40671829800 * z + 30875644800

def positiveFactor (u : ℝ) : ℝ :=
  4376451364 * u ^ 6 + 51674063480 * u ^ 4 + 379353433276 * u ^ 2 +
  40671829800

theorem imaginary_axis_identity (u : ℝ) :
    (numeratorP ((u : ℂ) * Complex.I)).im = -u * positiveFactor u := by
  norm_num [numeratorP, positiveFactor, pow_succ, Complex.mul_re, Complex.mul_im]
  ring

theorem positive_factor (u : ℝ) : 0 < positiveFactor u := by
  unfold positiveFactor
  positivity

theorem imaginary_part_ne_zero (u : ℝ) (hu : u ≠ 0) :
    (numeratorP ((u : ℂ) * Complex.I)).im ≠ 0 := by
  rw [imaginary_axis_identity]
  exact mul_ne_zero (neg_ne_zero.mpr hu) (ne_of_gt (positive_factor u))

theorem numerator_ne_zero (u : ℝ) (hu : u ≠ 0) :
    numeratorP ((u : ℂ) * Complex.I) ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  simp only [Complex.zero_im] at hi
  exact imaginary_part_ne_zero u hu hi

end DesertMellin

#print axioms DesertMellin.imaginary_axis_identity
#print axioms DesertMellin.positive_factor
#print axioms DesertMellin.imaginary_part_ne_zero
#print axioms DesertMellin.numerator_ne_zero


/- Exact constant arithmetic. The shell enumeration, window-integral formula
and modular operator estimate are separate reviewed inputs, not assumptions
hidden in these numerical equalities. -/
namespace DesertClockConstants

theorem mean_square_constant :
    (61478 : ℚ) / 362880 ^ 2 = 30739 / 65840947200 := by norm_num

theorem mean_constant : (2 : ℚ) / 362880 = 1 / 181440 := by norm_num

theorem window_constant :
    ((22912331525 : ℚ) / 9865003008) / 9949664 ≤
      (30739 / 65840947200) / 2 := by norm_num

theorem shell_bound_constant :
    ((347630559705698024 : ℚ) / 205146604097905) ^ 2 < 219 ^ 2 * 60 := by
  norm_num

end DesertClockConstants

#print axioms DesertClockConstants.mean_square_constant
#print axioms DesertClockConstants.mean_constant
#print axioms DesertClockConstants.window_constant
#print axioms DesertClockConstants.shell_bound_constant
