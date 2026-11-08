import Mathlib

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
