import Mathlib

namespace DesertRootJunction

/-- The field norm in Q(sqrt 2, sqrt 3), taken in two quadratic steps. -/
def quarticNorm (n b c d : ℚ) : ℚ :=
  (n^2 + 2*b^2 - 3*c^2 - 6*d^2)^2 - 2*(2*n*b - 6*c*d)^2

/-- All three quarter-level norms forget precisely this signed cubic term. -/
theorem junction_identity (n b c d : ℚ) :
    quarticNorm n b c d =
      n^4 - 2*n^2*(2*b^2 + 3*c^2 + 6*d^2) +
      (2*b^2 + 3*c^2 + 6*d^2)^2 -
      4*(6*b^2*c^2 + 12*b^2*d^2 + 18*c^2*d^2) + 48*n*b*c*d := by
  unfold quarticNorm
  ring

theorem orientation_flip (n b c d : ℚ) :
    quarticNorm n b c d - quarticNorm n (-b) c d = 96*n*b*c*d := by
  unfold quarticNorm
  ring

/-- The two sheets differ by a multiple of 24n when 36bcd is integral. -/
theorem scaled_norm_jump (n b c d : ℚ) :
    9 * (quarticNorm n b c d - quarticNorm n (-b) c d) =
      24*n*(36*b*c*d) := by
  unfold quarticNorm
  ring

theorem paired_witness :
    quarticNorm 3 (1/2) (1/3) (-1/2) = 241/9 ∧
    quarticNorm 3 (-1/2) (1/3) (-1/2) = 457/9 ∧
    (3:ℚ)^2 - 2*(1/2)^2 = 17/2 ∧
    (3:ℚ)^2 - 3*(1/3)^2 = 26/3 ∧
    (3:ℚ)^2 - 6*(-1/2)^2 = 15/2 := by
  norm_num [quarticNorm]

#print axioms junction_identity
#print axioms orientation_flip
#print axioms scaled_norm_jump
#print axioms paired_witness

end DesertRootJunction
