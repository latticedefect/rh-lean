import Mathlib


namespace DesertSubdimension

/-- The fourth-power quarter-radius obtained from a partition into two pairs. -/
noncomputable def quarter (a b c d : ℝ) : ℝ := (a + b) * (c + d) / 4

/-- The eighth-power eighth-radius is below the eighth-power quarter-radius. -/
theorem quarter_lower (a b c d : ℝ) (_ha : 0 ≤ a) (_hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) : a*b*c*d ≤ (quarter a b c d)^2 := by
  have h1 : a*b ≤ ((a+b)/2)^2 := by nlinarith [sq_nonneg (a-b)]
  have h2 : c*d ≤ ((c+d)/2)^2 := by nlinarith [sq_nonneg (c-d)]
  have h := mul_le_mul h1 h2 (mul_nonneg hc hd) (sq_nonneg ((a+b)/2))
  unfold quarter
  nlinarith [h]

/-- The fourth-power quarter-radius is below the fourth-power half-radius. -/
theorem quarter_upper (a b c d : ℝ) :
    quarter a b c d ≤ ((a+b+c+d)/4)^2 := by
  unfold quarter
  nlinarith [sq_nonneg ((a+b)-(c+d))]

/-- The exact top-branch defect is one squared Walsh component. -/
theorem quarter_defect (a b c d : ℝ) :
    ((a+b+c+d)/4)^2 - quarter a b c d = ((a+b-c-d)/4)^2 := by
  unfold quarter
  ring

/-- Arithmetic variance certificate when 2b,3c,6d are integral. -/
theorem energy_integer_identity (b c d : ℚ) :
    6*(2*b^2+3*c^2+6*d^2) = 3*(2*b)^2+2*(3*c)^2+(6*d)^2 := by ring

/-- No nonzero integer energy lies strictly between 0 and 1. -/
theorem energy_integer_gap (a b c : ℤ) (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    1 ≤ 3*a^2+2*b^2+c^2 := by
  rcases h with h | h | h
  · have hp : 0 < a^2 := sq_pos_of_ne_zero h
    nlinarith [sq_nonneg b, sq_nonneg c]
  · have hp : 0 < b^2 := sq_pos_of_ne_zero h
    nlinarith [sq_nonneg a, sq_nonneg c]
  · have hp : 0 < c^2 := sq_pos_of_ne_zero h
    nlinarith [sq_nonneg a, sq_nonneg b]

/-- A single nonzero quarter-branch defect bounds the actual Mellin-radius gap.
Use e >= 1/6 to obtain delta >= 1/(24*n^2). -/
theorem radius_log_gap (n e N : ℝ) (hn : 0 < n) (hN : 0 < N)
    (he : e < n^2) (hbound : N ≤ (n^2-e)^2) :
    e/(4*n^2) ≤ Real.log n/2 - Real.log N/8 := by
  have hn2 : 0 < n^2 := sq_pos_of_pos hn
  have hp : 0 < n^2-e := sub_pos.mpr he
  have hlog := Real.log_le_sub_one_of_pos (div_pos hp hn2)
  rw [Real.log_div (ne_of_gt hp) (ne_of_gt hn2), Real.log_pow] at hlog
  have hratio : (n^2-e)/n^2-1 = -e/n^2 := by field_simp; ring
  rw [hratio] at hlog
  have hnorm := Real.log_le_log hN hbound
  rw [Real.log_pow] at hnorm
  norm_num at hnorm hlog
  simp only [neg_div] at hlog
  have heq : e/(4*n^2) = (e/n^2)/4 := by ring
  rw [heq]
  linarith

/-- The sharpness family's field norm; its gap is asymptotic to 2/n^2. -/
theorem sharp_family (k : ℤ) :
    (k^2 + 2 + (k-1)^2 + 2) = 2*k^2-2*k+5 ∧
    (2*k - 2*(k-1)) = 2 := by constructor <;> ring

#print axioms quarter_lower
#print axioms quarter_upper
#print axioms quarter_defect
#print axioms energy_integer_identity
#print axioms energy_integer_gap
#print axioms radius_log_gap
#print axioms sharp_family

end DesertSubdimension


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
