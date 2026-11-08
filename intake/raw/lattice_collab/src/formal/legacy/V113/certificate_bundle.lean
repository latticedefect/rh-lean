import Mathlib

/- Algebraic parts of V113 only. Analytic continuation, integration,
representation theory, and oscillatory estimates are separate paper proofs. -/
namespace DesertNaturalReadout

theorem radial_covariance_cancels {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (K : ι → ι → ℝ) (c : ℝ)
    (h : ∑ i, a i = 0) :
    (∑ i, ∑ j, a i * a j * (K i j - c)) =
      ∑ i, ∑ j, a i * a j * K i j := by
  have hz (i : ι) : ∑ j, a i * a j * c = 0 := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, h]
    ring
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  simp only [hz, Finset.sum_const_zero, sub_zero]

theorem binary_phase_energy_positive (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    0 < Real.log ((a+b)/a) * Real.log ((a+b)/b) / 8 := by
  have h₁ : 1 < (a+b)/a := (lt_div_iff₀ ha).2 (by linarith)
  have h₂ : 1 < (a+b)/b := (lt_div_iff₀ hb).2 (by linarith)
  exact div_pos (mul_pos (Real.log_pos h₁) (Real.log_pos h₂)) (by norm_num)

theorem binary_angle_partition (a b : ℝ) (h : 2*a^2+b^2 ≠ 0) :
    2*a^2/(2*a^2+b^2)+b^2/(2*a^2+b^2)=1 := by
  field_simp

theorem positive_phase_extraction (u : ℂ) (a : ℝ)
    (ha : 0 < a) (hu : ‖u‖ = 1) :
    ((a : ℂ)*u)/((‖(a : ℂ)*u‖ : ℝ) : ℂ)=u := by
  have hn : ‖(a : ℂ)*u‖ = a := by
    rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  rw [hn]
  have hc : (a : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt ha)
  field_simp

theorem skew_square {R : Type*} [Ring R] [StarRing R] (C : R)
    (h : star C = -C) : star C*C = -(C*C) := by rw [h, neg_mul]

theorem oscillatory_balance (p t ε A : ℝ)
    (h₁ : A^210=p^8*ε) (h₂ : A*t*ε^2=1) : A^421*t=p^16 := by
  calc
    A^421*t = (A^210)^2*A*t := by ring
    _ = p^16*(A*t*ε^2) := by rw [h₁]; ring
    _ = p^16 := by rw [h₂]; ring

theorem shell_error_exponent (p t A : ℝ) (h : A^421*t=p^16) :
    (p^3*A)^421*t=p^1279 := by
  calc
    (p^3*A)^421*t = p^1263*(A^421*t) := by ring
    _ = p^1279 := by rw [h]; ring

theorem source_antipodal_denominator :
    (2160 : ℚ)*6720/4=3628800 := by norm_num

theorem source_limit_lower_constant :
    (2 : ℚ)/3628800^2=1/6584094720000 := by norm_num

theorem shell_size_upper (p : ℝ) (hp : 2 ≤ p) :
    240*(p^3+1) ≤ 270*p^3 := by
  have h : 8 ≤ p^3 := by nlinarith [sq_nonneg (p-2)]
  linarith

theorem companion_shell_coefficients (a b c X : ℝ) :
    a*240+b*(X-1416*240)+c*((1434*X-5846731200)-672*X+108900*240) =
      (b+762*c)*X+(240*a-339840*b-5820595200*c) := by ring

theorem angle_kernel_second_coefficient (a : ℝ) :
    3*a^2/32+a*a/16+3*a^2/32=a^2/4 := by ring

end DesertNaturalReadout

#print axioms DesertNaturalReadout.radial_covariance_cancels
#print axioms DesertNaturalReadout.binary_phase_energy_positive
#print axioms DesertNaturalReadout.binary_angle_partition
#print axioms DesertNaturalReadout.positive_phase_extraction
#print axioms DesertNaturalReadout.skew_square
#print axioms DesertNaturalReadout.oscillatory_balance
#print axioms DesertNaturalReadout.shell_error_exponent
#print axioms DesertNaturalReadout.source_antipodal_denominator
#print axioms DesertNaturalReadout.source_limit_lower_constant
#print axioms DesertNaturalReadout.shell_size_upper
#print axioms DesertNaturalReadout.companion_shell_coefficients
#print axioms DesertNaturalReadout.angle_kernel_second_coefficient
