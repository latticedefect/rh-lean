import RHClose.Zeta5Archimedean
import Mathlib.NumberTheory.ZetaValues

/-!
# Exact ζ(5) coefficient of the existing archimedean kernel

Evaluate the quarter-shifted fifth moment by its mod-four sum and
difference. The difference is Mathlib's Bernoulli/Fourier evaluation;
the sum is the existing even/odd decomposition. No extra proof hole.
-/

set_option maxHeartbeats 1000000

namespace RHClose.Zeta5QuarterEvaluation

open Real RHClose.Zeta5Input RHClose.Zeta5Archimedean

private theorem bernoulli_five_quarter :
    (Polynomial.bernoulli 5).eval (1/4 : ℚ) = -25/1024 := by
  have h3 : _root_.bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by norm_num)
  have h5 : _root_.bernoulli 5 = 0 := bernoulli_eq_zero_of_odd (by decide) (by norm_num)
  have h4 : _root_.bernoulli 4 = -1/30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num : 4 ≠ 1)]
    exact bernoulli'_four
  norm_num [Polynomial.bernoulli, Finset.sum_range_succ, h3, h4, h5,
    bernoulli_zero, bernoulli_one, bernoulli_two, Nat.choose]

theorem hasSum_modFour_five :
    HasSum (fun n : ℕ => (1 : ℝ)/(n : ℝ)^5 * sin (π*n/2)) (5*π^5/1536) := by
  have heval : ((Polynomial.bernoulli 5).map (algebraMap ℚ ℝ)).eval (1/4 : ℝ) = -25/1024 := by
    rw [show (1/4 : ℝ) = (algebraMap ℚ ℝ) (1/4 : ℚ) by simp,
      Polynomial.eval_map, Polynomial.eval₂_at_apply, bernoulli_five_quarter]
    norm_num
  have h := hasSum_one_div_nat_pow_mul_sin (k := 2) (by norm_num)
    (x := (1/4 : ℝ)) (by norm_num)
  convert h using 1
  · funext n
    congr 2; ring
  · norm_num [heval, Nat.factorial]; ring

theorem quarter_fifth_difference :
    shiftedMoment 5 (1/4) - shiftedMoment 5 (3/4) = (10/3 : ℝ)*π^5 := by
  let f : ℕ → ℝ := fun n => (1 : ℝ)/(n : ℝ)^5 * sin (π*n/2)
  have hs : Summable f := hasSum_modFour_five.summable
  have he := hs.comp_injective (show Function.Injective (fun n : ℕ => 2*n) by intro a b h; dsimp at h; omega)
  have ho := hs.comp_injective (show Function.Injective (fun n : ℕ => 2*n+1) by intro a b h; dsimp at h; omega)
  have heo := tsum_even_add_odd (f := f) he ho
  have hoe := ho.comp_injective (show Function.Injective (fun n : ℕ => 2*n) by intro a b h; dsimp at h; omega)
  have hoo := ho.comp_injective (show Function.Injective (fun n : ℕ => 2*n+1) by intro a b h; dsimp at h; omega)
  have hsplit := tsum_even_add_odd (f := fun n => f (2*n+1)) hoe hoo
  have hzero (n : ℕ) : f (2*n) = 0 := by
    dsimp [f]
    have heq : π*((2*n : ℕ) : ℝ)/2 = (n : ℝ)*π := by push_cast; ring
    rw [heq, sin_nat_mul_pi]
    ring
  have hplus (n : ℕ) : f (2*(2*n)+1) = (1/1024 : ℝ)*(1/((n : ℝ)+1/4)^5) := by
    dsimp [f]
    rw [show π*((2*(2*n)+1 : ℕ) : ℝ)/2 = π/2 + (n : ℝ)*(2*π) by push_cast; ring,
      sin_add_nat_mul_two_pi, sin_pi_div_two, mul_one]
    push_cast
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    field_simp
    ring
  have hminus (n : ℕ) : f (2*(2*n+1)+1) = -(1/1024 : ℝ)*(1/((n : ℝ)+3/4)^5) := by
    dsimp [f]
    rw [show π*((2*(2*n+1)+1 : ℕ) : ℝ)/2 = -(π/2) + ((n+1 : ℕ) : ℝ)*(2*π) by push_cast; ring,
      sin_add_nat_mul_two_pi, sin_neg, sin_pi_div_two]
    push_cast
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    field_simp
    ring
  rw [tsum_congr hzero, tsum_zero, zero_add] at heo
  rw [tsum_congr hplus, tsum_congr hminus, tsum_mul_left, tsum_mul_left] at hsplit
  have htotal : (∑' n, f n) = 5*π^5/1536 := hasSum_modFour_five.tsum_eq
  unfold shiftedMoment
  linarith

theorem quarter_fifth_eq :
    shiftedMoment 5 (1/4) = 496*realZetaFive + (5/3 : ℝ)*π^5 := by
  have hs := paired_fifthMoment_eq
  have hd := quarter_fifth_difference
  linarith

theorem archQuarticCoefficient_eq :
    -(shiftedMoment 5 (1/4))/16 = -31*realZetaFive - (5/48 : ℝ)*π^5 := by
  rw [quarter_fifth_eq]
  ring

/-- The actual kernel bound, now with the explicit ζ(5) coefficient. -/
theorem archKernel_zetaFive_lower (τ : ℝ) :
    RiemannHypothesis.archKernel 0 + (τ^2/4)*shiftedMoment 3 (1/4)
      - (31*realZetaFive + (5/48 : ℝ)*π^5)*τ^4 ≤ RiemannHypothesis.archKernel τ := by
  have h := archKernel_quartic_lower τ
  rw [quarter_fifth_eq] at h
  convert h using 1; ring

/-- The arithmetic statement supplied by the external input concerns this
specific shifted coefficient; no independence from π is assumed. -/
theorem shifted_archQuarticCoefficient_irrational :
    Irrational (-(shiftedMoment 5 (1/4))/16 + (5/48 : ℝ)*π^5) := by
  rw [archQuarticCoefficient_eq]
  have hi := (irrational_realZetaFive.natCast_mul (by norm_num : (31 : ℕ) ≠ 0)).neg
  convert hi using 1; ring

end RHClose.Zeta5QuarterEvaluation

#print axioms RHClose.Zeta5QuarterEvaluation.quarter_fifth_eq
#print axioms RHClose.Zeta5QuarterEvaluation.archQuarticCoefficient_eq
#print axioms RHClose.Zeta5QuarterEvaluation.archKernel_zetaFive_lower
#print axioms RHClose.Zeta5QuarterEvaluation.shifted_archQuarticCoefficient_irrational
