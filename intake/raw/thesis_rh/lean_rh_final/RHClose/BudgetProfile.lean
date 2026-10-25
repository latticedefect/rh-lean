import RHClose.BudgetNormalization

/-!
# Necessary bounds for normalized budget kernels

The budget imposes a common upper envelope after normalization at x=1.
These inequalities test candidate approximations independently of any claim
about transform zeros. Foundations: BudgetNormalization, the finite-product
logarithmic derivative in DeBruijnBudget, and Mathlib's finite-product
order inequalities and exponential sum identity.
-/

namespace RHClose.BudgetProfile

open Polynomial RHClose.DeBruijnBudget RHClose.BudgetNormalization
open scoped BigOperators

noncomputable section

private theorem normalized_product (c : ℕ → ℝ) (s : Finset ℕ)
    (hc : ∀ ν ∈ s, 0 < c ν) (x : ℝ) :
    (budgetPolynomial c s).eval x / (budgetPolynomial c s).eval 1 =
      ∏ ν ∈ s, (1 + c ν / (1 + c ν) * (x - 1)) := by
  have hp := budgetPolynomial_eval_pos c s hc (show (0 : ℝ) ≤ 1 by norm_num)
  apply (div_eq_iff hp.ne').mpr
  simp only [budgetPolynomial_eval, mul_one]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro ν hν
  have hne : 1 + c ν ≠ 0 := by linarith [hc ν hν]
  field_simp [hne]
  ring

/-- Normalizing at 1 makes every factor at least one on the right half-line. -/
theorem eval_ratio_ge_one (f : ℝ[X]) (hf1 : 0 < f.eval 1)
    (hroots : ∀ z : ℂ, aeval z f = 0 → z.im = 0 ∧ z.re < 0)
    {x : ℝ} (hx : 1 ≤ x) : 1 ≤ f.eval x / f.eval 1 := by
  obtain ⟨c, n, A, hA, hc, rfl⟩ := exists_positive_normalization f hf1 hroots
  simp only [eval_mul, eval_C, mul_div_mul_left _ _ hA.ne']
  rw [normalized_product c _ (fun ν _ => hc ν)]
  apply Finset.one_le_prod
  intro ν
  have hcν := hc ν
  have hp : 0 ≤ c ν / (1 + c ν) * (x - 1) :=
    mul_nonneg (div_nonneg hcν.le (by linarith)) (sub_nonneg.mpr hx)
  linarith

/-- The logarithmic derivative at 1 controls all normalized polynomial values to its right. -/
theorem eval_ratio_le_exp (f : ℝ[X]) (hf1 : 0 < f.eval 1)
    (hroots : ∀ z : ℂ, aeval z f = 0 → z.im = 0 ∧ z.re < 0)
    {x : ℝ} (hx : 1 ≤ x) :
    f.eval x / f.eval 1 ≤
      Real.exp (((derivative f).eval 1 / f.eval 1) * (x - 1)) := by
  obtain ⟨c, n, A, hA, hc, rfl⟩ := exists_positive_normalization f hf1 hroots
  rw [log_derivative_C_mul _ A hA.ne']
  simp only [eval_mul, eval_C, mul_div_mul_left _ _ hA.ne']
  rw [normalized_product c _ (fun ν _ => hc ν),
    budgetPolynomial_log_derivative c _ (fun ν _ => hc ν) (show (0 : ℝ) ≤ 1 by norm_num)]
  simp only [mul_one]
  rw [Finset.sum_mul, Real.exp_sum]
  apply Finset.prod_le_prod
  · intro ν _
    have hcν := hc ν
    have hp : 0 ≤ c ν / (1 + c ν) * (x - 1) :=
      mul_nonneg (div_nonneg hcν.le (by linarith)) (sub_nonneg.mpr hx)
    linarith
  · intro ν _
    linarith [Real.add_one_le_exp (c ν / (1 + c ν) * (x - 1))]

/-- Every normalized admissible profile lies between two explicit exponential bounds.
In particular, changing coefficients cannot evade the common upper envelope. -/
theorem normalized_profile_bounds (f : ℝ[X]) (hf1 : 0 < f.eval 1)
    (hroots : ∀ z : ℂ, aeval z f = 0 → z.im = 0 ∧ z.re < 0)
    (lam : ℝ) (hbudget : (derivative f).eval 1 / f.eval 1 ≤ 2 * lam)
    {x : ℝ} (hx : 1 ≤ x) :
    Real.exp (-lam * (x ^ 2 - 1)) ≤
        Real.exp (-lam * (x ^ 2 - 1)) * (f.eval x / f.eval 1) ∧
      Real.exp (-lam * (x ^ 2 - 1)) * (f.eval x / f.eval 1) ≤
        Real.exp (-lam * (x - 1) ^ 2) := by
  constructor
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (eval_ratio_ge_one f hf1 hroots hx) (Real.exp_pos (-lam * (x ^ 2 - 1))).le
  · calc
      _ ≤ Real.exp (-lam * (x ^ 2 - 1)) * Real.exp (2 * lam * (x - 1)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        exact (eval_ratio_le_exp f hf1 hroots hx).trans
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hbudget (sub_nonneg.mpr hx)))
      _ = _ := by rw [← Real.exp_add]; congr 1; ring

end
end RHClose.BudgetProfile
