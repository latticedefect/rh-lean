import RHClose.BudgetRootReality
import RHClose.BudgetPositiveRoot

/-!
# A positive quotient for de Bruijn's polynomial reduction

For P = ∏(1+cν X), cν>0, the budget P'(1)/P(1)≤2λ gives a root a∈[0,1]
of P'-2λXP. Define g = 2λP + Σ [cν²/(1+cνa)] P_(erase ν).
Then (X-a)g = 2λXP-P', g is positive on the nonnegative axis, its complex
zeros are negative real numbers, its degree equals P's, and g'/g ≤ P'/P there. This handles a=1,
constant products, and repeated factors without dividing by 1-a.

This is the polynomial reduction used on printed p.220 of de Bruijn 1950.
The two integral-transform targets in DeBruijnBudget remain separate.
Foundations: BudgetPositiveRoot, BudgetRootReality, DeBruijnBudget's product
logarithmic derivative, Mathlib derivative_prod_finset and mul_prod_erase.
No transform sorry is used in these theorem-grade polynomial statements.
-/

namespace RHClose.BudgetReduction
open Polynomial RHClose.DeBruijnBudget
open scoped BigOperators
noncomputable section

def reducedBudgetPolynomial (c : ℕ → ℝ) (s : Finset ℕ) (lam a : ℝ) : ℝ[X] :=
  C (2 * lam) * budgetPolynomial c s +
    ∑ ν ∈ s, C (c ν ^ 2 / (1 + c ν * a)) * budgetPolynomial c (s.erase ν)

@[simp] theorem reducedBudgetPolynomial_eval (c : ℕ → ℝ) (s : Finset ℕ)
    (lam a x : ℝ) :
    (reducedBudgetPolynomial c s lam a).eval x =
      (2 * lam) * (budgetPolynomial c s).eval x +
        ∑ ν ∈ s, (c ν ^ 2 / (1 + c ν * a)) *
          (budgetPolynomial c (s.erase ν)).eval x := by
  simp [reducedBudgetPolynomial, eval_finset_sum]

/-- The explicit quotient is positive throughout the nonnegative axis. -/
theorem reducedBudgetPolynomial_eval_pos (c : ℕ → ℝ) (s : Finset ℕ)
    (hc : ∀ ν ∈ s, 0 < c ν) (lam a : ℝ) (hlam : 0 < lam) (ha : 0 ≤ a)
    {x : ℝ} (hx : 0 ≤ x) :
    0 < (reducedBudgetPolynomial c s lam a).eval x := by
  rw [reducedBudgetPolynomial_eval]
  refine add_pos_of_pos_of_nonneg
    (mul_pos (by linarith) (budgetPolynomial_eval_pos c s hc hx)) ?_
  apply Finset.sum_nonneg
  intro ν hν
  have hden : 0 < 1 + c ν * a := by
    nlinarith [mul_nonneg (hc ν hν).le ha]
  exact mul_nonneg (div_nonneg (sq_nonneg _) hden.le)
    (budgetPolynomial_eval_pos c (s.erase ν)
      (fun μ hμ => hc μ (Finset.mem_of_mem_erase hμ)) hx).le

/-- Erasing one positive linear factor can only lower the logarithmic derivative. -/
private theorem budgetPolynomial_erase_log_derivative_le (c : ℕ → ℝ)
    (s : Finset ℕ) (hc : ∀ ν ∈ s, 0 < c ν) (ν : ℕ)
    {x : ℝ} (hx : 0 ≤ x) :
    (derivative (budgetPolynomial c (s.erase ν))).eval x /
        (budgetPolynomial c (s.erase ν)).eval x ≤
      (derivative (budgetPolynomial c s)).eval x / (budgetPolynomial c s).eval x := by
  rw [budgetPolynomial_log_derivative c (s.erase ν)
    (fun μ hμ => hc μ (Finset.mem_of_mem_erase hμ)) hx,
    budgetPolynomial_log_derivative c s hc hx]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset ν s)
  intro μ hμ _
  apply div_nonneg (hc μ hμ).le
  nlinarith [mul_nonneg (hc μ hμ).le hx]

/-- The quotient preserves the budget at every nonnegative evaluation point,
including the endpoint where the removed root equals that point. -/
theorem reducedBudgetPolynomial_log_derivative_le (c : ℕ → ℝ) (s : Finset ℕ)
    (hc : ∀ ν ∈ s, 0 < c ν) (lam a : ℝ) (hlam : 0 < lam) (ha : 0 ≤ a)
    {x : ℝ} (hx : 0 ≤ x) :
    (derivative (reducedBudgetPolynomial c s lam a)).eval x /
        (reducedBudgetPolynomial c s lam a).eval x ≤
      (derivative (budgetPolynomial c s)).eval x / (budgetPolynomial c s).eval x := by
  let L : ℝ := (derivative (budgetPolynomial c s)).eval x /
    (budgetPolynomial c s).eval x
  have hP := budgetPolynomial_eval_pos c s hc hx
  have hPder : (derivative (budgetPolynomial c s)).eval x =
      L * (budgetPolynomial c s).eval x := by
    exact (div_mul_cancel₀ _ hP.ne').symm
  have herase : ∀ ν ∈ s,
      (derivative (budgetPolynomial c (s.erase ν))).eval x ≤
        L * (budgetPolynomial c (s.erase ν)).eval x := by
    intro ν _
    apply (div_le_iff₀ (budgetPolynomial_eval_pos c (s.erase ν)
      (fun μ hμ => hc μ (Finset.mem_of_mem_erase hμ)) hx)).mp
    exact budgetPolynomial_erase_log_derivative_le c s hc ν hx
  have hweight : ∀ ν ∈ s, 0 ≤ c ν ^ 2 / (1 + c ν * a) := by
    intro ν hν
    apply div_nonneg (sq_nonneg _)
    nlinarith [mul_nonneg (hc ν hν).le ha]
  change _ ≤ L
  apply (div_le_iff₀ (reducedBudgetPolynomial_eval_pos c s hc lam a hlam ha hx)).mpr
  simp only [reducedBudgetPolynomial, derivative_add, derivative_C_mul,
    derivative_sum, eval_add, eval_mul, eval_C, eval_finset_sum]
  calc
    (2 * lam) * (derivative (budgetPolynomial c s)).eval x +
        ∑ ν ∈ s, (c ν ^ 2 / (1 + c ν * a)) *
          (derivative (budgetPolynomial c (s.erase ν))).eval x ≤
      (2 * lam) * (L * (budgetPolynomial c s).eval x) +
        ∑ ν ∈ s, (c ν ^ 2 / (1 + c ν * a)) *
          (L * (budgetPolynomial c (s.erase ν)).eval x) := by
      apply add_le_add
      · exact le_of_eq (congrArg (fun y => (2 * lam) * y) hPder)
      · exact Finset.sum_le_sum (fun ν hν =>
          mul_le_mul_of_nonneg_left (herase ν hν) (hweight ν hν))
    _ = L * ((2 * lam) * (budgetPolynomial c s).eval x +
        ∑ ν ∈ s, (c ν ^ 2 / (1 + c ν * a)) *
          (budgetPolynomial c (s.erase ν)).eval x) := by
      rw [mul_add, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl (fun _ _ => by ring)


theorem budgetPolynomial_derivative (c : ℕ → ℝ) (s : Finset ℕ) :
    derivative (budgetPolynomial c s) =
      ∑ ν ∈ s, C (c ν) * budgetPolynomial c (s.erase ν) := by
  classical
  simp only [budgetPolynomial, derivative_prod_finset, derivative_add, derivative_one,
    derivative_mul, derivative_C, zero_mul, derivative_X, mul_one, zero_add]
  apply Finset.sum_congr rfl
  intro ν _
  ring

theorem budgetPolynomial_factor (c : ℕ → ℝ) (s : Finset ℕ) {ν : ℕ} (hν : ν ∈ s) :
    (1 + C (c ν) * X) * budgetPolynomial c (s.erase ν) = budgetPolynomial c s := by
  classical
  exact Finset.mul_prod_erase s (fun μ => (1 + C (c μ) * X : ℝ[X])) hν

theorem reducedBudgetPolynomial_factor (c : ℕ → ℝ) (s : Finset ℕ)
    (hc : ∀ ν ∈ s, 0 < c ν) (lam a : ℝ) (ha : 0 ≤ a)
    (heq : (∑ ν ∈ s, c ν / (1 + c ν * a)) = 2 * lam * a) :
    (X - C a) * reducedBudgetPolynomial c s lam a =
      C (2 * lam) * X * budgetPolynomial c s - derivative (budgetPolynomial c s) := by
  classical
  have hterm (ν : ℕ) (hν : ν ∈ s) :
      (X - C a) * (C (c ν ^ 2 / (1 + c ν * a)) * budgetPolynomial c (s.erase ν)) =
        C (c ν / (1 + c ν * a)) * budgetPolynomial c s -
          C (c ν) * budgetPolynomial c (s.erase ν) := by
    have hden : 1 + c ν * a ≠ 0 := ne_of_gt (by nlinarith [mul_nonneg (hc ν hν).le ha])
    have hlinear : (X - C a) * C (c ν ^ 2 / (1 + c ν * a)) =
        C (c ν / (1 + c ν * a)) * (1 + C (c ν) * X) - C (c ν) := by
      apply Polynomial.funext
      intro x
      simp only [eval_mul, eval_sub, eval_X, eval_C, eval_add, eval_one]
      have hcancel : (c ν / (1 + c ν * a)) * (1 + c ν * a) = c ν :=
        div_mul_cancel₀ _ hden
      rw [show c ν ^ 2 / (1 + c ν * a) = c ν * (c ν / (1 + c ν * a)) by ring]
      linear_combination -hcancel
    rw [← mul_assoc, hlinear, sub_mul, mul_assoc, budgetPolynomial_factor c s hν]
  have hsum : (X - C a) *
      (∑ ν ∈ s, C (c ν ^ 2 / (1 + c ν * a)) * budgetPolynomial c (s.erase ν)) =
      C (2 * lam * a) * budgetPolynomial c s - derivative (budgetPolynomial c s) := by
    rw [Finset.mul_sum]
    calc
      (∑ ν ∈ s, (X - C a) *
          (C (c ν ^ 2 / (1 + c ν * a)) * budgetPolynomial c (s.erase ν))) =
          ∑ ν ∈ s, (C (c ν / (1 + c ν * a)) * budgetPolynomial c s -
            C (c ν) * budgetPolynomial c (s.erase ν)) := Finset.sum_congr rfl hterm
      _ = (∑ ν ∈ s, C (c ν / (1 + c ν * a))) * budgetPolynomial c s -
          derivative (budgetPolynomial c s) := by
            rw [Finset.sum_sub_distrib, Finset.sum_mul, budgetPolynomial_derivative]
      _ = C (2 * lam * a) * budgetPolynomial c s - derivative (budgetPolynomial c s) := by
        rw [← map_sum, heq]
  rw [reducedBudgetPolynomial, mul_add, hsum]
  simp only [map_mul]
  ring

/-- Removing the nonnegative root leaves the original polynomial's degree unchanged. -/
theorem reducedBudgetPolynomial_natDegree (c : ℕ → ℝ) (s : Finset ℕ)
    (hc : ∀ ν ∈ s, 0 < c ν) (lam a : ℝ) (hlam : 0 < lam) (ha : 0 ≤ a)
    (heq : (∑ ν ∈ s, c ν / (1 + c ν * a)) = 2 * lam * a) :
    (reducedBudgetPolynomial c s lam a).natDegree = (budgetPolynomial c s).natDegree := by
  have hf : budgetPolynomial c s ≠ 0 := by
    intro h
    have := budgetPolynomial_eval_pos c s hc (show (0 : ℝ) ≤ 0 by rfl)
    simp [h] at this
  have hg : reducedBudgetPolynomial c s lam a ≠ 0 := by
    intro h
    have := reducedBudgetPolynomial_eval_pos c s hc lam a hlam ha
      (show (0 : ℝ) ≤ 0 by rfl)
    simp [h] at this
  have hlam2 : 2 * lam ≠ 0 := ne_of_gt (by linarith)
  have hlead : (C (2 * lam) * X * budgetPolynomial c s).natDegree =
      1 + (budgetPolynomial c s).natDegree := by
    rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr hlam2) X_ne_zero) hf,
      natDegree_C_mul_X _ hlam2]
  have hlt : (derivative (budgetPolynomial c s)).natDegree <
      (C (2 * lam) * X * budgetPolynomial c s).natDegree := by
    rw [hlead]
    have := natDegree_derivative_le (budgetPolynomial c s)
    omega
  have hdegree := congrArg Polynomial.natDegree
    (reducedBudgetPolynomial_factor c s hc lam a ha heq)
  rw [natDegree_mul (X_sub_C_ne_zero a) hg, natDegree_X_sub_C,
    natDegree_sub_eq_left_of_natDegree_lt hlt, hlead] at hdegree
  omega

/-- The positive quotient has only negative real zeros. -/
theorem reducedBudgetPolynomial_roots (c : ℕ → ℝ) (s : Finset ℕ)
    (hc : ∀ ν ∈ s, 0 < c ν) (lam a : ℝ) (hlam : 0 < lam) (ha : 0 ≤ a)
    (heq : (∑ ν ∈ s, c ν / (1 + c ν * a)) = 2 * lam * a) :
    ∀ z : ℂ, aeval z (reducedBudgetPolynomial c s lam a) = 0 →
      z.im = 0 ∧ z.re < 0 :=
  RHClose.BudgetRootReality.negative_roots_of_gaussian_factor
    (budgetPolynomial c s) (reducedBudgetPolynomial c s lam a) lam a hlam
    (fun _ hz => (budgetPolynomial_roots c s hc hz).1)
    (reducedBudgetPolynomial_factor c s hc lam a ha heq)
    (fun _ hx => reducedBudgetPolynomial_eval_pos c s hc lam a hlam ha hx)

/-- The budget class is preserved by the sign-adjusted Gaussian-derivative quotient.
The removed root lies in [0,1], the degree is unchanged, and the logarithmic derivative
does not increase. This statement covers normalized finite products. -/
theorem exists_budget_reduction (c : ℕ → ℝ) (s : Finset ℕ)
    (hc : ∀ ν ∈ s, 0 < c ν) (lam : ℝ) (hlam : 0 < lam)
    (hbudget : (derivative (budgetPolynomial c s)).eval 1 /
      (budgetPolynomial c s).eval 1 ≤ 2 * lam) :
    ∃ a ∈ Set.Icc (0 : ℝ) 1, ∃ g : ℝ[X],
      (X - C a) * g = C (2 * lam) * X * budgetPolynomial c s -
        derivative (budgetPolynomial c s) ∧
      g.natDegree = (budgetPolynomial c s).natDegree ∧
      (∀ x : ℝ, 0 ≤ x → 0 < g.eval x) ∧
      (∀ z : ℂ, aeval z g = 0 → z.im = 0 ∧ z.re < 0) ∧
      (derivative g).eval 1 / g.eval 1 ≤
        (derivative (budgetPolynomial c s)).eval 1 / (budgetPolynomial c s).eval 1 ∧
      (derivative g).eval 1 / g.eval 1 ≤ 2 * lam := by
  obtain ⟨a, ha, heq, _, _⟩ :=
    RHClose.BudgetPositiveRoot.exists_unique_nonneg_root c s hc lam hlam hbudget
  have hlog := reducedBudgetPolynomial_log_derivative_le c s hc lam a hlam ha.1
    (show (0 : ℝ) ≤ 1 by norm_num)
  exact ⟨a, ha, reducedBudgetPolynomial c s lam a,
    reducedBudgetPolynomial_factor c s hc lam a ha.1 heq,
    reducedBudgetPolynomial_natDegree c s hc lam a hlam ha.1 heq,
    (fun x hx => reducedBudgetPolynomial_eval_pos c s hc lam a hlam ha.1 hx),
    reducedBudgetPolynomial_roots c s hc lam a hlam ha.1 heq,
    hlog, hlog.trans hbudget⟩

end
end RHClose.BudgetReduction
