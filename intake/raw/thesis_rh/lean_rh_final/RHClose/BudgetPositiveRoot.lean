/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.DeBruijnBudget
import Mathlib.Topology.Order.IntermediateValue

/-!
# The nonnegative root in de Bruijn's polynomial reduction

For `f = ∏ ν∈s, (1 + cν X)`, with positive `cν`, and `lam > 0`, the budget
`f'(1)/f(1) ≤ 2 lam` puts exactly one nonnegative real root of
`f' - 2 lam X f` in `[0,1]`. Its equation is
`∑ ν∈s, cν/(1+cν a) = 2 lam a`, including the empty-product case `a = 0`.

Theorem-grade: the proof uses the finite-product logarithmic derivative already
proved in `DeBruijnBudget`, the intermediate value theorem on the polynomial,
and strict decrease of its logarithmic-derivative equation. Neither unproved
transform theorem in `DeBruijnBudget` is used.

Source: de Bruijn 1950, printed p. 220, equations (6.15)–(6.16).
Corpus search (2026-09-06): `intermediate_value_Icc`, `StrictAntiOn.injOn`,
`div_le_div_of_nonneg_left`, and logarithmic-derivative root terms across
SpherePacking, Mathlib, ClassicalRH, RiemannHypothesis, PrimeNumberTheoremAnd,
and RHClose. Foundations: `Mathlib/Topology/Order/IntermediateValue.lean`
(`intermediate_value_Icc'`), `Mathlib/Analysis/Calculus/LogDeriv.lean`
(`logDeriv_prod`, via `DeBruijnBudget.budgetPolynomial_log_derivative`).
-/

namespace RHClose.BudgetPositiveRoot

open Polynomial Set
open RHClose.DeBruijnBudget

noncomputable section

/-- The polynomial reduced in de Bruijn's Theorem 26. -/
def reductionPolynomial (c : ℕ → ℝ) (s : Finset ℕ) (lam : ℝ) : ℝ[X] :=
  derivative (budgetPolynomial c s) - C (2 * lam) * X * budgetPolynomial c s

/-- The root equation after dividing by the positive polynomial. -/
def rootEquation (c : ℕ → ℝ) (s : Finset ℕ) (lam x : ℝ) : ℝ :=
  (∑ ν ∈ s, c ν / (1 + c ν * x)) - 2 * lam * x

/-- On the nonnegative axis, the polynomial is its positive factor times the
strictly decreasing root equation. -/
theorem reductionPolynomial_eval (c : ℕ → ℝ) (s : Finset ℕ)
    (hc : ∀ ν ∈ s, 0 < c ν) (lam : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (reductionPolynomial c s lam).eval x =
      (budgetPolynomial c s).eval x * rootEquation c s lam x := by
  have hpos := budgetPolynomial_eval_pos c s hc hx
  have hlog := budgetPolynomial_log_derivative c s hc hx
  have hderiv := (div_eq_iff hpos.ne').mp hlog
  simp only [reductionPolynomial, eval_sub, eval_mul, eval_C, eval_X, rootEquation]
  rw [hderiv]
  ring

/-- Polynomial roots on the nonnegative axis are exactly solutions of the root equation. -/
theorem reductionPolynomial_eq_zero_iff (c : ℕ → ℝ) (s : Finset ℕ)
    (hc : ∀ ν ∈ s, 0 < c ν) (lam : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (reductionPolynomial c s lam).eval x = 0 ↔ rootEquation c s lam x = 0 := by
  rw [reductionPolynomial_eval c s hc lam hx]
  exact mul_eq_zero_iff_left (budgetPolynomial_eval_pos c s hc hx).ne'

/-- Strict decrease comes from the decreasing summands and the strictly
decreasing term `-2 lam x`; it also holds for the empty product. -/
theorem rootEquation_strictAntiOn (c : ℕ → ℝ) (s : Finset ℕ)
    (hc : ∀ ν ∈ s, 0 < c ν) (lam : ℝ) (hlam : 0 < lam) :
    StrictAntiOn (rootEquation c s lam) (Ici 0) := by
  intro x hx y hy hxy
  have hsum : (∑ ν ∈ s, c ν / (1 + c ν * y)) ≤
      ∑ ν ∈ s, c ν / (1 + c ν * x) := by
    apply Finset.sum_le_sum
    intro ν hν
    apply div_le_div_of_nonneg_left (hc ν hν).le
      (by nlinarith [mul_nonneg (hc ν hν).le hx] : 0 < 1 + c ν * x)
    nlinarith [hc ν hν]
  unfold rootEquation
  nlinarith [mul_pos hlam (sub_pos.mpr hxy)]

/-- The budget puts the unique nonnegative root in `[0,1]`. The explicit
sum equation is the input to the quotient construction in de Bruijn's reduction. -/
theorem exists_unique_nonneg_root (c : ℕ → ℝ) (s : Finset ℕ)
    (hc : ∀ ν ∈ s, 0 < c ν) (lam : ℝ) (hlam : 0 < lam)
    (hbudget : (derivative (budgetPolynomial c s)).eval 1 /
      (budgetPolynomial c s).eval 1 ≤ 2 * lam) :
    ∃ a ∈ Icc (0 : ℝ) 1,
      (∑ ν ∈ s, c ν / (1 + c ν * a)) = 2 * lam * a ∧
      (reductionPolynomial c s lam).eval a = 0 ∧
      ∀ x : ℝ, 0 ≤ x → (reductionPolynomial c s lam).eval x = 0 → x = a := by
  have he0 : 0 ≤ rootEquation c s lam 0 := by
    simp only [rootEquation, mul_zero, add_zero, div_one, sub_zero]
    exact Finset.sum_nonneg (fun ν hν => (hc ν hν).le)
  have he1 : rootEquation c s lam 1 ≤ 0 := by
    rw [budgetPolynomial_log_derivative c s hc (by norm_num)] at hbudget
    simpa only [rootEquation, mul_one, sub_nonpos] using hbudget
  have hq0 : 0 ≤ (reductionPolynomial c s lam).eval 0 := by
    rw [reductionPolynomial_eval c s hc lam (by norm_num)]
    exact mul_nonneg (budgetPolynomial_eval_pos c s hc (by norm_num)).le he0
  have hq1 : (reductionPolynomial c s lam).eval 1 ≤ 0 := by
    rw [reductionPolynomial_eval c s hc lam (by norm_num)]
    exact mul_nonpos_of_nonneg_of_nonpos
      (budgetPolynomial_eval_pos c s hc (by norm_num)).le he1
  obtain ⟨a, ha, hqa⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1)
    (reductionPolynomial c s lam).continuous.continuousOn ⟨hq1, hq0⟩
  have hea := (reductionPolynomial_eq_zero_iff c s hc lam ha.1).mp hqa
  refine ⟨a, ha, sub_eq_zero.mp hea, hqa, ?_⟩
  intro x hx hqx
  apply (rootEquation_strictAntiOn c s hc lam hlam).injOn hx ha.1
  exact ((reductionPolynomial_eq_zero_iff c s hc lam hx).mp hqx).trans hea.symm

end

end RHClose.BudgetPositiveRoot
