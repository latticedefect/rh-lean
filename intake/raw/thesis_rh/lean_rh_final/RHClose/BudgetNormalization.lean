import RHClose.BudgetReduction

/-!
# Normalization of the polynomial budget class

Every real polynomial positive at 1 whose complex zeros are negative real numbers
is a positive scalar times a finite product `∏ (1 + cν X)`, with every `cν > 0`.
Roots are counted with multiplicity; nonzero constants correspond to empty products.

Corpus search: `eq_prod_roots`, `splits_of`, `Splits.of_splits_map`, and finite
product enumeration across SpherePacking, Mathlib, ClassicalRH, RiemannHypothesis,
and PrimeNumberTheoremAnd. Foundations are Mathlib/Algebra/Polynomial/Splits.lean
(`Splits.of_splits_map`, `Splits.eq_prod_roots`) and the fundamental theorem of
algebra in Mathlib/Analysis/Complex/Polynomial/Basic.lean. The budget reduction
then stands on RHClose/BudgetReduction.lean. No transform target is used.
-/

namespace RHClose.BudgetNormalization

open Polynomial RHClose.DeBruijnBudget RHClose.BudgetReduction
open scoped BigOperators

noncomputable section

private theorem normalize_negative_factors (m : Multiset ℝ)
    (hm : ∀ r ∈ m, r < 0) :
    ∃ (c : ℕ → ℝ) (n : ℕ) (A : ℝ), 0 < A ∧ (∀ ν, 0 < c ν) ∧
      (m.map (fun r => (X - C r : ℝ[X]))).prod =
        C A * budgetPolynomial c (Finset.range n) := by
  classical
  induction m using Multiset.induction_on with
  | empty =>
      exact ⟨fun _ => 1, 0, 1, by norm_num, by intro ν; norm_num, by simp [budgetPolynomial]⟩
  | cons r m ih =>
      have hr : r < 0 := hm r (Multiset.mem_cons_self _ _)
      obtain ⟨c, n, A, hA, hc, heq⟩ :=
        ih (fun x hx => hm x (Multiset.mem_cons_of_mem hx))
      let d : ℕ → ℝ := Function.update c n (-1 / r)
      have hd : ∀ ν, 0 < d ν := by
        intro ν
        by_cases hν : ν = n
        · subst ν
          simpa [d] using (div_pos_of_neg_of_neg (by norm_num : (-1 : ℝ) < 0) hr)
        · simpa [d, Function.update_of_ne hν] using hc ν
      have hprev : budgetPolynomial d (Finset.range n) =
          budgetPolynomial c (Finset.range n) := by
        unfold budgetPolynomial
        apply Finset.prod_congr rfl
        intro ν hν
        have hne : ν ≠ n := ne_of_lt (Finset.mem_range.mp hν)
        simp [d, Function.update_of_ne hne]
      have hnext : budgetPolynomial d (Finset.range (n + 1)) =
          budgetPolynomial c (Finset.range n) * (1 + C (-1 / r) * X) := by
        unfold budgetPolynomial
        rw [Finset.prod_range_succ]
        change budgetPolynomial d (Finset.range n) * _ = _
        rw [hprev]
        simp [d, budgetPolynomial]
      have hfactor : (X - C r : ℝ[X]) = C (-r) * (1 + C (-1 / r) * X) := by
        apply Polynomial.funext
        intro x
        simp only [eval_sub, eval_X, eval_C, eval_mul, eval_add, eval_one]
        field_simp [hr.ne]
        ring
      refine ⟨d, n + 1, (-r) * A, mul_pos (neg_pos.mpr hr) hA, hd, ?_⟩
      rw [Multiset.map_cons, Multiset.prod_cons, heq, hnext, hfactor, map_mul]
      ring

/-- Exact finite-product normalization, with positivity of the scalar and every factor. -/
theorem exists_positive_normalization (f : ℝ[X]) (hf1 : 0 < f.eval 1)
    (hroots : ∀ z : ℂ, aeval z f = 0 → z.im = 0 ∧ z.re < 0) :
    ∃ (c : ℕ → ℝ) (n : ℕ) (A : ℝ), 0 < A ∧ (∀ ν, 0 < c ν) ∧
      f = C A * budgetPolynomial c (Finset.range n) := by
  classical
  have hf : f ≠ 0 := by
    intro h
    simp [h] at hf1
  have hsplit : f.Splits := by
    apply Polynomial.Splits.of_splits_map (algebraMap ℝ ℂ) (IsAlgClosed.splits _)
    intro z hz
    have hzero : aeval z f = 0 := by
      rw [← eval_map_algebraMap]
      exact (mem_roots (map_ne_zero hf)).mp hz
    have him := (hroots z hzero).1
    exact ⟨z.re, by apply Complex.ext <;> simp [him]⟩
  have hnegative : ∀ r ∈ f.roots, r < 0 := by
    intro r hr
    have heval : f.eval r = 0 := (mem_roots hf).mp hr
    have hzero : aeval (r : ℂ) f = 0 := by
      change aeval (algebraMap ℝ ℂ r) f = 0
      rw [aeval_algebraMap_apply_eq_algebraMap_eval, heval, map_zero]
    exact (hroots (r : ℂ) hzero).2
  obtain ⟨c, n, A, hA, hc, heq⟩ := normalize_negative_factors f.roots hnegative
  have hnorm : f = C (f.leadingCoeff * A) * budgetPolynomial c (Finset.range n) := by
    calc
      f = C f.leadingCoeff * (f.roots.map (fun r => X - C r)).prod := hsplit.eq_prod_roots
      _ = _ := by rw [heq, map_mul]; ring
  have hpos : 0 < f.leadingCoeff * A := by
    have hp := budgetPolynomial_eval_pos c (Finset.range n) (fun ν _ => hc ν)
      (show (0 : ℝ) ≤ 1 by norm_num)
    rw [hnorm, eval_mul, eval_C] at hf1
    exact (mul_pos_iff_of_pos_right hp).mp hf1
  exact ⟨c, n, f.leadingCoeff * A, hpos, hc, hnorm⟩

/-- Multiplication by a nonzero scalar leaves the logarithmic derivative unchanged. -/
theorem log_derivative_C_mul (f : ℝ[X]) (A : ℝ) (hA : A ≠ 0) (x : ℝ) :
    (derivative (C A * f)).eval x / (C A * f).eval x =
      (derivative f).eval x / f.eval x := by
  simp only [derivative_C_mul, eval_mul, eval_C]
  exact mul_div_mul_left _ _ hA

/-- The hypotheses of the transform theorem force positivity on the entire nonnegative axis. -/
theorem eval_pos_of_negative_roots (f : ℝ[X]) (hf1 : 0 < f.eval 1)
    (hroots : ∀ z : ℂ, aeval z f = 0 → z.im = 0 ∧ z.re < 0)
    {x : ℝ} (hx : 0 ≤ x) : 0 < f.eval x := by
  obtain ⟨c, n, A, hA, hc, rfl⟩ := exists_positive_normalization f hf1 hroots
  simp only [eval_mul, eval_C]
  exact mul_pos hA (budgetPolynomial_eval_pos c _ (fun ν _ => hc ν) hx)

/-- The polynomial reduction for every polynomial in the exact class of Theorem 26.
The conclusion has the same hypotheses as the input, so the reduction can be repeated
without leaving the degree bound or spending additional budget. -/
theorem exists_budget_reduction_general (f : ℝ[X]) (hf1 : 0 < f.eval 1)
    (hroots : ∀ z : ℂ, aeval z f = 0 → z.im = 0 ∧ z.re < 0)
    (lam : ℝ) (hlam : 0 < lam)
    (hbudget : (derivative f).eval 1 / f.eval 1 ≤ 2 * lam) :
    ∃ a ∈ Set.Icc (0 : ℝ) 1, ∃ g : ℝ[X],
      (X - C a) * g = C (2 * lam) * X * f - derivative f ∧
      g.natDegree = f.natDegree ∧
      (∀ x : ℝ, 0 ≤ x → 0 < g.eval x) ∧
      (∀ z : ℂ, aeval z g = 0 → z.im = 0 ∧ z.re < 0) ∧
      (derivative g).eval 1 / g.eval 1 ≤ (derivative f).eval 1 / f.eval 1 ∧
      (derivative g).eval 1 / g.eval 1 ≤ 2 * lam := by
  obtain ⟨c, n, A, hA, hc, rfl⟩ := exists_positive_normalization f hf1 hroots
  rw [log_derivative_C_mul _ A hA.ne'] at hbudget
  obtain ⟨a, ha, g, hfactor, hdegree, hpos, hreal, hlog, hbound⟩ :=
    exists_budget_reduction c (Finset.range n) (fun ν _ => hc ν) lam hlam hbudget
  refine ⟨a, ha, C A * g, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [derivative_C_mul]
    calc
      (X - C a) * (C A * g) = C A * ((X - C a) * g) := by ring
      _ = _ := by rw [hfactor]; ring
  · rw [natDegree_C_mul hA.ne', natDegree_C_mul hA.ne', hdegree]
  · intro x hx
    simpa only [eval_mul, eval_C] using mul_pos hA (hpos x hx)
  · intro z hz
    have hAz : (algebraMap ℝ ℂ A) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
    simp only [map_mul, aeval_C] at hz
    exact hreal z ((mul_eq_zero.mp hz).resolve_left hAz)
  · simpa only [log_derivative_C_mul _ A hA.ne'] using hlog
  · simpa only [log_derivative_C_mul _ A hA.ne'] using hbound

end
end RHClose.BudgetNormalization
