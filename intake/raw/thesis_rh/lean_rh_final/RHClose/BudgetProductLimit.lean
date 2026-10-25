import RHClose.DeBruijnBudget
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn

/-!
# Convergence and domination of budget products

Corpus search (2026-09-06): `multipliable_one_add`, `multipliable.*summable`,
`prod.*exp`, `tprod.*pos`, `tendstoUniformly.*prod`, and
`tendstoLocallyUniformly.*prod` across SpherePacking, Mathlib, ClassicalRH,
RiemannHypothesis, and PrimeNumberTheoremAnd.

Foundations: SpherePacking/ModularForms/MultipliableLemmas.lean and the public
`prod_tendstoUniformlyOn_tprod'` in SpherePacking/ModularForms/Eta.lean. We use
their underlying Mathlib results directly, particularly
`Summable.hasProdUniformlyOn_nat_one_add` and
`Real.rexp_tsum_eq_tprod` from Analysis/SpecialFunctions/Log/Summable.lean.

These results justify convergence of the product in the infinite budget target,
including local uniform convergence in a complex argument. They do not assert
real-rootedness of a transform and do not use either budget transform target.
-/

namespace RHClose.DeBruijnBudget

open Filter Topology
open scoped BigOperators

noncomputable section

/-- A summable coefficient sequence gives a convergent real product at every argument. -/
theorem budgetProduct_multipliable (c : ℕ → ℝ) (hsum : Summable c) (x : ℝ) :
    Multipliable (fun n => 1 + c n * x) :=
  Real.multipliable_one_add_of_summable (hsum.mul_right x)

/-- For nonnegative coefficients and argument the limiting product is strictly positive. -/
theorem budgetProduct_pos (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n)
    (hsum : Summable c) {x : ℝ} (hx : 0 ≤ x) :
    0 < ∏' n, (1 + c n * x) := by
  rw [← Real.rexp_tsum_eq_tprod
    (fun n => add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (hc n) hx))
    (Real.summable_log_one_add_of_summable (hsum.mul_right x))]
  exact Real.exp_pos _

/-- Every finite product has the same coefficient-sum exponential majorant. -/
theorem budgetProduct_finset_le_exp (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n)
    (hsum : Summable c) (s : Finset ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (∏ n ∈ s, (1 + c n * x)) ≤ Real.exp ((∑' n, c n) * x) := by
  calc
    (∏ n ∈ s, (1 + c n * x)) ≤ ∏ n ∈ s, Real.exp (c n * x) := by
      apply Finset.prod_le_prod
      · intro n hn
        exact add_nonneg zero_le_one (mul_nonneg (hc n) hx)
      · intro n hn
        simpa [add_comm] using Real.add_one_le_exp (c n * x)
    _ = Real.exp ((∑ n ∈ s, c n) * x) := by
      rw [← Real.exp_sum, Finset.sum_mul]
    _ ≤ Real.exp ((∑' n, c n) * x) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right
        (hsum.sum_le_tsum s (fun n _ => hc n)) hx

/-- The same majorant expressed using the existing budget polynomial API. -/
theorem budgetPolynomial_eval_le_exp (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n)
    (hsum : Summable c) (s : Finset ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (budgetPolynomial c s).eval x ≤ Real.exp ((∑' n, c n) * x) := by
  rw [budgetPolynomial_eval]
  exact budgetProduct_finset_le_exp c hc hsum s hx

/-- Finite budget polynomials converge pointwise to the infinite product. -/
theorem budgetPolynomial_eval_tendsto (c : ℕ → ℝ) (hsum : Summable c) (x : ℝ) :
    Tendsto (fun N => (budgetPolynomial c (Finset.range N)).eval x) atTop
      (𝓝 (∏' n, (1 + c n * x))) := by
  simpa only [budgetPolynomial_eval] using
    (budgetProduct_multipliable c hsum x).hasProd.tendsto_prod_nat

/-- Passing the common exponential bound to the limit. -/
theorem budgetProduct_le_exp (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n)
    (hsum : Summable c) {x : ℝ} (hx : 0 ≤ x) :
    (∏' n, (1 + c n * x)) ≤ Real.exp ((∑' n, c n) * x) := by
  apply le_of_tendsto (budgetPolynomial_eval_tendsto c hsum x)
  exact Filter.Eventually.of_forall (fun N =>
    budgetPolynomial_eval_le_exp c hc hsum (Finset.range N) hx)

/-- Uniform convergence of real budget polynomials on every compact set. -/
theorem budgetPolynomial_eval_tendstoUniformlyOn (c : ℕ → ℝ) (hsum : Summable c)
    (K : Set ℝ) (hK : IsCompact K) :
    TendstoUniformlyOn (fun N x => (budgetPolynomial c (Finset.range N)).eval x)
      (fun x => ∏' n, (1 + c n * x)) atTop K := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have hconv := Summable.hasProdUniformlyOn_nat_one_add
    (f := fun n (x : ℝ) => c n * x) hK (hsum.norm.mul_right R)
    (Filter.Eventually.of_forall (fun n x hx => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hR x hx) (norm_nonneg _)))
    (fun n => by fun_prop)
  simpa only [budgetPolynomial_eval] using hconv.tendstoUniformlyOn_finsetRange

/-- Compact-uniform convergence also holds for the associated complex products. -/
theorem budgetProduct_complex_tendstoUniformlyOn (c : ℕ → ℝ) (hsum : Summable c)
    (K : Set ℂ) (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun N z => ∏ n ∈ Finset.range N, (1 + (c n : ℂ) * z))
      (fun z => ∏' n, (1 + (c n : ℂ) * z)) atTop K := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  apply HasProdUniformlyOn.tendstoUniformlyOn_finsetRange
  apply Summable.hasProdUniformlyOn_nat_one_add hK (hsum.norm.mul_right R)
  · exact Filter.Eventually.of_forall (fun n z hz => by
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (hR z hz) (norm_nonneg _))
  · intro n
    fun_prop

/-- The complex product is a locally uniform limit on the whole plane. -/
theorem budgetProduct_complex_tendstoLocallyUniformly (c : ℕ → ℝ)
    (hsum : Summable c) :
    TendstoLocallyUniformly
      (fun N z => ∏ n ∈ Finset.range N, (1 + (c n : ℂ) * z))
      (fun z => ∏' n, (1 + (c n : ℂ) * z)) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  exact budgetProduct_complex_tendstoUniformlyOn c hsum

end

end RHClose.DeBruijnBudget
