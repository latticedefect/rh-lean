import RHClose.BudgetNormalization
import RHClose.DeBruijnGeneral

/-!
# Decay of the budget kernel

The finite-product budget kernels belong to the super-Gaussian class used by the
existing integral-transform theorems. The estimates use the actual kernel and
do not assume a zero strip or either unproved budget-transform conclusion.

Corpus search: polynomial/exponential integrability, cosh bounds, and integral
majorants across SpherePacking, Mathlib, ClassicalRH, RiemannHypothesis, and
PrimeNumberTheoremAnd. Foundations: Real.hasSum_cosh in Mathlib's trigonometric
series, RHClose/DeBruijnGeneral.lean's SuperGaussian and heat_integrable, and
RHClose/BudgetNormalization.lean's exact positive factorization.
-/

namespace RHClose.BudgetKernel

open Polynomial RHClose.DeBruijnBudget RHClose.BudgetNormalization
open RHClose.DeBruijnGeneral
open MeasureTheory Set
open scoped BigOperators

noncomputable section

/-- The real kernel whose full-line cosine transform is `budgetTransform`. -/
def kernel (lam : ℝ) (f : ℝ[X]) (u : ℝ) : ℝ :=
  Real.exp (-lam * Real.cosh u ^ 2) * f.eval (Real.cosh u)

private theorem cosh_lower (u : ℝ) : 1 + u ^ 2 / 2 ≤ Real.cosh u := by
  have hs := Real.hasSum_cosh u
  have h := hs.summable.sum_le_tsum (Finset.range 2)
    (fun i _ => div_nonneg ((even_two_mul i).pow_nonneg u) (by positivity))
  rw [hs.tsum_eq] at h
  simpa [Finset.sum_range_succ, Nat.factorial] using h

/-- A single cubic-decay envelope absorbs every finite-product exponential bound. -/
theorem exponent_bound (lam : ℝ) (hlam : 0 < lam) (S u : ℝ) :
    -lam * Real.cosh u ^ 2 + S * Real.cosh u ≤
      (8 / lam) ^ 3 + S ^ 2 / (2 * lam) - |u| ^ 3 := by
  let v := |u|
  let y := Real.cosh u
  have hv : 0 ≤ v := abs_nonneg u
  have hy : v ^ 2 / 2 ≤ y := by
    have h := cosh_lower u
    dsimp [v, y]
    rw [sq_abs]
    linarith
  have hy2 : v ^ 4 / 4 ≤ y ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ v ^ 2 / 2) hy 2
    nlinarith
  have hden : 2 * lam ≠ 0 := by positivity
  have hcancel := div_mul_cancel₀ (S ^ 2) hden
  have hlinear : S * y ≤ lam / 2 * y ^ 2 + S ^ 2 / (2 * lam) := by
    nlinarith [sq_nonneg (lam * y - S)]
  have hcubic : v ^ 3 ≤ lam / 8 * v ^ 4 + (8 / lam) ^ 3 := by
    by_cases hsmall : v ≤ 8 / lam
    · have h := pow_le_pow_left₀ hv hsmall 3
      have hp : 0 ≤ lam / 8 * v ^ 4 := by positivity
      linarith
    · have hvlarge : 8 < v * lam := (div_lt_iff₀ hlam).mp (lt_of_not_ge hsmall)
      have h := mul_le_mul_of_nonneg_right hvlarge.le (pow_nonneg hv 3)
      have hp : 0 ≤ (8 / lam) ^ 3 := by positivity
      nlinarith
  have hquad := mul_le_mul_of_nonneg_left hy2 (show 0 ≤ lam / 2 by positivity)
  change -lam * y ^ 2 + S * y ≤ _ - v ^ 3
  linarith

/-- Positive linear factors admit an exponential bound controlled by their coefficient sum. -/
theorem budgetPolynomial_eval_le_exp (c : ℕ → ℝ) (s : Finset ℕ)
    (hc : ∀ ν ∈ s, 0 < c ν) {x : ℝ} (hx : 0 ≤ x) :
    (budgetPolynomial c s).eval x ≤ Real.exp ((∑ ν ∈ s, c ν) * x) := by
  rw [budgetPolynomial_eval, Finset.sum_mul, Real.exp_sum]
  apply Finset.prod_le_prod
  · intro ν hν
    nlinarith [mul_nonneg (hc ν hν).le hx]
  · intro ν _
    linarith [Real.add_one_le_exp (c ν * x)]

/-- Every admissible polynomial produces a continuous kernel with cubic exponential decay. -/
theorem kernel_superGaussian (f : ℝ[X]) (hf1 : 0 < f.eval 1)
    (hroots : ∀ z : ℂ, aeval z f = 0 → z.im = 0 ∧ z.re < 0)
    (lam : ℝ) (hlam : 0 < lam) : SuperGaussian (kernel lam f) := by
  obtain ⟨c, n, A, hA, hc, rfl⟩ := exists_positive_normalization f hf1 hroots
  let S : ℝ := ∑ ν ∈ Finset.range n, c ν
  let B : ℝ := (8 / lam) ^ 3 + S ^ 2 / (2 * lam)
  refine ⟨by unfold kernel; fun_prop, A * Real.exp B, 3, by norm_num, ?_⟩
  intro u
  have hy : 0 ≤ Real.cosh u := (Real.cosh_pos u).le
  have hp := budgetPolynomial_eval_pos c (Finset.range n) (fun ν _ => hc ν) hy
  have hb := budgetPolynomial_eval_le_exp c (Finset.range n) (fun ν _ => hc ν) hy
  have hkernel : 0 < kernel lam (C A * budgetPolynomial c (Finset.range n)) u := by
    unfold kernel
    simp only [eval_mul, eval_C]
    exact mul_pos (Real.exp_pos _) (mul_pos hA hp)
  rw [abs_of_pos hkernel]
  rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
  calc
    kernel lam (C A * budgetPolynomial c (Finset.range n)) u ≤
        A * Real.exp (-lam * Real.cosh u ^ 2 + S * Real.cosh u) := by
      unfold kernel
      simp only [eval_mul, eval_C, Real.exp_add]
      calc
        _ ≤ Real.exp (-lam * Real.cosh u ^ 2) * (A * Real.exp (S * Real.cosh u)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hA.le) (Real.exp_pos _).le
        _ = _ := by ring
    _ ≤ A * Real.exp (B - |u| ^ 3) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (exponent_bound lam hlam S u)) hA.le
    _ = A * Real.exp B * Real.exp (-(|u| ^ 3)) := by rw [Real.exp_sub, Real.exp_neg]; ring

/-- Absolute integrability of the actual full-line cosine-transform integrand. -/
theorem budget_integrable (f : ℝ[X]) (hf1 : 0 < f.eval 1)
    (hroots : ∀ z : ℂ, aeval z f = 0 → z.im = 0 ∧ z.re < 0)
    (lam : ℝ) (hlam : 0 < lam) (z : ℂ) :
    Integrable (fun u : ℝ => (kernel lam f u : ℂ) * Complex.cos (z * u)) := by
  have hhalf : IntegrableOn
      (fun u : ℝ => (kernel lam f u : ℂ) * Complex.cos (z * u)) (Ioi 0) := by
    simpa [heat] using heat_integrable (kernel_superGaussian f hf1 hroots lam hlam) 0 z
  have hleft : IntegrableOn
      (fun u : ℝ => (kernel lam f u : ℂ) * Complex.cos (z * u)) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding (fun u : ℝ => -u) :=
      (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp only [Function.comp_def, kernel, Real.cosh_neg, Complex.ofReal_neg,
      mul_neg, Complex.cos_neg, neg_preimage, neg_Iic, neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hhalf
  have h := hleft.union hhalf
  simpa only [Iic_union_Ioi, integrableOn_univ] using h

/-- The full-line budget transform equals twice the existing half-line transform. -/
theorem budgetTransform_eq_two_transform (f : ℝ[X]) (hf1 : 0 < f.eval 1)
    (hroots : ∀ z : ℂ, aeval z f = 0 → z.im = 0 ∧ z.re < 0)
    (lam : ℝ) (hlam : 0 < lam) (z : ℂ) :
    budgetTransform lam (fun u => f.eval (Real.cosh u)) z =
      2 * transform (kernel lam f) z := by
  let F : ℝ → ℂ := fun u => (kernel lam f u : ℂ) * Complex.cos (z * u)
  have hi : Integrable F := budget_integrable f hf1 hroots lam hlam z
  have heven : ∀ u, F (-u) = F u := by
    intro u
    simp [F, kernel]
  have hneg : (∫ u in Iic (0 : ℝ), F u) = ∫ u in Ioi (0 : ℝ), F u := by
    simpa only [heven, neg_zero] using integral_comp_neg_Iic 0 F
  change (∫ u, F u) = 2 * ∫ u in Ioi (0 : ℝ), F u
  rw [← integral_add_compl measurableSet_Iic hi, compl_Iic, hneg, two_mul]

/-- The budget transform is entire, independently of the still-open real-zero theorem. -/
theorem budgetTransform_differentiable (f : ℝ[X]) (hf1 : 0 < f.eval 1)
    (hroots : ∀ z : ℂ, aeval z f = 0 → z.im = 0 ∧ z.re < 0)
    (lam : ℝ) (hlam : 0 < lam) :
    Differentiable ℂ (budgetTransform lam (fun u => f.eval (Real.cosh u))) := by
  have h : Differentiable ℂ (transform (kernel lam f)) := by
    have hheat : heat 0 (kernel lam f) = kernel lam f := by funext u; simp [heat]
    simpa only [hheat] using transform_heat_differentiable (kernel_superGaussian f hf1 hroots lam hlam) 0
  have heq : budgetTransform lam (fun u => f.eval (Real.cosh u)) =
      fun z => 2 * transform (kernel lam f) z :=
    funext (budgetTransform_eq_two_transform f hf1 hroots lam hlam)
  rw [heq]
  exact h.const_mul 2

/-- Strict positivity of the real kernel. -/
theorem kernel_pos (f : ℝ[X]) (hf1 : 0 < f.eval 1)
    (hroots : ∀ z : ℂ, aeval z f = 0 → z.im = 0 ∧ z.re < 0)
    (lam u : ℝ) : 0 < kernel lam f u :=
  mul_pos (Real.exp_pos _)
    (eval_pos_of_negative_roots f hf1 hroots (Real.cosh_pos u).le)

/-- Positivity at zero excludes an identically zero transform. -/
theorem budgetTransform_zero_re_pos (f : ℝ[X]) (hf1 : 0 < f.eval 1)
    (hroots : ∀ z : ℂ, aeval z f = 0 → z.im = 0 ∧ z.re < 0)
    (lam : ℝ) (hlam : 0 < lam) :
    0 < (budgetTransform lam (fun u => f.eval (Real.cosh u)) 0).re := by
  have hiC : Integrable (fun u : ℝ => (kernel lam f u : ℂ)) := by
    simpa using budget_integrable f hf1 hroots lam hlam 0
  have hi : Integrable (kernel lam f) := by simpa using hiC.re
  have hpos : 0 < ∫ u, kernel lam f u := by
    rw [integral_pos_iff_support_of_nonneg (fun u => (kernel_pos f hf1 hroots lam u).le) hi]
    have hs : Function.support (kernel lam f) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro u
      exact (kernel_pos f hf1 hroots lam u).ne'
    simp [hs]
  change 0 < (∫ u : ℝ, (kernel lam f u : ℂ) * Complex.cos (0 * u)).re
  simpa only [zero_mul, Complex.cos_zero, mul_one, integral_complex_ofReal,
    Complex.ofReal_re] using hpos

end
end RHClose.BudgetKernel
