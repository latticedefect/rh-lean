import RHClose.BudgetKernel
import RHClose.BudgetProductLimit

/-!
# Locally uniform convergence of budget transforms

The proof follows the scalar-error dominated convergence argument in
RHClose/DeBruijnGeneral.lean (`tendsto_Kcosh_diag`, lines 733--858). The
integrable envelope is obtained from its public `heat_integrable` and
BudgetKernel.exponent_bound, rather than assuming the budget real-zero target.

Corpus searches: `dominated.*convergence`, `tendstoUniformly.*integral`,
`tendstoLocallyUniformly.*integral`, `norm_cos_le`, and `integrable.*exp.*abs`
across SpherePacking, Mathlib, ClassicalRH, RiemannHypothesis, and
PrimeNumberTheoremAnd. Mathlib's DominatedConvergence.lean supplies the
scalar DCT. BudgetProductLimit supplies product convergence and domination.
-/

namespace RHClose.BudgetTransformLimit

open Filter Topology MeasureTheory Set Polynomial
open RHClose.DeBruijnBudget RHClose.DeBruijnGeneral
open scoped BigOperators

noncomputable section

/-- An envelope including the exponential weight needed on bounded complex sets. -/
def envelope (lam S R u : ℝ) : ℝ :=
  Real.exp (-lam * Real.cosh u ^ 2 + S * Real.cosh u + R * |u|)

private theorem abs_le_cosh (u : ℝ) : |u| ≤ Real.cosh u := by
  have hs := Real.hasSum_cosh u
  have h := hs.summable.sum_le_tsum (Finset.range 2)
    (fun i _ => div_nonneg ((even_two_mul i).pow_nonneg u) (by positivity))
  rw [hs.tsum_eq] at h
  have hlow : 1 + u ^ 2 / 2 ≤ Real.cosh u := by
    simpa [Finset.sum_range_succ, Nat.factorial] using h
  nlinarith [sq_nonneg (|u| - 1), sq_abs u]

theorem envelope_superGaussian (lam : ℝ) (hlam : 0 < lam) (S R : ℝ) :
    SuperGaussian (envelope lam S R) := by
  let B := (8 / lam) ^ 3 + (S + |R|) ^ 2 / (2 * lam)
  refine ⟨by unfold envelope; fun_prop, Real.exp B, 3, by norm_num, ?_⟩
  intro u
  change |Real.exp (-lam * Real.cosh u ^ 2 + S * Real.cosh u + R * |u|)| ≤ _
  rw [abs_of_pos (Real.exp_pos _)]
  rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
  have hR : R * |u| ≤ |R| * Real.cosh u :=
    (mul_le_mul_of_nonneg_right (le_abs_self R) (abs_nonneg u)).trans
      (mul_le_mul_of_nonneg_left (abs_le_cosh u) (abs_nonneg R))
  have hb := BudgetKernel.exponent_bound lam hlam (S + |R|) u
  calc
    envelope lam S R u ≤ Real.exp (B - |u| ^ 3) := by
      apply Real.exp_le_exp.mpr
      dsimp [B]
      nlinarith
    _ = Real.exp B * Real.exp (-(|u| ^ 3)) := by simp only [← Real.exp_add, sub_eq_add_neg]

/-- Full-line integrability of the weighted common envelope. -/
theorem envelope_integrable (lam : ℝ) (hlam : 0 < lam) (S R : ℝ) :
    Integrable (envelope lam S R) := by
  have hhalfC : IntegrableOn (fun u : ℝ => (envelope lam S R u : ℂ)) (Ioi 0) := by
    simpa [heat] using heat_integrable (envelope_superGaussian lam hlam S R) 0 0
  have hhalf : IntegrableOn (envelope lam S R) (Ioi 0) := by
    simpa using hhalfC.re
  have hleft : IntegrableOn (envelope lam S R) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding (fun u : ℝ => -u) :=
      (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp only [Function.comp_def, envelope, Real.cosh_neg, abs_neg,
      neg_preimage, neg_Iic, neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hhalf
  simpa only [Iic_union_Ioi, integrableOn_univ] using hleft.union hhalf

private theorem norm_cos_le (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp |w.im| := by
  have h1 : Complex.cos w = Complex.cosh (w * Complex.I) := (Complex.cosh_mul_I w).symm
  have h2 := Complex.two_cosh (w * Complex.I)
  have heq : Complex.cosh (w * Complex.I) =
      (Complex.exp (w * Complex.I) + Complex.exp (-(w * Complex.I))) / 2 := by
    rw [eq_div_iff (two_ne_zero)]
    linear_combination h2
  rw [h1, heq]
  have htri : ‖(Complex.exp (w * Complex.I) + Complex.exp (-(w * Complex.I))) / 2‖ ≤
      (‖Complex.exp (w * Complex.I)‖ + ‖Complex.exp (-(w * Complex.I))‖) / 2 := by
    rw [norm_div, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
    exact div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
  refine htri.trans ?_
  rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re, Complex.mul_I_re, neg_neg]
  have hneg := Real.exp_le_exp.mpr (neg_le_abs w.im)
  have hpos := Real.exp_le_exp.mpr (le_abs_self w.im)
  linarith

private theorem norm_cos_mul_le {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) (u : ℝ) :
    ‖Complex.cos (z * u)‖ ≤ Real.exp (R * |u|) := by
  have hb := norm_cos_le (z * u)
  have him : (z * (u : ℂ)).im = z.im * u := by simp [Complex.mul_im]
  rw [him, abs_mul] at hb
  exact hb.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right ((Complex.abs_im_le_norm z).trans hz) (abs_nonneg u)))

private theorem envelope_mul_exp (lam S R u : ℝ) :
    envelope lam S 0 u * Real.exp (R * |u|) = envelope lam S R u := by
  simp only [envelope, zero_mul, add_zero, ← Real.exp_add]

theorem integrable_cos_of_bound (lam : ℝ) (hlam : 0 < lam) (S : ℝ)
    {f : ℝ → ℝ} (hf : Continuous f) (hb : ∀ u, |f u| ≤ envelope lam S 0 u) (z : ℂ) :
    Integrable (fun u : ℝ => (f u : ℂ) * Complex.cos (z * u)) := by
  apply (envelope_integrable lam hlam S ‖z‖).mono' (by fun_prop)
  filter_upwards with u
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    |f u| * ‖Complex.cos (z * u)‖ ≤ envelope lam S 0 u * Real.exp (‖z‖ * |u|) :=
      mul_le_mul (hb u) (norm_cos_mul_le le_rfl u) (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := envelope_mul_exp lam S ‖z‖ u

private theorem error_bound (lam S R : ℝ) {f g : ℝ → ℝ}
    (hf : ∀ u, |f u| ≤ envelope lam S 0 u)
    (hg : ∀ u, |g u| ≤ envelope lam S 0 u) (u : ℝ) :
    ‖|f u - g u| * Real.exp (R * |u|)‖ ≤ 2 * envelope lam S R u := by
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h : |f u - g u| ≤ 2 * envelope lam S 0 u :=
    (abs_sub (f u) (g u)).trans (by linarith [hf u, hg u])
  calc
    |f u - g u| * Real.exp (R * |u|) ≤
        (2 * envelope lam S 0 u) * Real.exp (R * |u|) :=
      mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, envelope_mul_exp]

private theorem error_integrable (lam : ℝ) (hlam : 0 < lam) (S R : ℝ)
    {f g : ℝ → ℝ} (hfc : Continuous f) (hgc : Continuous g)
    (hf : ∀ u, |f u| ≤ envelope lam S 0 u)
    (hg : ∀ u, |g u| ≤ envelope lam S 0 u) :
    Integrable (fun u => |f u - g u| * Real.exp (R * |u|)) := by
  exact ((envelope_integrable lam hlam S R).const_mul 2).mono' (by fun_prop)
    (Filter.Eventually.of_forall (error_bound lam S R hf hg))

/-- A common envelope turns pointwise kernel convergence into locally uniform transform convergence. -/
theorem cosineTransform_tendstoLocallyUniformly (lam : ℝ) (hlam : 0 < lam) (S : ℝ)
    {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} (hfc : ∀ n, Continuous (f n)) (hgc : Continuous g)
    (hf : ∀ n u, |f n u| ≤ envelope lam S 0 u)
    (hg : ∀ u, |g u| ≤ envelope lam S 0 u)
    (hlim : ∀ u, Tendsto (fun n => f n u) atTop (𝓝 (g u))) :
    TendstoLocallyUniformly
      (fun n z => ∫ u : ℝ, (f n u : ℂ) * Complex.cos (z * u))
      (fun z => ∫ u : ℝ, (g u : ℂ) * Complex.cos (z * u)) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have herr : Tendsto
      (fun n => ∫ u : ℝ, |f n u - g u| * Real.exp (R * |u|)) atTop (𝓝 0) := by
    have hDCT := tendsto_integral_of_dominated_convergence
      (fun u => 2 * envelope lam S R u)
      (fun n => show AEStronglyMeasurable
        (fun u => |f n u - g u| * Real.exp (R * |u|)) volume from by
          have := hfc n
          fun_prop)
      ((envelope_integrable lam hlam S R).const_mul 2)
      (fun n => Filter.Eventually.of_forall (error_bound lam S R (hf n) hg))
      (show ∀ᵐ u : ℝ, Tendsto
          (fun n => |f n u - g u| * Real.exp (R * |u|)) atTop (𝓝 (0 : ℝ)) from by
        filter_upwards with u
        simpa using ((hlim u).sub
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => g u) atTop (𝓝 (g u)))).abs.mul_const
          (Real.exp (R * |u|)))
    simpa using hDCT
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [herr.eventually (isOpen_Iio.mem_nhds hε)] with n hn z hz
  rw [dist_eq_norm, norm_sub_rev]
  apply lt_of_le_of_lt ?_ hn
  rw [← integral_sub (integrable_cos_of_bound lam hlam S (hfc n) (hf n) z)
    (integrable_cos_of_bound lam hlam S hgc hg z)]
  apply norm_integral_le_of_norm_le (error_integrable lam hlam S R (hfc n) hgc (hf n) hg)
  filter_upwards with u
  rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_cos_mul_le (hR z hz) u) (abs_nonneg _)

/-- The limiting real budget kernel. -/
def productKernel (c : ℕ → ℝ) (lam u : ℝ) : ℝ :=
  Real.exp (-lam * Real.cosh u ^ 2) * ∏' n, (1 + c n * Real.cosh u)

theorem productKernel_continuous (c : ℕ → ℝ) (hsum : Summable c) (lam : ℝ) :
    Continuous (productKernel c lam) := by
  have hconv : TendstoLocallyUniformly
      (fun N x => (budgetPolynomial c (Finset.range N)).eval x)
      (fun x => ∏' n, (1 + c n * x)) atTop := by
    rw [tendstoLocallyUniformly_iff_forall_isCompact]
    exact budgetPolynomial_eval_tendstoUniformlyOn c hsum
  have hcont : Continuous (fun x : ℝ => ∏' n, (1 + c n * x)) :=
    hconv.continuous (Filter.Eventually.of_forall (fun N => by fun_prop)).frequently
  exact (by fun_prop : Continuous (fun u => Real.exp (-lam * Real.cosh u ^ 2))).mul
    (hcont.comp Real.continuous_cosh)

theorem productKernel_pos (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n)
    (hsum : Summable c) (lam u : ℝ) : 0 < productKernel c lam u :=
  mul_pos (Real.exp_pos _) (budgetProduct_pos c hc hsum (Real.cosh_pos u).le)

theorem productKernel_bound (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n)
    (hsum : Summable c) (lam u : ℝ) :
    |productKernel c lam u| ≤ envelope lam (∑' n, c n) 0 u := by
  rw [abs_of_pos (productKernel_pos c hc hsum lam u)]
  unfold productKernel envelope
  rw [zero_mul, add_zero, Real.exp_add]
  exact mul_le_mul_of_nonneg_left
    (budgetProduct_le_exp c hc hsum (Real.cosh_pos u).le) (Real.exp_pos _).le

/-- The finite budget transforms converge locally uniformly to the infinite-product transform. -/
theorem budgetTransform_tendstoLocallyUniformly (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    (hsum : Summable c) (lam : ℝ) (hlam : 0 < lam) :
    TendstoLocallyUniformly
      (fun N => budgetTransform lam
        (fun u => (budgetPolynomial c (Finset.range N)).eval (Real.cosh u)))
      (budgetTransform lam (fun u => ∏' n, (1 + c n * Real.cosh u))) atTop := by
  apply cosineTransform_tendstoLocallyUniformly lam hlam (∑' n, c n)
    (f := fun N => BudgetKernel.kernel lam (budgetPolynomial c (Finset.range N)))
    (g := productKernel c lam)
  · intro N
    unfold BudgetKernel.kernel
    fun_prop
  · exact productKernel_continuous c hsum lam
  · intro N u
    have hp := budgetPolynomial_eval_pos c (Finset.range N) (fun n _ => hc n)
      (Real.cosh_pos u).le
    unfold BudgetKernel.kernel
    rw [abs_of_pos (mul_pos (Real.exp_pos _) hp)]
    unfold envelope
    rw [zero_mul, add_zero, Real.exp_add]
    exact mul_le_mul_of_nonneg_left
      (DeBruijnBudget.budgetPolynomial_eval_le_exp c (fun n => (hc n).le) hsum
        (Finset.range N) (Real.cosh_pos u).le) (Real.exp_pos _).le
  · exact productKernel_bound c (fun n => (hc n).le) hsum lam
  · intro u
    exact (budgetPolynomial_eval_tendsto c hsum (Real.cosh u)).const_mul
      (Real.exp (-lam * Real.cosh u ^ 2))

private theorem finite_budgetTransform_differentiable (c : ℕ → ℝ)
    (hc : ∀ n, 0 < c n) (lam : ℝ) (hlam : 0 < lam) (N : ℕ) :
    Differentiable ℂ (budgetTransform lam
      (fun u => (budgetPolynomial c (Finset.range N)).eval (Real.cosh u))) :=
  BudgetKernel.budgetTransform_differentiable (budgetPolynomial c (Finset.range N))
    (budgetPolynomial_eval_pos c (Finset.range N) (fun n _ => hc n) (by norm_num))
    (fun z hz => budgetPolynomial_roots c (Finset.range N) (fun n _ => hc n) hz)
    lam hlam

/-- The infinite-product budget transform is entire. -/
theorem product_budgetTransform_differentiable (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    (hsum : Summable c) (lam : ℝ) (hlam : 0 < lam) :
    Differentiable ℂ (budgetTransform lam (fun u => ∏' n, (1 + c n * Real.cosh u))) := by
  apply differentiableOn_univ.mp
  apply (budgetTransform_tendstoLocallyUniformly c hc hsum lam hlam).tendstoLocallyUniformlyOn.differentiableOn
  · exact Filter.Eventually.of_forall (fun N =>
      (finite_budgetTransform_differentiable c hc lam hlam N).differentiableOn)
  · exact isOpen_univ

/-- Strict positivity at zero excludes an identically zero limiting transform. -/
theorem product_budgetTransform_zero_re_pos (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n)
    (hsum : Summable c) (lam : ℝ) (hlam : 0 < lam) :
    0 < (budgetTransform lam (fun u => ∏' n, (1 + c n * Real.cosh u)) 0).re := by
  have hiC : Integrable (fun u : ℝ => (productKernel c lam u : ℂ)) := by
    simpa using integrable_cos_of_bound lam hlam (∑' n, c n)
      (productKernel_continuous c hsum lam) (productKernel_bound c hc hsum lam) 0
  have hi : Integrable (productKernel c lam) := by simpa using hiC.re
  have hpos : 0 < ∫ u, productKernel c lam u := by
    rw [integral_pos_iff_support_of_nonneg
      (fun u => (productKernel_pos c hc hsum lam u).le) hi]
    have hs : Function.support (productKernel c lam) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro u
      exact (productKernel_pos c hc hsum lam u).ne'
    simp [hs]
  change 0 < (∫ u : ℝ, (productKernel c lam u : ℂ) * Complex.cos (0 * u)).re
  simpa only [zero_mul, Complex.cos_zero, mul_one, integral_complex_ofReal,
    Complex.ofReal_re] using hpos

/-- Conditional closure of the infinite-product target from the finite-polynomial theorem.
The finite real-zero theorem is an explicit hypothesis, not the unproved declaration. -/
theorem deBruijn_budget_prod_of_poly
    (hpoly : ∀ (f : ℝ[X]), 0 < f.eval 1 →
      (∀ z : ℂ, aeval z f = 0 → z.im = 0 ∧ z.re < 0) →
      ∀ (lam : ℝ), 0 < lam → (derivative f).eval 1 / f.eval 1 ≤ 2 * lam →
      ∀ z : ℂ, budgetTransform lam (fun u => f.eval (Real.cosh u)) z = 0 → z.im = 0)
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) (hsum : Summable c)
    (lam : ℝ) (hlam : 0 < lam) (hbudget : ∑' n, c n / (1 + c n) ≤ 2 * lam) :
    ∀ z : ℂ, budgetTransform lam (fun u => ∏' n, (1 + c n * Real.cosh u)) z = 0 →
      z.im = 0 := by
  have hreal : ∀ᶠ N : ℕ in atTop, ∀ z : ℂ,
      budgetTransform lam
        (fun u => (budgetPolynomial c (Finset.range N)).eval (Real.cosh u)) z = 0 →
      z.im = 0 := by
    filter_upwards with N
    obtain ⟨hpos, hroots, hb⟩ := budgetPolynomial_admissible c hc hsum lam hbudget
      (Finset.range N)
    exact hpoly _ hpos hroots lam hlam hb
  have hnz : budgetTransform lam (fun u => ∏' n, (1 + c n * Real.cosh u)) ≠ 0 := by
    intro hzero
    have hp := product_budgetTransform_zero_re_pos c (fun n => (hc n).le) hsum lam hlam
    have hz := congrFun hzero 0
    simp only [Pi.zero_apply] at hz
    rw [hz] at hp
    exact (lt_irrefl 0) hp
  intro z hz
  exact RiemannHypothesis.HurwitzZeros.im_eq_zero_of_limit
    (finite_budgetTransform_differentiable c hc lam hlam)
    (product_budgetTransform_differentiable c hc hsum lam hlam)
    hreal (budgetTransform_tendstoLocallyUniformly c hc hsum lam hlam) hnz hz

end

end RHClose.BudgetTransformLimit
