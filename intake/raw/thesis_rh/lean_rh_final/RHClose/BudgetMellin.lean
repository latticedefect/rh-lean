import RHClose.BesselGamma
import RHClose.BudgetQuadratic
import RHClose.BudgetKernel
import RHClose.BudgetLeastStrip
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# RHClose.BudgetMellin — the budget transform as a finite sum of Bessel-type integrals

Stage (C) of the analytic half of de Bruijn's Lemma 3 (`RHClose/BUDGET-INITIAL-STRIP.md`). For an admissible
`f = A ∏_{ν<m}(1 + c_ν X)` (`BudgetNormalization.exists_positive_normalization`):

* `B_neg_two_I_mul` — evenness: `B_f(−2is) = ∫ K_f(u) e^{2su} du`;
* `eval_cosh_eq_sum` — `f(cosh u) = Σ_{k≤2m} A 2^{−m} q_k e^{(m−k)u}`, from
  `1 + c cosh u = (e^u/2)(c + 2e^{−u} + ce^{−2u})` (`prod_eq_Q`);
* `integral_kernel_exp` — `∫ K_f e^{2su} = Σ_k A 2^{−m} q_k S₀(s + (m−k)/2)`,
  `S₀(w) = ∫ e^{−λcosh²u} e^{2wu} du` (`integrable_S0`: a Gaussian bound through `cosh² ≥ 1 + u²`);
* `S0_eq_J` — `S₀(w) = (e^{−λ/2}/2) J(λ/4, w)` (`t = e^v`, then `v = 2u`, `cosh 2u = 2cosh²u − 1`);
* **`B_eq_sum_J`** — `B_f(−2is) = (A e^{−λ/2}/2^{m+1}) Σ_k q_k J(λ/4, s + m/2 − k/2)`.

With `BudgetZeroFree.sum_J_ne_zero` (at `ν = s + m/2`) this makes `B_f(−2is) ≠ 0` for
`Re s ≥ A₀(λ/4, m) − m/2`. Corpus: Mathlib `MeasureTheory/Function/JacobianOneDim.lean`
(`integral_image_eq_integral_abs_deriv_smul`; no exp-substitution lemma exists in Mathlib or the sibling trees,
searched `integral_comp_exp`, `comp_exp`, `exp_image` — the one hit, `PrimeNumberTheoremAnd/Wiener.lean`'s
`comp_exp_support*`, concerns supports of `Ψ ∘ exp`, not integrals), `Measure/Haar/NormedSpace.lean`
(`Measure.integral_comp_mul_left`), `Group/Integral.lean` (`integral_neg_eq_self`),
`Gaussian/GaussianIntegral.lean` (`integrable_exp_neg_mul_sq`); `RHClose/BudgetKernel.lean` (`kernel`),
`RHClose/BudgetLeastStrip.lean` (`B`, `B_apply`), `RHClose/DeBruijnBudget.lean` (`budgetPolynomial_eval`).
-/

namespace RHClose.BudgetMellin

open MeasureTheory Set Finset
open RHClose.BesselGamma RHClose.BudgetQuadratic RHClose.BudgetKernel RHClose.DeBruijnBudget
open RHClose.BudgetLeastStrip Polynomial

noncomputable section

/-- The Mellin building block `S₀(w) = ∫ e^{−λ cosh²u} e^{2wu} du`. -/
def S0 (lam : ℝ) (w : ℂ) : ℂ :=
  ∫ u : ℝ, ((Real.exp (-lam * Real.cosh u ^ 2) : ℝ) : ℂ) * Complex.exp (2 * w * u)

theorem ofReal_exp_cpow (v : ℝ) (z : ℂ) : ((Real.exp v : ℝ) : ℂ) ^ z = Complex.exp (v * z) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos v).ne'),
    ← Complex.ofReal_log (Real.exp_pos v).le, Real.log_exp]

/-- `t = e^v`: `J(w) = ∫ e^{vw} e^{−2a cosh v} dv`. -/
theorem J_eq_integral_exp (a : ℝ) (w : ℂ) :
    J a w = ∫ v : ℝ, Complex.exp (v * w) * ((Real.exp (-(2 * a * Real.cosh v)) : ℝ) : ℂ) := by
  have h := integral_image_eq_integral_abs_deriv_smul (s := univ) (f := Real.exp) (f' := Real.exp)
    MeasurableSet.univ (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    Real.exp_injective.injOn
    (fun t : ℝ => (t : ℂ) ^ (w - 1) * ((Real.exp (-(a * (t + t⁻¹))) : ℝ) : ℂ))
  rw [image_univ, Real.range_exp, Measure.restrict_univ] at h
  rw [J, h]
  congr 1; ext v
  rw [abs_of_pos (Real.exp_pos v), ofReal_exp_cpow, Complex.real_smul, Real.cosh_eq,
    ← Real.exp_neg]
  push_cast
  rw [show -(2 * (a : ℂ) * ((Complex.exp v + Complex.exp (-v)) / 2)) =
    -((a : ℂ) * (Complex.exp v + Complex.exp (-v))) by ring]
  rw [← mul_assoc, ← Complex.exp_add, show (v : ℂ) + v * (w - 1) = v * w by ring]

/-- **The Mellin building block is `J`.** `S₀(w) = (e^{−λ/2}/2) J(λ/4, w)`. -/
theorem S0_eq_J (lam : ℝ) (w : ℂ) :
    S0 lam w = ((Real.exp (-lam / 2) / 2 : ℝ) : ℂ) * J (lam / 4) w := by
  rw [J_eq_integral_exp]
  have h := Measure.integral_comp_mul_left
    (fun v : ℝ => Complex.exp (v * w) * ((Real.exp (-(2 * (lam / 4) * Real.cosh v)) : ℝ) : ℂ)) 2
  rw [show |(2 : ℝ)⁻¹| = 2⁻¹ by norm_num] at h
  have h2 : ∫ v : ℝ, Complex.exp (v * w) * ((Real.exp (-(2 * (lam / 4) * Real.cosh v)) : ℝ) : ℂ) =
      2 * ∫ u : ℝ, Complex.exp (((2 * u : ℝ) : ℂ) * w) *
        ((Real.exp (-(2 * (lam / 4) * Real.cosh (2 * u))) : ℝ) : ℂ) := by
    rw [h, Complex.real_smul, ← mul_assoc]; push_cast; ring
  rw [h2, S0, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
  congr 1; ext u
  have hc : Real.cosh (2 * u) = 2 * Real.cosh u ^ 2 - 1 := by
    rw [Real.cosh_two_mul, Real.sinh_sq]; ring
  have hreal : Real.exp (-(2 * (lam / 4) * Real.cosh (2 * u))) =
      Real.exp (-lam * Real.cosh u ^ 2) * Real.exp (lam / 2) := by
    rw [hc, ← Real.exp_add]; ring_nf
  have hB : ((Real.exp (-lam / 2) : ℝ) : ℂ) * ((Real.exp (lam / 2) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, show -lam / 2 + lam / 2 = 0 by ring, Real.exp_zero,
      Complex.ofReal_one]
  rw [hreal, show ((2 * u : ℝ) : ℂ) * w = 2 * w * u by push_cast; ring]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
  linear_combination (-(((Real.exp (-lam * Real.cosh u ^ 2) : ℝ) : ℂ) *
    Complex.exp (2 * w * u))) * hB

/-! ## Integrability and the expansion of the kernel -/

theorem sq_le_sinh_sq (u : ℝ) : u ^ 2 ≤ Real.sinh u ^ 2 := by
  rcases le_total 0 u with hu | hu
  · have h := Real.self_le_sinh_iff.mpr hu
    exact pow_le_pow_left₀ hu h 2
  · have h := Real.sinh_le_self_iff.mpr hu
    nlinarith

theorem integrable_S0 {lam : ℝ} (hlam : 0 < lam) (b : ℂ) :
    Integrable (fun u : ℝ => ((Real.exp (-lam * Real.cosh u ^ 2) : ℝ) : ℂ) * Complex.exp (b * u)) := by
  have hg : Integrable (fun u : ℝ => Real.exp (b.re ^ 2 / (2 * lam)) * Real.exp (-(lam / 2) * u ^ 2)) :=
    (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  refine hg.mono' (by fun_prop : Continuous fun u : ℝ =>
    ((Real.exp (-lam * Real.cosh u ^ 2) : ℝ) : ℂ) * Complex.exp (b * u)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Complex.norm_exp,
    ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hre : (b * u).re = b.re * u := by simp
  rw [hre]
  have hcosh : 1 + u ^ 2 ≤ Real.cosh u ^ 2 := by
    rw [Real.cosh_sq]; linarith [sq_le_sinh_sq u]
  have key : b.re * u ≤ b.re ^ 2 / (2 * lam) + lam / 2 * u ^ 2 := by
    have h := sq_nonneg (lam * u - b.re)
    rw [div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hcosh hlam.le]

/-- `1 + c cosh u = (e^u/2)(c + 2e^{−u} + c e^{−2u})`, multiplied out. -/
theorem prod_eq_Q (c : ℕ → ℝ) (m : ℕ) (u : ℝ) :
    ∏ ν ∈ range m, (1 + c ν * Real.cosh u) = (Real.exp u / 2) ^ m * (Q c m).eval (Real.exp (-u)) := by
  have hpow : (Real.exp u / 2) ^ m = ∏ _ν ∈ range m, (Real.exp u / 2) := by
    rw [prod_const, card_range]
  rw [eval_Q, hpow, ← prod_mul_distrib]
  refine prod_congr rfl (fun ν _ => ?_)
  have h1 : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  rw [Real.cosh_eq]
  linear_combination (-(c ν * Real.exp (-u)) / 2 - 1) * h1

/-- The kernel as a finite exponential sum: `f(cosh u) = Σ_k A 2^{−m} q_k e^{(m−k)u}`. -/
theorem eval_cosh_eq_sum {A : ℝ} (c : ℕ → ℝ) (m : ℕ) (u : ℝ) :
    (C A * budgetPolynomial c (range m)).eval (Real.cosh u) =
      ∑ k ∈ range (2 * m + 1), A / 2 ^ m * (Q c m).coeff k * Real.exp (((m : ℝ) - k) * u) := by
  rw [eval_mul, eval_C, budgetPolynomial_eval, prod_eq_Q,
    eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_Q_le c m)), mul_sum, mul_sum]
  refine sum_congr rfl (fun k _ => ?_)
  rw [div_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, show (k : ℝ) * -u = -(k * u) by ring]
  rw [show ((m : ℝ) - k) * u = m * u + -(k * u) by ring, Real.exp_add]
  ring

/-- **The Mellin side of the budget transform.** `∫ K_f(u) e^{2su} du` is a finite sum of `S₀`. -/
theorem integral_kernel_exp {lam : ℝ} (hlam : 0 < lam) {A : ℝ} (c : ℕ → ℝ) (m : ℕ) (s : ℂ) :
    ∫ u : ℝ, (kernel lam (C A * budgetPolynomial c (range m)) u : ℂ) * Complex.exp (2 * s * u) =
      ∑ k ∈ range (2 * m + 1), ((A / 2 ^ m * (Q c m).coeff k : ℝ) : ℂ) *
        S0 lam (s + ((m : ℂ) - k) / 2) := by
  have hpt : ∀ u : ℝ, (kernel lam (C A * budgetPolynomial c (range m)) u : ℂ) *
      Complex.exp (2 * s * u) = ∑ k ∈ range (2 * m + 1), ((A / 2 ^ m * (Q c m).coeff k : ℝ) : ℂ) *
        (((Real.exp (-lam * Real.cosh u ^ 2) : ℝ) : ℂ) *
          Complex.exp (2 * (s + ((m : ℂ) - k) / 2) * u)) := by
    intro u
    rw [kernel, eval_cosh_eq_sum, mul_sum, Complex.ofReal_sum, sum_mul]
    refine sum_congr rfl (fun k _ => ?_)
    rw [show 2 * (s + ((m : ℂ) - k) / 2) * u = 2 * s * u + (((m : ℝ) - k) * u : ℝ) by push_cast; ring,
      Complex.exp_add, ← Complex.ofReal_exp]
    push_cast; ring
  simp_rw [hpt]
  rw [integral_finset_sum _ (fun k _ => (integrable_S0 hlam _).const_mul _)]
  refine sum_congr rfl (fun k _ => ?_)
  rw [MeasureTheory.integral_const_mul, S0]

/-- **Evenness.** `B_f(−2is) = ∫ K_f(u) e^{2su} du`. -/
theorem B_neg_two_I_mul {lam : ℝ} (hlam : 0 < lam) {A : ℝ} (c : ℕ → ℝ) (m : ℕ) (s : ℂ) :
    B lam (C A * budgetPolynomial c (range m)) (-2 * Complex.I * s) =
      ∫ u : ℝ, (kernel lam (C A * budgetPolynomial c (range m)) u : ℂ) * Complex.exp (2 * s * u) := by
  set f := C A * budgetPolynomial c (range m) with hf
  set g : ℝ → ℂ := fun u => (kernel lam f u : ℂ) * Complex.exp (2 * s * u) with hg
  have hgi : Integrable g := by
    have h := integral_kernel_exp hlam (A := A) c m s
    have hpt : g = fun u => ∑ k ∈ range (2 * m + 1), ((A / 2 ^ m * (Q c m).coeff k : ℝ) : ℂ) *
        (((Real.exp (-lam * Real.cosh u ^ 2) : ℝ) : ℂ) *
          Complex.exp (2 * (s + ((m : ℂ) - k) / 2) * u)) := by
      funext u
      simp only [hg, hf, kernel, eval_cosh_eq_sum, mul_sum, Complex.ofReal_sum, sum_mul]
      refine sum_congr rfl (fun k _ => ?_)
      rw [show 2 * (s + ((m : ℂ) - k) / 2) * u = 2 * s * u + (((m : ℝ) - k) * u : ℝ) by
        push_cast; ring, Complex.exp_add, ← Complex.ofReal_exp]
      push_cast; ring
    rw [hpt]
    exact integrable_finset_sum _ (fun k _ => (integrable_S0 hlam _).const_mul _)
  have hneg : ∀ u : ℝ, (kernel lam f u : ℂ) * Complex.exp (-(2 * s * u)) = g (-u) := by
    intro u
    simp only [hg, kernel, Real.cosh_neg]
    push_cast; ring_nf
  have hcos : ∀ u : ℝ, (kernel lam f u : ℂ) * Complex.cos (-2 * Complex.I * s * u) =
      (g u + g (-u)) / 2 := by
    intro u
    rw [show -2 * Complex.I * s * u = (-(2 * s * u)) * Complex.I by ring, Complex.cos_mul_I,
      Complex.cosh_neg, Complex.cosh, ← hneg u]
    simp only [hg]; ring
  rw [B_apply]
  simp_rw [hcos]
  rw [integral_div, integral_add hgi (hgi.comp_neg), integral_neg_eq_self]
  ring

/-- **The budget transform as a finite sum of Bessel-type integrals.**
`B_f(−2is) = (A e^{−λ/2}/2^{m+1}) Σ_{k≤2m} q_k J(λ/4, s + m/2 − k/2)` for `f = A ∏_{ν<m}(1 + c_ν X)`. -/
theorem B_eq_sum_J {lam : ℝ} (hlam : 0 < lam) {A : ℝ} (c : ℕ → ℝ) (m : ℕ) (s : ℂ) :
    B lam (C A * budgetPolynomial c (range m)) (-2 * Complex.I * s) =
      ((A / 2 ^ m * (Real.exp (-lam / 2) / 2) : ℝ) : ℂ) *
        ∑ k ∈ range (2 * m + 1), ((Q c m).coeff k : ℂ) * J (lam / 4) (s + (m : ℂ) / 2 - k / 2) := by
  rw [B_neg_two_I_mul hlam, integral_kernel_exp hlam, mul_sum]
  refine sum_congr rfl (fun k _ => ?_)
  rw [S0_eq_J, show s + ((m : ℂ) - k) / 2 = s + (m : ℂ) / 2 - k / 2 by ring]
  push_cast; ring

end

end RHClose.BudgetMellin
