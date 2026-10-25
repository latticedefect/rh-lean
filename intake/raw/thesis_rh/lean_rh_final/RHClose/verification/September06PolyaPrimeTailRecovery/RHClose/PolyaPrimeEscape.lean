import RiemannHypothesis.PolyaKernelSchwartz
import RHClose.PhiPositivity
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Escape of fixed finite Pólya prime jump rates

For a fixed natural number `n`, this file packages the actual prime coefficient
`Λ(n) / √n` and the two translations occurring in the Pólya jump kernel.  The
resulting rate tends to zero when the base point tends to `+∞`.  The same is
true for a sum over any fixed finite set of indices.

The decay proof stands on
`RiemannHypothesis.PolyaKernelSchwartz.polya_decay_right` and Mathlib's
`tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero`: after the substitution
`t = exp (2w)`, the envelope is `t^(9/4) exp (-πt)`.  Corpus searches under
`Pólya kernel decay`, `prime jump rate`, `finite prime escape`, and
`cosh denominator` found the envelope and exponential-comparison ingredients,
but no existing theorem for this rate.

These fixed finite-rate limits do not say that the full truncated energy gap
vanishes.  The archimedean singular integral, normalization of escaping bumps,
and uniform control as the prime set grows are separate problems.
-/

namespace RHClose.PolyaPrimeEscape

open Filter
open scoped ArithmeticFunction Topology BigOperators
open RiemannHypothesis.PolyaKernel

/-- The contribution of one fixed prime-power index to the pointwise jump rate
at base point `w`. -/
noncomputable def primeEscapeRate (n : ℕ) (w : ℝ) : ℝ :=
  (Λ n / Real.sqrt (n : ℝ)) *
    (Phi (w - Real.log (n : ℝ)) + Phi (w + Real.log (n : ℝ))) /
      (4 * Real.cosh (w / 2))

/-- The rate from an arbitrary fixed finite collection of natural-number
indices. -/
noncomputable def finitePrimeEscapeRate (s : Finset ℕ) (w : ℝ) : ℝ :=
  ∑ n ∈ s, primeEscapeRate n w

/-- The explicit right-hand Pólya envelope tends to zero. -/
theorem polyaEnvelope_tendsto_zero :
    Tendsto
      (fun w : ℝ => Real.exp (9 * w / 2) *
        Real.exp (-Real.pi * Real.exp (2 * w)))
      atTop (𝓝 0) := by
  have ht : Tendsto (fun w : ℝ => Real.exp (2 * w)) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hbase :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
      (9 / 4 : ℝ) Real.pi Real.pi_pos).comp ht
  refine hbase.congr' ?_
  filter_upwards with w
  simp only [Function.comp_apply]
  rw [← Real.exp_mul]
  congr 2
  ring

/-- Pólya's kernel tends to zero on the right. -/
theorem phi_tendsto_zero_atTop : Tendsto Phi atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := polya_decay_right
  have hmajor : Tendsto
      (fun w : ℝ => C * (Real.exp (9 * w / 2) *
        Real.exp (-Real.pi * Real.exp (2 * w)))) atTop (𝓝 0) := by
    simpa using polyaEnvelope_tendsto_zero.const_mul C
  apply (tendsto_zero_iff_abs_tendsto_zero Phi).2
  refine squeeze_zero' (Eventually.of_forall fun w => abs_nonneg (Phi w)) ?_
    hmajor
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with w hw
  exact hC w hw

private theorem phi_sub_const_tendsto_zero (a : ℝ) :
    Tendsto (fun w : ℝ => Phi (w - a)) atTop (𝓝 0) := by
  apply phi_tendsto_zero_atTop.comp
  simpa only [sub_eq_add_neg] using
    tendsto_atTop_add_const_right atTop (-a) tendsto_id

private theorem phi_add_const_tendsto_zero (a : ℝ) :
    Tendsto (fun w : ℝ => Phi (w + a)) atTop (𝓝 0) := by
  exact phi_tendsto_zero_atTop.comp
    (tendsto_atTop_add_const_right atTop a tendsto_id)

/-- The positive denominator in the escape rate diverges at `+∞`. -/
theorem four_mul_cosh_half_tendsto_atTop :
    Tendsto (fun w : ℝ => 4 * Real.cosh (w / 2)) atTop atTop := by
  have hhalf : Tendsto (fun w : ℝ => w / 2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)
  have hexp : Tendsto (fun w : ℝ => Real.exp (w / 2)) atTop atTop :=
    Real.tendsto_exp_atTop.comp hhalf
  have hlower : Tendsto (fun w : ℝ => 2 * Real.exp (w / 2)) atTop atTop :=
    hexp.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  refine tendsto_atTop_mono' atTop ?_ hlower
  filter_upwards with w
  rw [Real.cosh_eq]
  nlinarith [Real.exp_pos (-(w / 2))]

/-- Every individual fixed prime jump rate is nonnegative. -/
theorem primeEscapeRate_nonneg (n : ℕ) (w : ℝ) :
    0 ≤ primeEscapeRate n w := by
  unfold primeEscapeRate
  apply div_nonneg
  · exact mul_nonneg
      (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _))
      (add_nonneg (RHClose.PhiPositivity.phiNonneg_holds _)
        (RHClose.PhiPositivity.phiNonneg_holds _))
  · exact mul_nonneg (by norm_num) (Real.cosh_pos _).le

/-- The rate of each fixed prime-power index vanishes when the base point
escapes to `+∞`. -/
theorem primeEscapeRate_tendsto_zero (n : ℕ) :
    Tendsto (primeEscapeRate n) atTop (𝓝 0) := by
  have hnum : Tendsto
      (fun w : ℝ => (Λ n / Real.sqrt (n : ℝ)) *
        (Phi (w - Real.log (n : ℝ)) + Phi (w + Real.log (n : ℝ))))
      atTop (𝓝 0) := by
    simpa using
      ((phi_sub_const_tendsto_zero (Real.log (n : ℝ))).add
        (phi_add_const_tendsto_zero (Real.log (n : ℝ)))).const_mul
          (Λ n / Real.sqrt (n : ℝ))
  simpa only [primeEscapeRate] using
    hnum.div_atTop four_mul_cosh_half_tendsto_atTop

/-- A finite prime escape rate is nonnegative. -/
theorem finitePrimeEscapeRate_nonneg (s : Finset ℕ) (w : ℝ) :
    0 ≤ finitePrimeEscapeRate s w := by
  unfold finitePrimeEscapeRate
  exact Finset.sum_nonneg fun n _ => primeEscapeRate_nonneg n w

/-- Every fixed finite collection of prime jump rates vanishes at `+∞`. -/
theorem finitePrimeEscapeRate_tendsto_zero (s : Finset ℕ) :
    Tendsto (finitePrimeEscapeRate s) atTop (𝓝 0) := by
  unfold finitePrimeEscapeRate
  simpa only [Finset.sum_const_zero] using
    tendsto_finset_sum s fun n _ => primeEscapeRate_tendsto_zero n

#print axioms primeEscapeRate
#print axioms finitePrimeEscapeRate
#print axioms polyaEnvelope_tendsto_zero
#print axioms phi_tendsto_zero_atTop
#print axioms four_mul_cosh_half_tendsto_atTop
#print axioms primeEscapeRate_nonneg
#print axioms primeEscapeRate_tendsto_zero
#print axioms finitePrimeEscapeRate_nonneg
#print axioms finitePrimeEscapeRate_tendsto_zero

end RHClose.PolyaPrimeEscape
