import RHClose.CanonicalWickTrace
import RHClose.GoldenHorizonCovarianceQuadrature

/-!
# WickCovariance -- covariance as partition-function curvature

For a finite weighted spectrum `(w_i, f_i)`, let

`Z(z) = sum_i w_i exp (z f_i)`.

The exact covariance numerator is

`Z(0) Z''(0) - Z'(0)^2`.

This file proves that identity and specializes it to the existing compact
horizon shells.  Together with `CanonicalWickTrace`, it puts the two sides of
the remaining RHClose trace/covariance comparison into the same complex-time
language: zeroth mass, first Ward moment, and second trace moment.

No arithmetic identification between the Brandt and shell partition functions
is asserted here.
-/

namespace RHClose.WickCovariance

open Complex
open scoped BigOperators
open RHClose.GoldenHorizonCovarianceQuadrature

noncomputable section

variable {ι : Type*}

/-- A finite weighted complex-time partition function. -/
def finiteWickPartition (s : Finset ι) (w f : ι → ℝ) (z : ℂ) : ℂ :=
  ∑ i ∈ s, (w i : ℂ) * Complex.exp (z * f i)

/-- Its first spectral moment. -/
def finiteWickPartitionFirst (s : Finset ι) (w f : ι → ℝ) (z : ℂ) : ℂ :=
  ∑ i ∈ s, (w i * f i : ℝ) * Complex.exp (z * f i)

/-- Its second spectral moment. -/
def finiteWickPartitionSecond (s : Finset ι) (w f : ι → ℝ) (z : ℂ) : ℂ :=
  ∑ i ∈ s, (w i * f i ^ 2 : ℝ) * Complex.exp (z * f i)

/-- The first derivative of the finite partition function is its first
exponentially weighted moment. -/
theorem hasDerivAt_finiteWickPartition
    (s : Finset ι) (w f : ι → ℝ) (z : ℂ) :
    HasDerivAt (finiteWickPartition s w f)
      (finiteWickPartitionFirst s w f z) z := by
  unfold finiteWickPartition finiteWickPartitionFirst
  apply HasDerivAt.fun_sum
  intro i hi
  have hlin : HasDerivAt (fun u : ℂ => u * (f i : ℂ)) (f i : ℂ) z :=
    hasDerivAt_mul_const (x := z) (f i : ℂ)
  have hexp := (Complex.hasDerivAt_exp (z * (f i : ℂ))).comp z hlin
  have hmul := hexp.const_mul (w i : ℂ)
  convert hmul using 1 <;> norm_num <;> ring

/-- Differentiating once more produces the second moment. -/
theorem hasDerivAt_finiteWickPartitionFirst
    (s : Finset ι) (w f : ι → ℝ) (z : ℂ) :
    HasDerivAt (finiteWickPartitionFirst s w f)
      (finiteWickPartitionSecond s w f z) z := by
  unfold finiteWickPartitionFirst finiteWickPartitionSecond
  apply HasDerivAt.fun_sum
  intro i hi
  have hlin : HasDerivAt (fun u : ℂ => u * (f i : ℂ)) (f i : ℂ) z :=
    hasDerivAt_mul_const (x := z) (f i : ℂ)
  have hexp := (Complex.hasDerivAt_exp (z * (f i : ℂ))).comp z hlin
  have hmul := hexp.const_mul ((w i * f i : ℝ) : ℂ)
  convert hmul using 1 <;> norm_num <;> ring

/-- **Finite Wick covariance identity.**  The curvature numerator of the
partition function at zero is the complete ordered-pair squared difference.
The identity is algebraic and needs no positivity or normalization assumption. -/
theorem wickCurvature_zero_eq_half_weightedPairSq
    (s : Finset ι) (w f : ι → ℝ) :
    finiteWickPartition s w f 0 * finiteWickPartitionSecond s w f 0 -
        finiteWickPartitionFirst s w f 0 ^ 2 =
      ((1 / 2 : ℝ) * ∑ i ∈ s, ∑ j ∈ s,
        w i * w j * (f i - f j) ^ 2 : ℝ) := by
  rw [half_weightedPairSq_eq_moments]
  unfold finiteWickPartition finiteWickPartitionFirst finiteWickPartitionSecond
  push_cast
  simp only [zero_mul, Complex.exp_zero, mul_one]
  ring

/-- The existing finite horizon covariance is literally the Wick curvature
numerator of its von-Mangoldt-weighted shell partition function. -/
theorem compactHorizonPairCovariance_eq_wickCurvature
    (R : ℝ) (P : ℕ) (rho f : ℝ → ℝ) :
    (compactHorizonPairCovariance R P rho f : ℂ) =
      finiteWickPartition (compactHorizonShells R P)
          (fun n => compactHorizonMass P n rho)
          (fun n => f (RHClose.GoldenHorizonRelativeKernel.horizonDistance P n)) 0 *
        finiteWickPartitionSecond (compactHorizonShells R P)
          (fun n => compactHorizonMass P n rho)
          (fun n => f (RHClose.GoldenHorizonRelativeKernel.horizonDistance P n)) 0 -
      finiteWickPartitionFirst (compactHorizonShells R P)
          (fun n => compactHorizonMass P n rho)
          (fun n => f (RHClose.GoldenHorizonRelativeKernel.horizonDistance P n)) 0 ^ 2 := by
  symm
  exact wickCurvature_zero_eq_half_weightedPairSq
    (compactHorizonShells R P)
    (fun n => compactHorizonMass P n rho)
    (fun n => f (RHClose.GoldenHorizonRelativeKernel.horizonDistance P n))

/-! ## Endpoint-involution evenization -/

/-- The endpoint-reversal-even partition function.  Pairing `(i,j)` with
`(j,i)` produces the hyperbolic cosine of their spectral difference. -/
def finitePairEvenWickPartition (s : Finset ι) (w f : ι → ℝ) (z : ℂ) : ℂ :=
  1 + (1 / 2 : ℂ) * ∑ i ∈ s, ∑ j ∈ s,
    (w i : ℂ) * (w j : ℂ) *
      (Complex.cosh (z * ((f i : ℂ) - (f j : ℂ))) - 1)

/-- The first complex-time derivative of the even pair partition. -/
def finitePairEvenWickPartitionFirst
  (s : Finset ι) (w f : ι → ℝ) (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * ∑ i ∈ s, ∑ j ∈ s,
    (w i : ℂ) * (w j : ℂ) *
      (Complex.sinh (z * ((f i : ℂ) - (f j : ℂ))) *
        ((f i : ℂ) - (f j : ℂ)))

/-- The second complex-time derivative of the even pair partition. -/
def finitePairEvenWickPartitionSecond
  (s : Finset ι) (w f : ι → ℝ) (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * ∑ i ∈ s, ∑ j ∈ s,
    (w i : ℂ) * (w j : ℂ) *
      (Complex.cosh (z * ((f i : ℂ) - (f j : ℂ))) *
        ((f i : ℂ) - (f j : ℂ)) * ((f i : ℂ) - (f j : ℂ)))

/-- The endpoint-even partition is normalized at the Wick point. -/
@[simp]
theorem finitePairEvenWickPartition_zero (s : Finset ι) (w f : ι → ℝ) :
    finitePairEvenWickPartition s w f 0 = 1 := by
  simp [finitePairEvenWickPartition]

/-- Differentiating the endpoint-even partition gives its odd first moment. -/
theorem hasDerivAt_finitePairEvenWickPartition
    (s : Finset ι) (w f : ι → ℝ) (z : ℂ) :
    HasDerivAt (finitePairEvenWickPartition s w f)
      (finitePairEvenWickPartitionFirst s w f z) z := by
  have hsum : HasDerivAt
      (fun u : ℂ => ∑ i ∈ s, ∑ j ∈ s,
        (w i * w j : ℂ) * (Complex.cosh (u * (f i - f j)) - 1))
      (∑ i ∈ s, ∑ j ∈ s,
        (w i * w j : ℂ) *
          (Complex.sinh (z * (f i - f j)) * (f i - f j))) z := by
    apply HasDerivAt.fun_sum
    intro i hi
    apply HasDerivAt.fun_sum
    intro j hj
    have hlin : HasDerivAt (fun u : ℂ => u * (f i - f j : ℂ))
        (f i - f j : ℂ) z := hasDerivAt_mul_const (x := z) (f i - f j : ℂ)
    have hcosh := (Complex.hasDerivAt_cosh (z * (f i - f j : ℂ))).comp z hlin
    have hterm := (hcosh.sub_const 1).const_mul (w i * w j : ℂ)
    simpa only [Function.comp_apply] using hterm
  have htotal := (hasDerivAt_const (x := z) (c := (1 : ℂ))).add
    (hsum.const_mul (1 / 2 : ℂ))
  convert htotal using 1
  simp [finitePairEvenWickPartitionFirst]

/-- The first derivative is flat at the Wick point, forced by endpoint
reversal rather than imposed as an extra centering assumption. -/
theorem finitePairEvenWickPartition_flat
    (s : Finset ι) (w f : ι → ℝ) :
    HasDerivAt (finitePairEvenWickPartition s w f) 0 0 := by
  simpa [finitePairEvenWickPartitionFirst] using
    hasDerivAt_finitePairEvenWickPartition s w f 0

/-- The derivative of the odd first moment is the even second moment. -/
theorem hasDerivAt_finitePairEvenWickPartitionFirst
    (s : Finset ι) (w f : ι → ℝ) (z : ℂ) :
    HasDerivAt (finitePairEvenWickPartitionFirst s w f)
      (finitePairEvenWickPartitionSecond s w f z) z := by
  have hsum : HasDerivAt
      (fun u : ℂ => ∑ i ∈ s, ∑ j ∈ s,
        (w i * w j : ℂ) *
          (Complex.sinh (u * (f i - f j)) * (f i - f j)))
      (∑ i ∈ s, ∑ j ∈ s,
        (w i * w j : ℂ) *
          (Complex.cosh (z * (f i - f j)) *
            (f i - f j) * (f i - f j))) z := by
    apply HasDerivAt.fun_sum
    intro i hi
    apply HasDerivAt.fun_sum
    intro j hj
    have hlin : HasDerivAt (fun u : ℂ => u * (f i - f j : ℂ))
        (f i - f j : ℂ) z := hasDerivAt_mul_const (x := z) (f i - f j : ℂ)
    have hsinh := (Complex.hasDerivAt_sinh (z * (f i - f j : ℂ))).comp z hlin
    have hright := hsinh.mul_const (f i - f j : ℂ)
    have hterm := hright.const_mul (w i * w j : ℂ)
    simpa only [Function.comp_apply] using hterm
  convert hsum.const_mul (1 / 2 : ℂ) using 1

/-- **Involution-flat Wick curvature.**  The second derivative at zero is
exactly the complete weighted pair covariance. -/
theorem finitePairEvenWickPartition_curvature
    (s : Finset ι) (w f : ι → ℝ) :
    HasDerivAt (finitePairEvenWickPartitionFirst s w f)
      ((1 / 2 : ℝ) * ∑ i ∈ s, ∑ j ∈ s,
        w i * w j * (f i - f j) ^ 2 : ℝ) 0 := by
  have h := hasDerivAt_finitePairEvenWickPartitionFirst s w f 0
  convert h using 1
  push_cast
  simp [finitePairEvenWickPartitionSecond, pow_two]

/-- Direct horizon specialization: the involution-even shell partition has the
existing compact horizon covariance as its curvature at zero. -/
theorem compactHorizonPairEvenWick_curvature
    (R : ℝ) (P : ℕ) (rho f : ℝ → ℝ) :
    HasDerivAt
      (finitePairEvenWickPartitionFirst (compactHorizonShells R P)
        (fun n => compactHorizonMass P n rho)
        (fun n => f (RHClose.GoldenHorizonRelativeKernel.horizonDistance P n)))
      (compactHorizonPairCovariance R P rho f : ℂ) 0 := by
  simpa [compactHorizonPairCovariance] using
    finitePairEvenWickPartition_curvature
      (compactHorizonShells R P)
      (fun n => compactHorizonMass P n rho)
      (fun n => f (RHClose.GoldenHorizonRelativeKernel.horizonDistance P n))

#print axioms hasDerivAt_finiteWickPartition
#print axioms hasDerivAt_finiteWickPartitionFirst
#print axioms wickCurvature_zero_eq_half_weightedPairSq
#print axioms compactHorizonPairCovariance_eq_wickCurvature
#print axioms finitePairEvenWickPartition_zero
#print axioms finitePairEvenWickPartition_flat
#print axioms finitePairEvenWickPartition_curvature
#print axioms compactHorizonPairEvenWick_curvature

end

end RHClose.WickCovariance
