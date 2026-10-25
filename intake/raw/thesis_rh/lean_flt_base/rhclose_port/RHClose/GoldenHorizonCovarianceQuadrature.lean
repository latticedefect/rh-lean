import RHClose.GoldenHorizonVarianceQuadrature

/-!
# GoldenHorizonCovarianceQuadrature -- two-endpoint covariance from three radial moments

The complete squared endpoint wave looks two-dimensional, but its full
ordered-pair sum is determined by three one-dimensional moments.  This file
makes that reduction exact for the existing horizon weights `Lambda(n)/n`.

For finite masses `w_n`,

`(1/2) * sum_n sum_m w_n w_m (f_n - f_m)^2`

is exactly

`(sum_n w_n f_n^2) (sum_n w_n) - (sum_n w_n f_n)^2`.

Consequently the existing compact horizon-to-Lebesgue quadrature, applied to
`rho`, `rho*f`, and `rho*f^2`, already gives a compact two-endpoint covariance
limit.  What remains outside this module is the arithmetic/operator statement
identifying the coherent Brandt trace square with this finite pair sum, and the
subsequent removal of the compact cutoff.
-/

namespace RHClose.GoldenHorizonCovarianceQuadrature

open MeasureTheory Filter
open scoped ArithmeticFunction BigOperators
open RHClose.GoldenHorizonRelativeKernel
open RHClose.GoldenHorizonVarianceQuadrature

noncomputable section

/-- The compact horizon shell used by the existing radial quadrature. -/
def compactHorizonShells (R : ℝ) (P : ℕ) : Finset ℕ :=
  Finset.Ioc ⌊Real.exp (Real.log (P : ℝ) - R)⌋₊
    ⌊Real.exp (Real.log (P : ℝ) + R)⌋₊

/-- The finite mass at one shell after inserting an endpoint density `rho`. -/
def compactHorizonMass (P n : ℕ) (rho : ℝ → ℝ) : ℝ :=
  (ArithmeticFunction.vonMangoldt n / (n : ℝ)) *
    rho (horizonDistance P n)

/-- The full ordered-pair covariance, with `1/2` removing the two orientations. -/
def compactHorizonPairCovariance (R : ℝ) (P : ℕ)
    (rho f : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    ∑ n ∈ compactHorizonShells R P,
      ∑ m ∈ compactHorizonShells R P,
        compactHorizonMass P n rho * compactHorizonMass P m rho *
          (f (horizonDistance P n) - f (horizonDistance P m)) ^ 2

/-- The compact continuum covariance written in its three-moment form. -/
def compactLebesgueCovariance (R : ℝ) (rho f : ℝ → ℝ) : ℝ :=
  (∫ u in Set.Ioc (-R) R, rho u * f u ^ 2) *
      (∫ u in Set.Ioc (-R) R, rho u) -
    (∫ u in Set.Ioc (-R) R, rho u * f u) ^ 2

/-- Finite weighted pair variance is exactly the determinant of the first
three moment sums.  No positivity or normalization assumption is needed. -/
theorem half_weightedPairSq_eq_moments {ι : Type*}
    (s : Finset ι) (w f : ι → ℝ) :
    (1 / 2 : ℝ) * ∑ i ∈ s, ∑ j ∈ s,
        w i * w j * (f i - f j) ^ 2 =
      (∑ i ∈ s, w i * f i ^ 2) * (∑ i ∈ s, w i) -
        (∑ i ∈ s, w i * f i) ^ 2 := by
  have hleft :
      (∑ i ∈ s, ∑ j ∈ s, w i * w j * f i ^ 2) =
        (∑ i ∈ s, w i * f i ^ 2) * (∑ j ∈ s, w j) := by
    calc
      (∑ i ∈ s, ∑ j ∈ s, w i * w j * f i ^ 2) =
          ∑ i ∈ s, (w i * f i ^ 2) * (∑ j ∈ s, w j) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            ring
      _ = (∑ i ∈ s, w i * f i ^ 2) * (∑ j ∈ s, w j) := by
            rw [Finset.sum_mul]
  have hright :
      (∑ i ∈ s, ∑ j ∈ s, w i * w j * f j ^ 2) =
        (∑ i ∈ s, w i) * (∑ j ∈ s, w j * f j ^ 2) := by
    calc
      (∑ i ∈ s, ∑ j ∈ s, w i * w j * f j ^ 2) =
          ∑ i ∈ s, w i * (∑ j ∈ s, w j * f j ^ 2) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            ring
      _ = (∑ i ∈ s, w i) * (∑ j ∈ s, w j * f j ^ 2) := by
            rw [Finset.sum_mul]
  have hcross :
      (∑ i ∈ s, ∑ j ∈ s, (w i * f i) * (w j * f j)) =
        (∑ i ∈ s, w i * f i) ^ 2 := by
    calc
      (∑ i ∈ s, ∑ j ∈ s, (w i * f i) * (w j * f j)) =
          ∑ i ∈ s, (w i * f i) * (∑ j ∈ s, w j * f j) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.mul_sum]
      _ = (∑ i ∈ s, w i * f i) * (∑ j ∈ s, w j * f j) := by
            rw [Finset.sum_mul]
      _ = (∑ i ∈ s, w i * f i) ^ 2 := by ring
  have htwocross :
      (∑ i ∈ s, ∑ j ∈ s, 2 * ((w i * f i) * (w j * f j))) =
        2 * (∑ i ∈ s, w i * f i) ^ 2 := by
    calc
      (∑ i ∈ s, ∑ j ∈ s, 2 * ((w i * f i) * (w j * f j))) =
          ∑ i ∈ s, 2 * (∑ j ∈ s, (w i * f i) * (w j * f j)) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.mul_sum]
      _ = 2 * (∑ i ∈ s, ∑ j ∈ s,
          (w i * f i) * (w j * f j)) := by
            rw [Finset.mul_sum]
      _ = 2 * (∑ i ∈ s, w i * f i) ^ 2 := by rw [hcross]
  have hexpand : ∀ i j,
      w i * w j * (f i - f j) ^ 2 =
        w i * w j * f i ^ 2 -
          2 * ((w i * f i) * (w j * f j)) +
            w i * w j * f j ^ 2 := by
    intro i j
    ring
  simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hleft, hright, htwocross]
  ring

/-- The finite double-shell sum is already the determinant of the three
existing one-dimensional horizon sums. -/
theorem compactHorizonPairCovariance_eq_moments (R : ℝ) (P : ℕ)
    (rho f : ℝ → ℝ) :
    compactHorizonPairCovariance R P rho f =
      compactHorizonLebesgueSum R P (fun u => rho u * f u ^ 2) *
          compactHorizonLebesgueSum R P rho -
        compactHorizonLebesgueSum R P (fun u => rho u * f u) ^ 2 := by
  have h0 :
      (∑ n ∈ compactHorizonShells R P, compactHorizonMass P n rho) =
        compactHorizonLebesgueSum R P rho := by
    rfl
  have h1 :
      (∑ n ∈ compactHorizonShells R P,
          compactHorizonMass P n rho * f (horizonDistance P n)) =
        compactHorizonLebesgueSum R P (fun u => rho u * f u) := by
    simp only [compactHorizonLebesgueSum, compactHorizonShells,
      compactHorizonMass, horizonLebesgueTerm]
    apply Finset.sum_congr rfl
    intro n _
    ring
  have h2 :
      (∑ n ∈ compactHorizonShells R P,
          compactHorizonMass P n rho * f (horizonDistance P n) ^ 2) =
        compactHorizonLebesgueSum R P (fun u => rho u * f u ^ 2) := by
    simp only [compactHorizonLebesgueSum, compactHorizonShells,
      compactHorizonMass, horizonLebesgueTerm]
    apply Finset.sum_congr rfl
    intro n _
    ring
  rw [compactHorizonPairCovariance, half_weightedPairSq_eq_moments,
    h0, h1, h2]

/-- The regularity package needed to apply the existing compact radial
quadrature to one moment profile. -/
structure CompactHorizonProfile (R : ℝ) (F : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ 1 (horizonLebesgueProfile F)
  support : Function.support (horizonLebesgueProfile F) ⊆ Set.Icc (-R) R
  left_zero : horizonLebesgueProfile F (-R) = 0
  right_zero : horizonLebesgueProfile F R = 0

/-- Three radial quadratures therefore supply the compact two-endpoint
covariance limit. -/
theorem compactHorizonPairCovariance_tendsto_of_natCofinal
    {ι : Type*} {l : Filter ι} {P : ι → ℕ}
    (hlevels : Tendsto P l atTop)
    {R : ℝ} (hR : 0 ≤ R) (rho f : ℝ → ℝ)
    (h0 : CompactHorizonProfile R rho)
    (h1 : CompactHorizonProfile R (fun u => rho u * f u))
    (h2 : CompactHorizonProfile R (fun u => rho u * f u ^ 2)) :
    Tendsto (fun i => compactHorizonPairCovariance R (P i) rho f) l
      (nhds (compactLebesgueCovariance R rho f)) := by
  have ht0 := compactHorizonLebesgueSum_tendsto_of_natCofinal
    hlevels hR rho h0.contDiff h0.support h0.left_zero h0.right_zero
  have ht1 := compactHorizonLebesgueSum_tendsto_of_natCofinal
    hlevels hR (fun u => rho u * f u)
      h1.contDiff h1.support h1.left_zero h1.right_zero
  have ht2 := compactHorizonLebesgueSum_tendsto_of_natCofinal
    hlevels hR (fun u => rho u * f u ^ 2)
      h2.contDiff h2.support h2.left_zero h2.right_zero
  have hmoments := (ht2.mul ht0).sub (ht1.mul ht1)
  rw [show (fun i => compactHorizonPairCovariance R (P i) rho f) =
      fun i =>
        compactHorizonLebesgueSum R (P i) (fun u => rho u * f u ^ 2) *
            compactHorizonLebesgueSum R (P i) rho -
          compactHorizonLebesgueSum R (P i) (fun u => rho u * f u) ^ 2 by
    funext i
    rw [compactHorizonPairCovariance_eq_moments]]
  simpa only [compactLebesgueCovariance, pow_two] using hmoments

#print axioms half_weightedPairSq_eq_moments
#print axioms compactHorizonPairCovariance_eq_moments
#print axioms compactHorizonPairCovariance_tendsto_of_natCofinal

end

end RHClose.GoldenHorizonCovarianceQuadrature
