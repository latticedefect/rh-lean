import RHClose.GoldenHorizonRelativeKernel

/-!
# GoldenHorizonVarianceQuadrature -- the horizon shells approximate Lebesgue measure

The archimedean horizon module uses the moving prime theorem with the profile
`F` and therefore produces the measure `exp (-u/2) du`.  The variance channel
needs the unweighted radial measure `du`.  Multiplying the moving profile by
`exp (u/2)` cancels that factor exactly.  At the finite endpoint `P` the same
cancellation turns the moving shell coefficient into

`vonMangoldt n / n` at `u = log (P/n)`.

This file proves that exact finite identity and the resulting compact `C^1`
quadrature, including the literal lower-shell restriction `n < P`.  It removes
the prime-number-theorem part of a future variance realization.  It does not
identify a Hecke/Heegner photon load with this shell sum, prove the untapered
two-variable Pólya covariance identity, or prove RH.
-/

namespace RHClose.GoldenHorizonVarianceQuadrature

open MeasureTheory Filter
open scoped ArithmeticFunction BigOperators
open RHClose.PolyaMovingPrime
open RHClose.GoldenHorizonRelativeKernel

noncomputable section

/-- The compensating profile which changes the moving PNT measure
`exp (-u/2) du` into Lebesgue measure `du`. -/
def horizonLebesgueProfile (F : ℝ → ℝ) (u : ℝ) : ℝ :=
  Real.exp (u / 2) * F u

/-- One unweighted horizon-shell quadrature term. -/
def horizonLebesgueTerm (P n : ℕ) (F : ℝ → ℝ) : ℝ :=
  (ArithmeticFunction.vonMangoldt n / (n : ℝ)) *
    F (horizonDistance P n)

/-- The compact moving shell sum whose limiting radial measure is `du`. -/
def compactHorizonLebesgueSum (R : ℝ) (P : ℕ) (F : ℝ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc ⌊Real.exp (Real.log (P : ℝ) - R)⌋₊
      ⌊Real.exp (Real.log (P : ℝ) + R)⌋₊,
    horizonLebesgueTerm P n F

/-- The same compact sum restricted to the literal lower shells `n < P`. -/
def compactLowerHorizonLebesgueSum (R : ℝ) (P : ℕ) (F : ℝ → ℝ) : ℝ :=
  ∑ n ∈ (Finset.Ioc ⌊Real.exp (Real.log (P : ℝ) - R)⌋₊
      ⌊Real.exp (Real.log (P : ℝ) + R)⌋₊).filter (fun n => n < P),
    horizonLebesgueTerm P n F

/-- At `w = log P`, compensating by `exp (u/2)` changes the two square-root
moving-shell factors exactly into `1/n`. -/
theorem movingShellSummand_eq_horizonLebesgueTerm
    {P n : ℕ} (hP : 0 < P) (hn : 0 < n) (F : ℝ → ℝ) :
    Real.exp (-Real.log (P : ℝ) / 2) *
        ((Real.exp (-Real.log (n : ℝ) / 2) *
            horizonLebesgueProfile F
              (Real.log (P : ℝ) - Real.log (n : ℝ))) *
          ArithmeticFunction.vonMangoldt n) =
      horizonLebesgueTerm P n F := by
  have hPR : (0 : ℝ) < P := by exact_mod_cast hP
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdist : Real.log (P : ℝ) - Real.log (n : ℝ) =
      horizonDistance P n := by
    rw [horizonDistance, Real.log_div hPR.ne' hnR.ne']
  have hscale :
      Real.exp (-Real.log (P : ℝ) / 2) *
          Real.exp (-Real.log (n : ℝ) / 2) *
          Real.exp ((Real.log (P : ℝ) - Real.log (n : ℝ)) / 2) =
        1 / (n : ℝ) := by
    rw [← Real.exp_add, ← Real.exp_add]
    have hexponent :
        -Real.log (P : ℝ) / 2 + -Real.log (n : ℝ) / 2 +
            (Real.log (P : ℝ) - Real.log (n : ℝ)) / 2 =
          -Real.log (n : ℝ) := by ring
    rw [hexponent, Real.exp_neg, Real.exp_log hnR]
    simp only [one_div]
  rw [hdist]
  unfold horizonLebesgueProfile horizonLebesgueTerm
  rw [← hdist]
  calc
    Real.exp (-Real.log (P : ℝ) / 2) *
          ((Real.exp (-Real.log (n : ℝ) / 2) *
              (Real.exp ((Real.log (P : ℝ) - Real.log (n : ℝ)) / 2) *
                F (Real.log (P : ℝ) - Real.log (n : ℝ)))) *
            ArithmeticFunction.vonMangoldt n) =
        (Real.exp (-Real.log (P : ℝ) / 2) *
          Real.exp (-Real.log (n : ℝ) / 2) *
          Real.exp ((Real.log (P : ℝ) - Real.log (n : ℝ)) / 2)) *
          ArithmeticFunction.vonMangoldt n *
          F (Real.log (P : ℝ) - Real.log (n : ℝ)) := by ring
    _ = (1 / (n : ℝ)) * ArithmeticFunction.vonMangoldt n *
          F (Real.log (P : ℝ) - Real.log (n : ℝ)) := by rw [hscale]
    _ = (ArithmeticFunction.vonMangoldt n / (n : ℝ)) *
          F (Real.log (P : ℝ) - Real.log (n : ℝ)) := by ring

/-- The finite unweighted horizon sum is exactly the existing moving-prime
sum with the compensated profile, evaluated at `log P`. -/
theorem compactHorizonRadialEnergy_log_eq_lebesgueSum
    {P : ℕ} (hP : 0 < P) (R : ℝ) (F : ℝ → ℝ) :
    compactHorizonRadialEnergy R (horizonLebesgueProfile F)
        (Real.log (P : ℝ)) =
      compactHorizonLebesgueSum R P F := by
  unfold compactHorizonRadialEnergy compactHorizonLebesgueSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hnmem
  have hnpos : 0 < n := by
    have := (Finset.mem_Ioc.mp hnmem).1
    omega
  exact movingShellSummand_eq_horizonLebesgueTerm hP hnpos F

/-- The compact pole moment of the compensated profile is the ordinary
Lebesgue integral of the original profile. -/
theorem compactPoleMoment_horizonLebesgueProfile
    (R : ℝ) (F : ℝ → ℝ) :
    compactPoleMoment R (horizonLebesgueProfile F) =
      ∫ u in Set.Ioc (-R) R, F u := by
  unfold compactPoleMoment horizonLebesgueProfile
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u _
  change Real.exp (-u / 2) * (Real.exp (u / 2) * F u) = F u
  rw [← mul_assoc, ← Real.exp_add]
  have hzero : -u / 2 + u / 2 = 0 := by ring
  rw [hzero, Real.exp_zero, one_mul]

/-- A profile vanishing on the nonpositive half-line deletes every shell at
or above the terminal endpoint. -/
theorem compactHorizonLebesgueSum_eq_lower_of_nonpos_zero
    {P : ℕ} (hP : 0 < P) (R : ℝ) (F : ℝ → ℝ)
    (hFzero : ∀ u, u ≤ 0 → F u = 0) :
    compactHorizonLebesgueSum R P F =
      compactLowerHorizonLebesgueSum R P F := by
  classical
  unfold compactHorizonLebesgueSum compactLowerHorizonLebesgueSum
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro n hnmem hnfilter
  have hnpos : 0 < n := by
    have hnlo := (Finset.mem_Ioc.mp hnmem).1
    omega
  have hPn : P ≤ n := by
    simpa only [Finset.mem_filter, hnmem, true_and, not_lt] using hnfilter
  have hPR : (0 : ℝ) < P := by exact_mod_cast hP
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hdist : horizonDistance P n ≤ 0 := by
    unfold horizonDistance
    apply Real.log_nonpos (div_nonneg hPR.le hnR.le)
    exact (div_le_one hnR).2 (by exact_mod_cast hPn)
  unfold horizonLebesgueTerm
  rw [hFzero _ hdist, mul_zero]

/-- **Compact horizon-to-Lebesgue quadrature.** Along any cofinal natural
endpoint sequence, the literal von-Mangoldt shell weights `Lambda(n)/n`
converge to ordinary radial Lebesgue measure for every fixed compensated
compact `C^1` profile. -/
theorem compactHorizonLebesgueSum_tendsto_of_natCofinal
    {ι : Type*} {l : Filter ι} {P : ι → ℕ}
    (hlevels : Tendsto P l atTop)
    {R : ℝ} (hR : 0 ≤ R) (F : ℝ → ℝ)
    (hprofile : ContDiff ℝ 1 (horizonLebesgueProfile F))
    (hsupp : Function.support (horizonLebesgueProfile F) ⊆ Set.Icc (-R) R)
    (hlo : horizonLebesgueProfile F (-R) = 0)
    (hhi : horizonLebesgueProfile F R = 0) :
    Tendsto (fun i => compactHorizonLebesgueSum R (P i) F) l
      (nhds (∫ u in Set.Ioc (-R) R, F u)) := by
  have hreal : Tendsto (fun i => (P i : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp hlevels
  have hlog : Tendsto (fun i => Real.log (P i : ℝ)) l atTop :=
    Real.tendsto_log_atTop.comp hreal
  have hmoving :=
    (movingPrimeSum_tendsto hR hprofile hsupp hlo hhi).comp hlog
  have hradial :
      Tendsto (fun i => compactHorizonRadialEnergy R
          (horizonLebesgueProfile F) (Real.log (P i : ℝ))) l
        (nhds (compactPoleMoment R (horizonLebesgueProfile F))) := by
    simpa only [compactHorizonRadialEnergy_eq_movingPrimeSum,
      Function.comp_apply] using hmoving
  rw [compactPoleMoment_horizonLebesgueProfile] at hradial
  refine hradial.congr' ?_
  filter_upwards [hlevels.eventually (eventually_ge_atTop (1 : ℕ))] with i hi
  have hPi : 0 < P i := Nat.zero_lt_of_lt hi
  exact compactHorizonRadialEnergy_log_eq_lebesgueSum hPi R F

/-- The same quadrature on the literal lower-shell walk `n < P`. -/
theorem compactLowerHorizonLebesgueSum_tendsto_of_natCofinal
    {ι : Type*} {l : Filter ι} {P : ι → ℕ}
    (hlevels : Tendsto P l atTop)
    {R : ℝ} (hR : 0 ≤ R) (F : ℝ → ℝ)
    (hFzero : ∀ u, u ≤ 0 → F u = 0)
    (hprofile : ContDiff ℝ 1 (horizonLebesgueProfile F))
    (hsupp : Function.support (horizonLebesgueProfile F) ⊆ Set.Icc (-R) R)
    (hlo : horizonLebesgueProfile F (-R) = 0)
    (hhi : horizonLebesgueProfile F R = 0) :
    Tendsto (fun i => compactLowerHorizonLebesgueSum R (P i) F) l
      (nhds (∫ u in Set.Ioc (-R) R, F u)) := by
  have hfull := compactHorizonLebesgueSum_tendsto_of_natCofinal
    hlevels hR F hprofile hsupp hlo hhi
  refine hfull.congr' ?_
  filter_upwards [hlevels.eventually (eventually_ge_atTop (1 : ℕ))] with i hi
  have hPi : 0 < P i := Nat.zero_lt_of_lt hi
  exact compactHorizonLebesgueSum_eq_lower_of_nonpos_zero
    hPi R F hFzero

#print axioms movingShellSummand_eq_horizonLebesgueTerm
#print axioms compactHorizonRadialEnergy_log_eq_lebesgueSum
#print axioms compactPoleMoment_horizonLebesgueProfile
#print axioms compactHorizonLebesgueSum_eq_lower_of_nonpos_zero
#print axioms compactHorizonLebesgueSum_tendsto_of_natCofinal
#print axioms compactLowerHorizonLebesgueSum_tendsto_of_natCofinal

end

end RHClose.GoldenHorizonVarianceQuadrature
