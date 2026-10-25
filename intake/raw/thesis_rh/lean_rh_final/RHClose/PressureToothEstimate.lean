import RHClose.ThetaDegeneracyTooth

/-!
# Pressure-source cancellation on the golden prime teeth

The pressure/pseudoinverse construction is useful because its edge-source
coefficients satisfy a Bessel estimate.  At the abstract interface needed by
the RH close, that construction supplies an upper bound for each weighted
tooth energy.  The already verified golden prime-tooth inequality then cancels
the possibly small positive spectral floor:

`(1 / 8) * normTerm <= energyTerm <= sourceSq`

and therefore

`normTerm + energyTerm <= 9 * sourceSq`.

This file proves the local inequality, its finite sum over all arithmetic
teeth, and the uniform consequence of a summed Bessel bound.  It also
identifies the existing odd degeneracy branch as a concrete edge source whose
source-energy inequality is equality.  It deliberately does not claim to
construct the theta coefficient maps, their Moore--Penrose interpretation,
their all-level Bessel estimate, or the limiting window maps.
-/

namespace RHClose.PressureToothEstimate

noncomputable section

open Matrix RiemannHypothesis
open scoped BigOperators
open RHClose.InvoluteQToP
open RHClose.GoldenDiagonalPencil
open RHClose.ToothResolvedCarrier
open RHClose.GoldenPrimeToothWeight
open RHClose.ThetaDegeneracyTooth

variable {H p : ℕ}

/-- A toothwise source/Bessel bound, combined with the verified golden
one-eighth gap, controls the complete local quadratic form by nine times the
source square.  No uniform lower bound on the positive spectral floor is
required. -/
theorem primeTooth_norm_add_energy_le_nine_mul_source
    {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S}
    (floors : PrimeToothSpectralFloors S M)
    (n : ℕ) (hn : n ∈ Finset.Icc 1 p) (v : Fin H → ℝ)
    (hv : floors.support n v) (sourceSq : ℝ)
    (hsource :
      vonMangoldtSqrtCoefficient n *
          waveLaplacianQuadratic S M v n ≤ sourceSq) :
    primeToothNormWeight floors n * eichlerNormSq M v +
        vonMangoldtSqrtCoefficient n *
          waveLaplacianQuadratic S M v n ≤
      9 * sourceSq := by
  have hgap := eighth_primeToothNormTerm_le floors n hn v hv
  linarith

/-- Summed pressure-source estimate over every tooth through the finite level.
The hypothesis is exactly the local Bessel/contraction estimate that a
pseudoinverse pressure construction must furnish. -/
theorem toothResolved_norm_add_energy_le_nine_mul_sourceSum
    {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S}
    (floors : PrimeToothSpectralFloors S M)
    (u : ℕ → Fin H → ℝ)
    (hsupport : ∀ n ∈ Finset.Icc 1 p, floors.support n (u n))
    (sourceSq : ℕ → ℝ)
    (hsource : ∀ n ∈ Finset.Icc 1 p,
      vonMangoldtSqrtCoefficient n *
          waveLaplacianQuadratic S M (u n) n ≤ sourceSq n) :
    toothResolvedWeightedNormSq M (primeToothNormWeight floors) u +
        toothResolvedPrimeEnergy S M u ≤
      9 * ∑ n ∈ Finset.Icc 1 p, sourceSq n := by
  unfold toothResolvedWeightedNormSq toothResolvedPrimeEnergy
  rw [← Finset.sum_add_distrib]
  calc
    ∑ n ∈ Finset.Icc 1 p,
        (primeToothNormWeight floors n * eichlerNormSq M (u n) +
          vonMangoldtSqrtCoefficient n *
            waveLaplacianQuadratic S M (u n) n) ≤
        ∑ n ∈ Finset.Icc 1 p, 9 * sourceSq n := by
          exact Finset.sum_le_sum fun n hn =>
            primeTooth_norm_add_energy_le_nine_mul_source
              floors n hn (u n) (hsupport n hn) (sourceSq n)
                (hsource n hn)
    _ = 9 * ∑ n ∈ Finset.Icc 1 p, sourceSq n := by
      rw [Finset.mul_sum]

/-- A uniform summed Bessel bound gives a uniform bound on the full finite
pressure form, independently of how small the positive tooth spectral floors
become. -/
theorem toothResolved_norm_add_energy_le_of_besselBound
    {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S}
    (floors : PrimeToothSpectralFloors S M)
    (u : ℕ → Fin H → ℝ)
    (hsupport : ∀ n ∈ Finset.Icc 1 p, floors.support n (u n))
    (sourceSq : ℕ → ℝ) (bound : ℝ)
    (hsource : ∀ n ∈ Finset.Icc 1 p,
      vonMangoldtSqrtCoefficient n *
          waveLaplacianQuadratic S M (u n) n ≤ sourceSq n)
    (hbessel : (∑ n ∈ Finset.Icc 1 p, sourceSq n) ≤ bound) :
    toothResolvedWeightedNormSq M (primeToothNormWeight floors) u +
        toothResolvedPrimeEnergy S M u ≤ 9 * bound := by
  have hform := toothResolved_norm_add_energy_le_nine_mul_sourceSum
    floors u hsupport sourceSq hsource
  linarith

/-! ## The concrete odd-degeneracy edge source -/

/-- The squared source size furnished by the existing odd degeneracy lift,
including the exact von-Mangoldt and `1/2` normalization of the Hecke tooth. -/
def thetaOddSourceSq
    {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S}
    {W : Type*} [AddCommMonoid W] [Module ℝ W]
    (coeff : ℕ → W →ₗ[ℝ] (Fin H → ℝ))
    (data : ∀ n, ThetaDegeneracyToothData S M n)
    (f : W) (n : ℕ) : ℝ :=
  vonMangoldtSqrtCoefficient n *
    ((1 / 2 : ℝ) * widthPair (data n).edgeWeight
      (oddDegeneracyLift (data n) (coeff n f))
      (oddDegeneracyLift (data n) (coeff n f)))

/-- The theta carrier's tooth energy is exactly the squared size of its
odd-degeneracy edge source.  Thus this existing arithmetic branch discharges
the abstract source-energy contraction with equality. -/
theorem thetaCoefficientCarrier_energyTerm_eq_oddSourceSq
    {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S}
    {W : Type*} [AddCommMonoid W] [Module ℝ W]
    (coeff : ℕ → W →ₗ[ℝ] (Fin H → ℝ))
    (data : ∀ n, ThetaDegeneracyToothData S M n)
    (f : W) (n : ℕ) :
    vonMangoldtSqrtCoefficient n *
        waveLaplacianQuadratic S M
          (thetaCoefficientCarrier M coeff f n) n =
      thetaOddSourceSq coeff data f n := by
  rw [thetaCoefficientCarrier_apply,
    waveLaplacianQuadratic_eq_half_odd_normSq]
  rfl

/-- The pressure estimate specialized to the actual odd degeneracy source.
Only positive-support membership is left as a premise; the source-energy
inequality has become an exact theorem. -/
theorem thetaCoefficientCarrier_form_le_nine_oddSourceSum
    {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S}
    {W : Type*} [AddCommMonoid W] [Module ℝ W]
    (floors : PrimeToothSpectralFloors S M)
    (coeff : ℕ → W →ₗ[ℝ] (Fin H → ℝ))
    (data : ∀ n, ThetaDegeneracyToothData S M n) (f : W)
    (hsupport : ∀ n ∈ Finset.Icc 1 p,
      floors.support n (thetaCoefficientCarrier M coeff f n)) :
    toothResolvedWeightedNormSq M (primeToothNormWeight floors)
          (thetaCoefficientCarrier M coeff f) +
        toothResolvedPrimeEnergy S M (thetaCoefficientCarrier M coeff f) ≤
      9 * ∑ n ∈ Finset.Icc 1 p, thetaOddSourceSq coeff data f n := by
  apply toothResolved_norm_add_energy_le_nine_mul_sourceSum
    floors (thetaCoefficientCarrier M coeff f) hsupport
      (thetaOddSourceSq coeff data f)
  intro n hn
  exact le_of_eq
    (thetaCoefficientCarrier_energyTerm_eq_oddSourceSq coeff data f n)

/-- A uniform Bessel bound on the concrete odd-degeneracy edge sources gives
the uniform complete-form estimate needed by the dense-core argument. -/
theorem thetaCoefficientCarrier_form_le_of_oddSourceBesselBound
    {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S}
    {W : Type*} [AddCommMonoid W] [Module ℝ W]
    (floors : PrimeToothSpectralFloors S M)
    (coeff : ℕ → W →ₗ[ℝ] (Fin H → ℝ))
    (data : ∀ n, ThetaDegeneracyToothData S M n) (f : W)
    (hsupport : ∀ n ∈ Finset.Icc 1 p,
      floors.support n (thetaCoefficientCarrier M coeff f n))
    (bound : ℝ)
    (hbessel :
      (∑ n ∈ Finset.Icc 1 p, thetaOddSourceSq coeff data f n) ≤ bound) :
    toothResolvedWeightedNormSq M (primeToothNormWeight floors)
          (thetaCoefficientCarrier M coeff f) +
        toothResolvedPrimeEnergy S M (thetaCoefficientCarrier M coeff f) ≤
      9 * bound := by
  have hform := thetaCoefficientCarrier_form_le_nine_oddSourceSum
    floors coeff data f hsupport
  linarith

/-- With the explicit cuspidal floors, the source-side degree-zero equation
discharges support.  The sole estimate left visible is the Bessel bound for
the concrete odd-degeneracy sources. -/
theorem thetaCoefficientCarrier_form_le_of_degreeZero_besselBound
    {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S}
    {W : Type*} [AddCommMonoid W] [Module ℝ W]
    (kappa : ℕ → ℝ)
    (hkappa : ∀ n ∈ Finset.Icc 1 p, 0 ≤ kappa n)
    (hlower : ∀ n ∈ Finset.Icc 1 p, ∀ v : Fin H → ℝ,
      eichlerCuspidalSupport M v →
        kappa n * eichlerNormSq M v ≤
          vonMangoldtSqrtCoefficient n *
            waveLaplacianQuadratic S M v n)
    (coeff : ℕ → W →ₗ[ℝ] (Fin H → ℝ))
    (data : ∀ n, ThetaDegeneracyToothData S M n) (f : W)
    (hdegree : ∀ n ∈ Finset.Icc 1 p, widthDegree (coeff n f) = 0)
    (bound : ℝ)
    (hbessel :
      (∑ n ∈ Finset.Icc 1 p, thetaOddSourceSq coeff data f n) ≤ bound) :
    toothResolvedWeightedNormSq M
          (primeToothNormWeight
            (eichlerCuspidalSpectralFloors S M kappa hkappa hlower))
          (thetaCoefficientCarrier M coeff f) +
        toothResolvedPrimeEnergy S M (thetaCoefficientCarrier M coeff f) ≤
      9 * bound := by
  apply thetaCoefficientCarrier_form_le_of_oddSourceBesselBound
    (eichlerCuspidalSpectralFloors S M kappa hkappa hlower)
      coeff data f
  · intro n hn
    rw [eichlerCuspidalSpectralFloors_support,
      thetaCoefficientCarrier_apply,
      eichlerCuspidalSupport_massScale_iff]
    exact hdegree n hn
  · exact hbessel

#print axioms primeTooth_norm_add_energy_le_nine_mul_source
#print axioms toothResolved_norm_add_energy_le_nine_mul_sourceSum
#print axioms toothResolved_norm_add_energy_le_of_besselBound
#print axioms thetaCoefficientCarrier_energyTerm_eq_oddSourceSq
#print axioms thetaCoefficientCarrier_form_le_nine_oddSourceSum
#print axioms thetaCoefficientCarrier_form_le_of_oddSourceBesselBound
#print axioms thetaCoefficientCarrier_form_le_of_degreeZero_besselBound

end

end RHClose.PressureToothEstimate
