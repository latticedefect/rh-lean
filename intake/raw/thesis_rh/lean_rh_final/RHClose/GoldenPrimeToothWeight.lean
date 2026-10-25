import RHClose.ToothResolvedCarrier

/-!
# A golden prime-tooth trial normalization

For the tooth indexed by `n`, let `q` be its least prime divisor (with the
harmless convention `q = 2` below the arithmetic range), and let `κₙ` be a
certified nonnegative lower spectral bound on a specified positive-support
subspace of the actual von-Mangoldt-weighted Hecke tooth.  The trial norm
weight is

`τₙ = 16 κₙ / q`.

The elementary inequality `q ≥ 2` then turns the supported spectral lower bound into the
exact finite `1/8` gap required by the tooth-resolved square-root adapter.  This
module formalizes that implication and connects it to the existing all-level
window-lift/RH interface.  It does not construct the spectral bounds or prove
that a proposed coefficient map lands in their support.  It also does not
assert uniqueness of this normalization or prove the two analytic convergence
limits.
-/

namespace RHClose.GoldenPrimeToothWeight

noncomputable section

open Matrix Filter ProbabilityTheory RiemannHypothesis
open scoped BigOperators Topology
open RHClose.InvoluteQToP
open RHClose.GoldenDiagonalPencil
open RHClose.PolyaProbability
open RHClose.ToothResolvedCarrier

variable {H p : ℕ}

/-- The prime attached to a tooth.  On every arithmetic tooth `n ≥ 2` this is
the least prime divisor of `n`; the value `2` outside that range makes the
normalization total. -/
def toothBasePrime (n : ℕ) : ℕ :=
  if n < 2 then 2 else n.minFac

/-- Every totalized tooth base prime is at least two. -/
theorem toothBasePrime_two_le (n : ℕ) : 2 ≤ toothBasePrime n := by
  by_cases hn : n < 2
  · simp [toothBasePrime, hn]
  · simp only [toothBasePrime, hn, ↓reduceIte]
    exact (Nat.minFac_prime (by omega)).two_le

/-- The Eichler quadratic norm is nonnegative. -/
theorem eichlerNormSq_nonneg {S : InvolutedHeckeTower H p}
    (M : HeckeEichlerMetric S) (v : Fin H → ℝ) :
    0 ≤ eichlerNormSq M v := by
  unfold eichlerNormSq
  apply Finset.sum_nonneg
  intro i hi
  exact div_nonneg (sq_nonneg (v i)) (le_of_lt (M.weight_pos i))

/-- Certified lower spectral floors on specified positive-support subspaces of
the actual weighted tooth operators.  The support field is essential: every
Hecke Laplacian has the photon in its kernel, so a positive floor cannot hold
on the whole carrier.  The support and its uniform realization over the golden
levels remain arithmetic inputs. -/
structure PrimeToothSpectralFloors (S : InvolutedHeckeTower H p)
    (M : HeckeEichlerMetric S) where
  kappa : ℕ → ℝ
  support : ℕ → (Fin H → ℝ) → Prop
  kappa_nonneg : ∀ n ∈ Finset.Icc 1 p, 0 ≤ kappa n
  lower_bound : ∀ n ∈ Finset.Icc 1 p, ∀ v : Fin H → ℝ, support n v →
    kappa n * eichlerNormSq M v ≤
      vonMangoldtSqrtCoefficient n * waveLaplacianQuadratic S M v n

/-- The selected prime-dependent trial weight `16 κₙ / q`. -/
def primeToothNormWeight {S : InvolutedHeckeTower H p}
    {M : HeckeEichlerMetric S} (floors : PrimeToothSpectralFloors S M)
    (n : ℕ) : ℝ :=
  16 * floors.kappa n / (toothBasePrime n : ℝ)

/-- A certified spectral floor at one tooth implies the local one-eighth gap.
The only arithmetic input beyond the floor itself is `2 ≤ q`. -/
theorem eighth_primeToothNormTerm_le
    {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S}
    (floors : PrimeToothSpectralFloors S M)
    (n : ℕ) (hn : n ∈ Finset.Icc 1 p) (v : Fin H → ℝ)
    (hv : floors.support n v) :
    (1 / 8 : ℝ) *
        (primeToothNormWeight floors n * eichlerNormSq M v) ≤
      vonMangoldtSqrtCoefficient n * waveLaplacianQuadratic S M v n := by
  have hq : (2 : ℝ) ≤ (toothBasePrime n : ℝ) := by
    exact_mod_cast toothBasePrime_two_le n
  have hqpos : (0 : ℝ) < (toothBasePrime n : ℝ) :=
    lt_of_lt_of_le (by norm_num) hq
  have hratio : (2 : ℝ) / (toothBasePrime n : ℝ) ≤ 1 :=
    (div_le_one hqpos).2 hq
  have hknonneg :
      0 ≤ floors.kappa n * eichlerNormSq M v :=
    mul_nonneg (floors.kappa_nonneg n hn) (eichlerNormSq_nonneg M v)
  calc
    (1 / 8 : ℝ) *
          (primeToothNormWeight floors n * eichlerNormSq M v) =
        ((2 : ℝ) / (toothBasePrime n : ℝ)) *
          (floors.kappa n * eichlerNormSq M v) := by
            unfold primeToothNormWeight
            ring
    _ ≤ 1 * (floors.kappa n * eichlerNormSq M v) :=
      mul_le_mul_of_nonneg_right hratio hknonneg
    _ = floors.kappa n * eichlerNormSq M v := one_mul _
    _ ≤ vonMangoldtSqrtCoefficient n * waveLaplacianQuadratic S M v n :=
      floors.lower_bound n hn v hv

/-- Summing the supported local trial weights produces the exact finite global
one-eighth inequality on the chosen tooth-resolved subspace. -/
theorem eighth_weightedNorm_le_toothResolvedPrimeEnergy
    {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S}
    (floors : PrimeToothSpectralFloors S M)
    (u : ℕ → Fin H → ℝ)
    (hsupport : ∀ n ∈ Finset.Icc 1 p, floors.support n (u n)) :
    (1 / 8 : ℝ) *
        toothResolvedWeightedNormSq M (primeToothNormWeight floors) u ≤
      toothResolvedPrimeEnergy S M u := by
  apply weightedNorm_le_toothResolvedPrimeEnergy S M
    (primeToothNormWeight floors) u (1 / 8 : ℝ)
  intro n hn
  exact eighth_primeToothNormTerm_le floors n hn (u n) (hsupport n hn)

/-- Build the complete finite adapter portion of the all-level interface from
the selected prime-tooth spectral floors.  The scale is fixed to one and the
matrix positivity proof is generated automatically; only the block
representations, proof that their images lie in the positive supports, the
unshifted lift, and the two convergence limits remain as inputs. -/
noncomputable def
    GoldenToothResolvedWindowLiftEstimates.ofPrimeToothSpectralFloors
    {Level : Type*} {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (metric : (k : ℕ) → HeckeEichlerMetric (G.tower (rung k)))
    (floors : (k : ℕ) → PrimeToothSpectralFloors
      (G.tower (rung k)) (metric k))
    (block : (k : ℕ) → ToothEnergyBlock
      (G.tower (rung k)) (metric k) (primeToothNormWeight (floors k)))
    (hsupport : ∀ k n, n ∈ Finset.Icc 1 (G.levelPrime (rung k)) →
      ∀ u, (floors k).support n ((block k).embedding u n))
    (U : (k : ℕ) →
      (ℝ → ℝ) →ₗ[ℝ] (Fin (block k).dimension → ℝ))
    (henergy : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
      Tendsto
        (fun k => toothResolvedPrimeEnergy (G.tower (rung k)) (metric k)
              ((block k).embedding (U k f)) -
          goldenPolyaLevelEnergy G rung f k)
        atTop (nhds 0))
    (hnorm : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
      Tendsto
        (fun k => toothResolvedWeightedNormSq (metric k)
            (primeToothNormWeight (floors k))
            ((block k).embedding (U k f)) -
          variance f polyaMeasure)
        atTop (nhds 0)) :
    GoldenToothResolvedWindowLiftEstimates G rung :=
  GoldenToothResolvedWindowLiftEstimates.ofEnergyBlocks
    G rung metric (fun k => primeToothNormWeight (floors k)) block
    (fun _ => 1)
    (by
      intro k u
      simpa only [one_mul] using
        eighth_weightedNorm_le_toothResolvedPrimeEnergy
          (floors k) ((block k).embedding u) (hsupport k · · u))
    U
    (by
      intro x hx f hf
      simpa only [one_mul] using henergy x hx f hf)
    hnorm

/-- End-to-end conditional close using the selected prime-tooth trial weight.
The finite `1/8` adapter gap follows from the supported spectral floors.  The
theorem deliberately leaves the uniform family of floors, support of the block
images, the coefficient lift, and the two analytic limits visible. -/
theorem rh_of_golden_primeToothSpectralFloors
    {Level : Type*} {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (p₀ : Level) (i₀ : F.Orbit p₀)
    (hrung : Function.Surjective rung)
    (hlevels : Tendsto (fun k => G.levelPrime (rung k)) atTop atTop)
    (metric : (k : ℕ) → HeckeEichlerMetric (G.tower (rung k)))
    (floors : (k : ℕ) → PrimeToothSpectralFloors
      (G.tower (rung k)) (metric k))
    (block : (k : ℕ) → ToothEnergyBlock
      (G.tower (rung k)) (metric k) (primeToothNormWeight (floors k)))
    (hsupport : ∀ k n, n ∈ Finset.Icc 1 (G.levelPrime (rung k)) →
      ∀ u, (floors k).support n ((block k).embedding u n))
    (U : (k : ℕ) →
      (ℝ → ℝ) →ₗ[ℝ] (Fin (block k).dimension → ℝ))
    (henergy : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
      Tendsto
        (fun k => toothResolvedPrimeEnergy (G.tower (rung k)) (metric k)
              ((block k).embedding (U k f)) -
          goldenPolyaLevelEnergy G rung f k)
        atTop (nhds 0))
    (hnorm : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
      Tendsto
        (fun k => toothResolvedWeightedNormSq (metric k)
            (primeToothNormWeight (floors k))
            ((block k).embedding (U k f)) -
          variance f polyaMeasure)
        atTop (nhds 0)) :
    RiemannHypothesis.RiemannHypothesis :=
  rh_of_golden_toothResolvedWindowLiftEstimates G rung p₀ i₀ hrung hlevels
    (GoldenToothResolvedWindowLiftEstimates.ofPrimeToothSpectralFloors
      G rung metric floors block hsupport U henergy hnorm)

#print axioms toothBasePrime_two_le
#print axioms eichlerNormSq_nonneg
#print axioms eighth_primeToothNormTerm_le
#print axioms eighth_weightedNorm_le_toothResolvedPrimeEnergy
#print axioms GoldenToothResolvedWindowLiftEstimates.ofPrimeToothSpectralFloors
#print axioms rh_of_golden_primeToothSpectralFloors

end

end RHClose.GoldenPrimeToothWeight
