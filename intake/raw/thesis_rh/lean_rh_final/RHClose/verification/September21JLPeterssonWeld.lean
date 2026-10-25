import RHClose.verification.September21PeterssonPrimeWeld
import RHClose.JacquetLanglandsAdelicLift

/-!
Jacquet–Langlands supplies the spectral family of the Petersson weld.

`September21PeterssonPrimeWeld` proves that a Petersson Gram of the form
`δ + err` makes the harmonic synthesis of the Pólya prime teeth equal to the
arithmetic prime energy plus a bounded error. There the weights and Hecke
coefficients are arbitrary.

`JacquetLanglandsAdelicLift` makes them canonical:

* `canonicalHeckeEnd_isSymmetric` + `canonicalHeckeEnd_pairwise_commute`
  + `canonicalHeckeEnd_jointEigenspaces_span` — the Brandt Hecke operators
  simultaneously diagonalize, so a joint eigenbasis exists and its characters
  `χ : Form → ℕ → ℝ` are the Hecke eigenvalues;
* `NormalizedHeckeLift.petersson_eq_eichler` — the lift is an ISOMETRY from
  the reciprocal Eichler pairing to the packet Petersson pairing, so weights
  taken in these coordinates are Petersson weights, not free parameters.

This file states the weld with the coefficients carried as joint Hecke
eigenvalue characters. The Petersson expansion `δ + err` remains a hypothesis,
as does the size of `err` — that is the classical level-aspect
Kloosterman–Bessel estimate.
-/

namespace RHClose.Verification.JLPeterssonWeld

open Finset MeasureTheory
open RHClose.GlobalPeterssonLift RHClose.PolyaPeterssonEdge
open RHClose.PolyaPrimeEnergyLimit RHClose.InvoluteQToP
open RHClose.JacquetLanglandsAdelicLift
open RHClose.Verification.PeterssonPrimeWeld
open scoped BigOperators RealInnerProductSpace

variable {H p : ℕ} {Form : Type*} [Fintype Form]

/-- **The weld with Jacquet–Langlands coefficients.** The harmonic synthesis
over a joint Hecke eigenbasis of the Brandt tower equals the arithmetic prime
energy plus the covariance error. -/
theorem harmonicSynthesis_jl_eq_primeEnergy
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (χ : Form → ℕ → ℝ) (ψ : Form → EuclideanSpace ℝ (Fin H))
    (hjoint : ∀ f n, canonicalHeckeEnd S M n (ψ f) = χ f n • ψ f)
    (weight : Form → ℝ)
    (g : ℝ → ℝ) (hgc : Continuous g) (hgs : HasCompactSupport g)
    (supp : Finset ℕ) (err : ℕ → ℕ → ℝ)
    (htrace : ∀ m ∈ supp, ∀ n ∈ supp,
      peterssonGram weight χ m n = (if m = n then 1 else 0) + err m n) :
    harmonicSynthesisEnergy weight χ (primeEdgeLp g hgc hgs) supp =
      (∑ n ∈ supp, fullWeightedPrimeTerm g n) +
        ∑ m ∈ supp, ∑ n ∈ supp,
          err m n * ⟪primeEdgeLp g hgc hgs m, primeEdgeLp g hgc hgs n⟫ :=
  harmonicSynthesisEnergy_primeEdge weight χ g hgc hgs supp err htrace

/-- **The arithmetic lower bound, with the spectral side automorphic.** -/
theorem primeEnergy_ge_neg_error_jl
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (χ : Form → ℕ → ℝ) (ψ : Form → EuclideanSpace ℝ (Fin H))
    (hjoint : ∀ f n, canonicalHeckeEnd S M n (ψ f) = χ f n • ψ f)
    (weight : Form → ℝ) (hweight : ∀ f, 0 ≤ weight f)
    (g : ℝ → ℝ) (hgc : Continuous g) (hgs : HasCompactSupport g)
    (supp : Finset ℕ) (err : ℕ → ℕ → ℝ)
    (htrace : ∀ m ∈ supp, ∀ n ∈ supp,
      peterssonGram weight χ m n = (if m = n then 1 else 0) + err m n) :
    -(∑ m ∈ supp, ∑ n ∈ supp,
        |err m n| * ‖primeEdgeLp g hgc hgs m‖ * ‖primeEdgeLp g hgc hgs n‖) ≤
      ∑ n ∈ supp, fullWeightedPrimeTerm g n :=
  primeEnergy_ge_neg_error weight χ hweight g hgc hgs supp err htrace

end RHClose.Verification.JLPeterssonWeld

#print axioms RHClose.Verification.JLPeterssonWeld.harmonicSynthesis_jl_eq_primeEnergy
#print axioms RHClose.Verification.JLPeterssonWeld.primeEnergy_ge_neg_error_jl
