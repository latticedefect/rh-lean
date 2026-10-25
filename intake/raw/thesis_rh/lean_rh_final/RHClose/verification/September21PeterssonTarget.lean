import RHClose.verification.September21PeterssonPrimeWeld
import RHClose.PolyaSpectralGap
import RHClose.PolyaWeightedIdentity
import RHClose.PolyaLevyEnergyLimit

/-!
The Petersson target, typed: one named inequality that implies RH.

Tonight's weld gives, on a finite support `S` carrying the whole prime energy,

    Σ_{n∈S} fullWeightedPrimeTerm f n
        = harmonicSynthesisEnergy w c (primeEdgeLp f) S  −  errorContraction,

with the synthesis term nonnegative by `harmonicSynthesisEnergy_nonneg` and the
error majorised by `abs_error_contraction_le`. Substituting into

    weilForm = Lévy + prime − (1/8)·variance,   polyaGap_iff_rh,

turns the Pólya gap into a statement whose prime side is a manifestly
nonnegative SPECTRAL average minus a bounded arithmetic error. This file
names that statement and proves it implies RH.

It is a `Prop`, not an axiom. Nothing here proves it.
-/

namespace RHClose.Verification.PeterssonTarget

open Finset MeasureTheory ProbabilityTheory
open RiemannHypothesis RiemannHypothesis.PolyaKernel
open RHClose.GlobalPeterssonLift RHClose.PolyaPeterssonEdge
open RHClose.PolyaPrimeEnergyLimit RHClose.PolyaLevyEnergyLimit
open RHClose.PolyaWeightedIdentity
open RHClose.PolyaProbability RHClose.PolyaSpectralGap
open RHClose.Verification.PeterssonPrimeWeld
open scoped BigOperators RealInnerProductSpace

noncomputable section

variable {Form : Type*} [Fintype Form]

/-- **The Petersson dominance target.** For every window the Lévy energy plus
the harmonic spectral average beats `(1/8)` of the variance, with room for the
Kloosterman–Bessel majorant. -/
def PeterssonDominance
    (weight : Form → ℝ) (heckeCoeff : Form → ℕ → ℝ)
    (err : ℕ → ℕ → ℝ) (supp : ℝ → (ℝ → ℝ) → Finset ℕ) : Prop :=
  ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, ∀ hf : IsWindow x f,
    (1 / 8 : ℝ) * variance f polyaMeasure +
        ∑ m ∈ supp x f, ∑ n ∈ supp x f, |err m n| *
          ‖primeEdgeLp f hf.smooth.continuous
            (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf) m‖ *
          ‖primeEdgeLp f hf.smooth.continuous
            (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf) n‖ ≤
      fullWeightedLevyEnergy f +
        harmonicSynthesisEnergy weight heckeCoeff
          (primeEdgeLp f hf.smooth.continuous
            (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf))
          (supp x f)

/-- **The target implies RH.** Given the Petersson expansion on the support and
that the support carries the whole prime energy. -/
theorem rh_of_peterssonDominance
    (weight : Form → ℝ) (heckeCoeff : Form → ℕ → ℝ)
    (err : ℕ → ℕ → ℝ) (supp : ℝ → (ℝ → ℝ) → Finset ℕ)
    (htrace : ∀ m n : ℕ,
      peterssonGram weight heckeCoeff m n = (if m = n then 1 else 0) + err m n)
    (hsupp : ∀ x : ℝ, ∀ f : ℝ → ℝ, ∀ hf : IsWindow x f,
      (∑ n ∈ supp x f, fullWeightedPrimeTerm f n) = fullWeightedPrimeEnergy f)
    (hdom : PeterssonDominance weight heckeCoeff err supp) :
    RiemannHypothesis.RiemannHypothesis := by
  apply sharpGap_iff_rh.mp
  intro x hx f hf
  have hfc := hf.smooth.continuous
  have hfs := RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf
  have hweld := harmonicSynthesisEnergy_primeEdge weight heckeCoeff f hfc hfs
    (supp x f) err (fun m _ n _ => htrace m n)
  have hbound := abs_error_contraction_le (primeEdgeLp f hfc hfs) (supp x f) err
  have hlow := (abs_le.mp hbound).2
  have hd := hdom x hx f hf
  have hprime := hsupp x f hf
  have hgoal : polyaWeightedEnergy f =
      fullWeightedLevyEnergy f + ∑ n ∈ supp x f, fullWeightedPrimeTerm f n := by
    unfold polyaWeightedEnergy
    rw [hprime]
  rw [hgoal]
  linarith [hweld, hlow, hd]

end

end RHClose.Verification.PeterssonTarget

#print axioms RHClose.Verification.PeterssonTarget.PeterssonDominance
#print axioms RHClose.Verification.PeterssonTarget.rh_of_peterssonDominance
