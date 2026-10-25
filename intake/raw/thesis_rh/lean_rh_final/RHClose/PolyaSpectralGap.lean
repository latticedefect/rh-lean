import RHClose.PolyaProbability

/-!
# The Pólya form spectral gap

This module puts the accepted weighted Weil identity and the accepted Pólya
probability measure into one statement.  On the smooth even compact-window
core, the Weil form is exactly the full Pólya jump energy minus one eighth of
the variance under the probability measure

`dν(w) = 4 * cosh (w / 2) * Phi(w) dw`.

Accordingly, the sharp form-level Poincaré inequality is equivalent to the
existing `PolyaGap`, and therefore to RH.  This is an interface theorem: it
does not prove the inequality, closability of the form, or the operator axioms
of an infinite spectral triple.
-/

namespace RHClose.PolyaSpectralGap

open ProbabilityTheory
open RiemannHypothesis RiemannHypothesis.PolyaKernel
open RHClose.PolyaProbability RHClose.PolyaWeightedIdentity

/-- The exact weighted Weil identity in probability language. -/
theorem weilForm_eq_energy_sub_variance {x : ℝ} (hx : 1 < x)
    {f : ℝ → ℝ} (hf : IsWindow x f) :
    weilForm x (fun w => Phi w * f w) = polyaWeightedEnergy f
      - (1 / 8) * variance f polyaMeasure := by
  rw [variance_eq_polyaVarianceCorrection hf]
  exact weilForm_eq_polyaWeightedEnergy_sub_correction hx hf

/-- The sharp Pólya form spectral gap on the proved compact-window core. -/
def SharpGap : Prop :=
  ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
    (1 / 8) * variance f polyaMeasure ≤ polyaWeightedEnergy f

/-- The probability-language spectral gap is exactly the existing algebraic
`PolyaGap`; no case or normalization is lost. -/
theorem sharpGap_iff_polyaGap :
    SharpGap ↔ PolyaGap := by
  constructor
  · intro h x hx f hf
    simpa only [variance_eq_polyaVarianceCorrection hf] using h x hx f hf
  · intro h x hx f hf
    simpa only [variance_eq_polyaVarianceCorrection hf] using h x hx f hf

/-- The sharp Pólya form spectral gap is equivalent to the Riemann
Hypothesis.  This equivalence does not establish either side. -/
theorem sharpGap_iff_rh :
    SharpGap ↔ RiemannHypothesis.RiemannHypothesis :=
  sharpGap_iff_polyaGap.trans polyaGap_iff_rh

#print axioms weilForm_eq_energy_sub_variance
#print axioms sharpGap_iff_polyaGap
#print axioms sharpGap_iff_rh

end RHClose.PolyaSpectralGap
