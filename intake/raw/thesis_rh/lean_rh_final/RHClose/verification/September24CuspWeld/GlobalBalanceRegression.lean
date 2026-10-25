import RHClose.CuspVOrientation
import RHClose.TwistedHorizonResidual

/-!
Check the proposed global use of the existing vanishing trace error.
This is an exact decomposition of the existing packet, not a new RH
consumer or an assumption that its scalar main term is positive.

The arithmetic correction tends to zero even with an arbitrary moving
radial cutoff. The normalized photon of this packet also tends to zero.
These statements do not identify the scalar residual with a Krein square.
-/

namespace RHClose.Verification.GlobalBalanceAudit

open Filter RiemannHypothesis
open RHClose.InvoluteQToP RHClose.BrandtEichlerTrace
open RHClose.TwistedVEdgeTrace RHClose.TwistedHorizonResidual
open RHClose.PrimePowerLabelSupport RHClose.PolyaPrimeEnergyLimit
open RHClose.GoldenHorizonRelativeKernel
open RHClose.GoldenHorizonCovarianceQuadrature
open RHClose.OctantVarianceProfile RHClose.OctantEnergyProfile
open scoped BigOperators Topology

noncomputable section

/-- The actual scalar ledger left after removing the class correction and
the photon correction. The good-prime support is strictly below p. -/
def scalarResidual (p : ℕ) (R : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∑ n ∈ Finset.Ico 1 p, fullWeightedPrimeTerm f n) +
    compactLowerHorizonPackingEnergy R p (levyTaper (1 / R) R) f -
    (1 / 8 : ℝ) * compactHorizonPairCovariance R p (polyaProfile R) f

/-- No sign information is lost: the existing class error and photon are
the entire discrepancy from the explicit scalar residual. -/
theorem finiteResidual_eq_scalar_plus_class_minus_photon
    {H p : ℕ} (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (hH : 0 < H) (R : ℝ) (f : ℝ → ℝ)
    (hfc : Continuous f) (hfs : HasCompactSupport f) (γ : ℝ) :
    finiteResidual S M R f hfc hfs γ = scalarResidual p R f +
      twistedClassError S (primePowerLabels p) f hfc hfs γ -
      twistedPhotonGram p (primePowerLabels p) f hfc hfs γ := by
  have hprime : ∀ i ∈ primePowerLabels p, i.1.Prime := by
    intro i hi
    exact (mem_primePowerLabels_iff.mp hi).2.2.1
  have hpos : ∀ i ∈ primePowerLabels p, 1 ≤ i.2 := by
    intro i hi
    exact (mem_primePowerLabels_iff.mp hi).2.2.2.1
  have hlevel : ∀ i ∈ primePowerLabels p, i.1 ^ i.2 < p := by
    intro i hi
    exact (mem_primePowerLabels_iff.mp hi).2.2.2.2
  have hmass := twistedTraceGram_eq_primeTerms_add_error S (primePowerLabels p)
    hprime hpos f hfc hfs γ
  have hsplit := twistedTraceGram_eq_photon_add_cusp S M hH (primePowerLabels p)
    hprime hpos hlevel f hfc hfs γ
  rw [sum_primePowerLabels_eq_primeEnergyBefore] at hmass
  unfold finiteResidual scalarResidual
  linarith

/-- The trace correction vanishes globally for every admissible window,
even for an arbitrary moving cutoff R(k) and arbitrary real phase γ(k).
This does not assert a diagonal limit for the scalar horizon quadrature. -/
theorem residual_sub_scalar_tendsto_zero
    {Hk pk : ℕ → ℕ} (S : ∀ k, InvolutedHeckeTower (Hk k) (pk k))
    (M : ∀ k, HeckeEichlerMetric (S k)) (hH : ∀ k, 0 < Hk k)
    (hE : ∀ k, EichlerTraceTower (S k)) (hp : Tendsto pk atTop atTop)
    (R γ : ℕ → ℝ)
    {x : ℝ} (hx : 1 < x) {f : ℝ → ℝ} (hf : IsWindow x f) :
    Tendsto
      (fun k => finiteResidual (S k) (M k) (R k) f hf.smooth.continuous
          (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf) (γ k) -
        scalarResidual (pk k) (R k) f) atTop (nhds 0) := by
  have hc := twistedClassError_tendsto_zero S hE hp γ hx hf
  have hpht := twistedPhotonGram_tendsto_zero (fun k => (S k).level_prime) hp γ hx hf
  have heq : ∀ k,
      finiteResidual (S k) (M k) (R k) f hf.smooth.continuous
          (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf) (γ k) -
        scalarResidual (pk k) (R k) f =
      twistedClassError (S k) (primePowerLabels (pk k)) f hf.smooth.continuous
          (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf) (γ k) -
        twistedPhotonGram (pk k) (primePowerLabels (pk k)) f hf.smooth.continuous
          (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf) (γ k) := by
    intro k
    rw [finiteResidual_eq_scalar_plus_class_minus_photon (S k) (M k) (hH k)]
    ring
  simpa only [heq, sub_self] using hc.sub hpht

/-- Retaining the packet's normalized photon does not change the existing
fixed-cutoff limit: its contribution is zero, not a positive limiting index. -/
theorem residual_sub_photon_tendsto_cutoff
    {Hk pk : ℕ → ℕ} (S : ∀ k, InvolutedHeckeTower (Hk k) (pk k))
    (M : ∀ k, HeckeEichlerMetric (S k)) (hH : ∀ k, 0 < Hk k)
    (hE : ∀ k, EichlerTraceTower (S k)) (hp : Tendsto pk atTop atTop)
    (γ : ℕ → ℝ) {R : ℝ} (hR : 0 < R)
    {x : ℝ} (hx : 1 < x) {f : ℝ → ℝ} (hf : IsWindow x f) :
    Tendsto
      (fun k => finiteResidual (S k) (M k) R f hf.smooth.continuous
          (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf) (γ k) -
        twistedPhotonGram (pk k) (primePowerLabels (pk k)) f hf.smooth.continuous
          (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf) (γ k))
      atTop (nhds (cutoffResidual R f)) := by
  have hr := finiteResidual_tendsto_cutoff S M hH hE hp γ hR hx hf
  have hpht := twistedPhotonGram_tendsto_zero (fun k => (S k).level_prime) hp γ hx hf
  simpa only [sub_zero] using hr.sub hpht

end

end RHClose.Verification.GlobalBalanceAudit

#print axioms RHClose.Verification.GlobalBalanceAudit.finiteResidual_eq_scalar_plus_class_minus_photon
#print axioms RHClose.Verification.GlobalBalanceAudit.residual_sub_scalar_tendsto_zero
#print axioms RHClose.Verification.GlobalBalanceAudit.residual_sub_photon_tendsto_cutoff

#print axioms RHClose.CuspVOrientation.clipped_difference_vToRaw
#print axioms RHClose.TwistedHorizonResidual.finiteResidual_tendsto_cutoff
