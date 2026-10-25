import RHClose.TwistedVEdgeTrace

/-!
# The twisted cusp trace as two actual Hilbert-valued synthesis energies

Connects `TwistedVEdgeTrace.twistedCuspTraceGram` to the existing positive
`GlobalPeterssonLift.harmonicSynthesisEnergy`, using the actual matrix-entry
coefficients `BrandtVPhotonSplit.cuspPacketCoeff` and Pólya L² edges.

The cosine and sine act on each V label before its prime-power subtraction.
Both syntheses retain the entire finite support before taking squared norms.
Their sum is exactly the twisted cusp trace, with its existing level factor.
Its prime-energy limit is inherited from `TwistedVEdgeTrace` without a new
matching hypothesis. This does not pay the covariance in `finiteResidual`.

Reuse: `GlobalPeterssonLift.harmonicSynthesisEnergy_eq_gram_contraction` and
`BrandtVPhotonSplit.cuspPacketGram_eq_trace`. The scalar finite-coordinate
version is `verification/September21TwistGramNonneg.lean`; here the existing
Hilbert-valued expansion supplies the L² version without a choice of basis.
Searches for twisted Gram/synthesis connections covered RHClose, SpherePacking,
ClassicalRH, RiemannHypothesis, PrimeNumberTheoremAnd and Mathlib's inner-product
API. No arithmetic tower, trace formula, or RH inequality is constructed here.
-/

namespace RHClose.TwistedCuspSynthesis

open RHClose.GlobalPeterssonLift RHClose.BrandtVPhotonSplit
open RHClose.TwistedVEdgeTrace RHClose.InvoluteQToP
open RHClose.BrandtAllPrimePowerV RHClose.PolyaPeterssonEdge
open RHClose.PrimePowerLabelSupport RHClose.BrandtEichlerTrace
open RHClose.PolyaPrimeEnergyLimit
open MeasureTheory Filter RiemannHypothesis
open scoped BigOperators RealInnerProductSpace Topology

noncomputable section

/-- The Hilbert-valued cosine Gram is the sum of its cosine and sine
synthesis energies. No sign assumption on the weights is needed for equality. -/
theorem phase_synthesis_eq_gram
    {Form Tooth E : Type*} [Fintype Form]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (weight : Form → ℝ) (coeff : Form → Tooth → ℝ)
    (v : Tooth → E) (support : Finset Tooth) (phase : Tooth → ℝ) :
    harmonicSynthesisEnergy weight
        (fun a i => coeff a i * Real.cos (phase i)) v support +
      harmonicSynthesisEnergy weight
        (fun a i => coeff a i * Real.sin (phase i)) v support =
      ∑ i ∈ support, ∑ j ∈ support,
        peterssonGram weight coeff i j *
          (Real.cos (phase i - phase j) * ⟪v i, v j⟫) := by
  rw [harmonicSynthesisEnergy_eq_gram_contraction,
    harmonicSynthesisEnergy_eq_gram_contraction, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [peterssonGram, Real.cos_sub]
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  ring

/-- The phase is attached to the prime-power V label, not separately to
the raw T terms of that label. -/
def labelPhase (γ : ℝ) (i : ℕ × ℕ) : ℝ :=
  γ * Real.log ((i.1 ^ i.2 : ℕ) : ℝ)

def cosineCuspCoeff {H p : ℕ} {S : InvolutedHeckeTower H p}
    (M : HeckeEichlerMetric S) (γ : ℝ)
    (a : Fin H × Fin H) (i : ℕ × ℕ) : ℝ :=
  cuspPacketCoeff M a i * Real.cos (labelPhase γ i)

def sineCuspCoeff {H p : ℕ} {S : InvolutedHeckeTower H p}
    (M : HeckeEichlerMetric S) (γ : ℝ)
    (a : Fin H × Fin H) (i : ℕ × ℕ) : ℝ :=
  cuspPacketCoeff M a i * Real.sin (labelPhase γ i)

/-- Two weighted sums of squared L² synthesis norms on the actual cusp
matrix entries. Both use the same normalized Pólya edges and finite support. -/
def twistedCuspEnergy {H p : ℕ} {S : InvolutedHeckeTower H p}
    (M : HeckeEichlerMetric S) (s : Finset (ℕ × ℕ)) (f : ℝ → ℝ)
    (hfc : Continuous f) (hfs : HasCompactSupport f) (γ : ℝ) : ℝ :=
  let v := normalizedVEdge
    (fun i : ℕ × ℕ => primeEdgeLp f hfc hfs (i.1 ^ i.2))
  harmonicSynthesisEnergy
      (fun _ : Fin H × Fin H => 12 / ((p : ℝ) - 1))
      (cosineCuspCoeff M γ) v s +
    harmonicSynthesisEnergy
      (fun _ : Fin H × Fin H => 12 / ((p : ℝ) - 1))
      (sineCuspCoeff M γ) v s

/-- Exact connection between the actual twisted trace and positive synthesis.
No trace-law, cofinality, support or transfer premise is needed. -/
theorem twistedCuspEnergy_eq_trace
    {H p : ℕ} (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (s : Finset (ℕ × ℕ)) (f : ℝ → ℝ)
    (hfc : Continuous f) (hfs : HasCompactSupport f) (γ : ℝ) :
    twistedCuspEnergy M s f hfc hfs γ =
      twistedCuspTraceGram S M s f hfc hfs γ := by
  unfold twistedCuspEnergy cosineCuspCoeff sineCuspCoeff
  rw [phase_synthesis_eq_gram]
  unfold twistedCuspTraceGram
  dsimp only
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [cuspPacketGram_eq_trace]
  simp only [labelPhase, twistKernel, mul_sub]

/-- The actual twisted cusp trace is nonnegative at every prime level, for
every phase and every finite support, including empty support. -/
theorem twistedCuspEnergy_nonneg
    {H p : ℕ} {S : InvolutedHeckeTower H p} (M : HeckeEichlerMetric S)
    (s : Finset (ℕ × ℕ)) (f : ℝ → ℝ)
    (hfc : Continuous f) (hfs : HasCompactSupport f) (γ : ℝ) :
    0 ≤ twistedCuspEnergy M s f hfc hfs γ := by
  have hp : (1 : ℝ) < p := by exact_mod_cast S.level_prime.one_lt
  have hw : ∀ _ : Fin H × Fin H, 0 ≤ (12 : ℝ) / ((p : ℝ) - 1) := by
    intro a
    exact div_nonneg (by norm_num) (sub_nonneg.mpr hp.le)
  unfold twistedCuspEnergy
  exact add_nonneg
    (harmonicSynthesisEnergy_nonneg _ _ _ _ hw)
    (harmonicSynthesisEnergy_nonneg _ _ _ _ hw)

theorem twistedCuspTraceGram_nonneg
    {H p : ℕ} (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (s : Finset (ℕ × ℕ)) (f : ℝ → ℝ)
    (hfc : Continuous f) (hfs : HasCompactSupport f) (γ : ℝ) :
    0 ≤ twistedCuspTraceGram S M s f hfc hfs γ := by
  rw [← twistedCuspEnergy_eq_trace S M]
  exact twistedCuspEnergy_nonneg M s f hfc hfs γ

/-- The same explicit positive syntheses have the existing full prime-energy
limit. The arithmetic tower and Eichler trace law are precisely the old inputs. -/
theorem twistedCuspEnergy_tendsto_fullPrime
    {Hk pk : ℕ → ℕ} (S : ∀ k, InvolutedHeckeTower (Hk k) (pk k))
    (M : ∀ k, HeckeEichlerMetric (S k)) (hH : ∀ k, 0 < Hk k)
    (hE : ∀ k, EichlerTraceTower (S k)) (hp : Tendsto pk atTop atTop)
    (γ : ℕ → ℝ)
    {x : ℝ} (hx : 1 < x) {f : ℝ → ℝ} (hf : IsWindow x f) :
    Tendsto
      (fun k => twistedCuspEnergy (M k) (primePowerLabels (pk k)) f
        hf.smooth.continuous
        (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf) (γ k))
      atTop (nhds (fullWeightedPrimeEnergy f)) := by
  simp_rw [twistedCuspEnergy_eq_trace]
  exact twistedCuspTraceGram_tendsto_fullPrime S M hH hE hp γ hx hf

end

end RHClose.TwistedCuspSynthesis

#print axioms RHClose.TwistedCuspSynthesis.phase_synthesis_eq_gram
#print axioms RHClose.TwistedCuspSynthesis.labelPhase
#print axioms RHClose.TwistedCuspSynthesis.cosineCuspCoeff
#print axioms RHClose.TwistedCuspSynthesis.sineCuspCoeff
#print axioms RHClose.TwistedCuspSynthesis.twistedCuspEnergy
#print axioms RHClose.TwistedCuspSynthesis.twistedCuspEnergy_eq_trace
#print axioms RHClose.TwistedCuspSynthesis.twistedCuspEnergy_nonneg
#print axioms RHClose.TwistedCuspSynthesis.twistedCuspTraceGram_nonneg
#print axioms RHClose.TwistedCuspSynthesis.twistedCuspEnergy_tendsto_fullPrime
