import RHClose.TwistedCuspSynthesis

/-!
# Global calculation of the conjugation pairing on the cusp V packet

The ordinary phase norm is cosine synthesis plus sine synthesis. Complex
conjugation pairs them with a minus sign, producing the sum-log kernel.
The exact mass/class/photon split and existing uniform error bounds show
that this signed pairing tends to the cosine-modulated prime-energy series.

This calculates the conjugation component. It does not insert the ramified
endpoint T_P, construct an action on the Levy component, or identify a
pairing with minus variance/8. Those must not be inferred from the norm limit.

Reuses TwistedCuspSynthesis's Hilbert Gram expansion, BrandtAllPrimePowerV's
mass orthogonality, BrandtVEdgeTrace's bounded-multiplier estimate, and
TwistedVEdgeTrace's photon limit. The corpus search covered signed pairings,
cosine-sum kernels, and modulated prime energies in RHClose, SpherePacking,
ClassicalRH, RiemannHypothesis and PrimeNumberTheoremAnd; Mathlib supplies
summable domination and convergence of partial sums.
-/

namespace RHClose.SignedCuspPairing

open RHClose.TwistedCuspSynthesis RHClose.GlobalPeterssonLift
open RHClose.TwistedVEdgeTrace RHClose.BrandtVPhotonSplit
open RHClose.BrandtVEdgeTrace RHClose.BrandtAllPrimePowerV
open RHClose.PolyaPeterssonEdge RHClose.PolyaPrimeEnergyLimit
open RHClose.PrimePowerLabelSupport RHClose.InvoluteQToP
open RHClose.BrandtEichlerTrace
open Filter MeasureTheory RiemannHypothesis
open scoped BigOperators RealInnerProductSpace Topology

noncomputable section

def signedSynthesis {Form Tooth E : Type*} [Fintype Form]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (weight : Form → ℝ) (coeff : Form → Tooth → ℝ)
    (v : Tooth → E) (s : Finset Tooth) (phase : Tooth → ℝ) : ℝ :=
  harmonicSynthesisEnergy weight (fun a i => coeff a i * Real.cos (phase i)) v s -
    harmonicSynthesisEnergy weight (fun a i => coeff a i * Real.sin (phase i)) v s

theorem signedSynthesis_eq_gram {Form Tooth E : Type*} [Fintype Form]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (weight : Form → ℝ) (coeff : Form → Tooth → ℝ)
    (v : Tooth → E) (s : Finset Tooth) (phase : Tooth → ℝ) :
    signedSynthesis weight coeff v s phase =
      ∑ i ∈ s, ∑ j ∈ s, peterssonGram weight coeff i j *
        (Real.cos (phase i + phase j) * ⟪v i, v j⟫) := by
  unfold signedSynthesis
  rw [harmonicSynthesisEnergy_eq_gram_contraction,
    harmonicSynthesisEnergy_eq_gram_contraction, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [peterssonGram, Real.cos_add]
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  ring

theorem abs_signedSynthesis_le_sum {Form Tooth E : Type*} [Fintype Form]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (weight : Form → ℝ) (coeff : Form → Tooth → ℝ)
    (v : Tooth → E) (s : Finset Tooth) (phase : Tooth → ℝ)
    (hw : ∀ a, 0 ≤ weight a) :
    |signedSynthesis weight coeff v s phase| ≤
      harmonicSynthesisEnergy weight (fun a i => coeff a i * Real.cos (phase i)) v s +
        harmonicSynthesisEnergy weight (fun a i => coeff a i * Real.sin (phase i)) v s := by
  have hc := harmonicSynthesisEnergy_nonneg weight
    (fun a i => coeff a i * Real.cos (phase i)) v s hw
  have hs := harmonicSynthesisEnergy_nonneg weight
    (fun a i => coeff a i * Real.sin (phase i)) v s hw
  unfold signedSynthesis
  rw [abs_le]
  constructor <;> linarith

def signedCusp {H p : ℕ} {S : InvolutedHeckeTower H p}
    (M : HeckeEichlerMetric S) (s : Finset (ℕ × ℕ)) (f : ℝ → ℝ)
    (hfc : Continuous f) (hfs : HasCompactSupport f) (γ : ℝ) : ℝ :=
  signedSynthesis (fun _ : Fin H × Fin H => 12 / ((p : ℝ) - 1))
    (cuspPacketCoeff M)
    (normalizedVEdge (fun i => primeEdgeLp f hfc hfs (i.1 ^ i.2))) s (labelPhase γ)

def signedPhoton (p : ℕ) (s : Finset (ℕ × ℕ)) (f : ℝ → ℝ)
    (hfc : Continuous f) (hfs : HasCompactSupport f) (γ : ℝ) : ℝ :=
  signedSynthesis (fun _ : Unit => 12 / ((p : ℝ) - 1))
    (fun _ i => vMassNorm i)
    (normalizedVEdge (fun i => primeEdgeLp f hfc hfs (i.1 ^ i.2))) s (labelPhase γ)

def signedClassError {H p : ℕ} (S : InvolutedHeckeTower H p)
    (s : Finset (ℕ × ℕ)) (f : ℝ → ℝ)
    (hfc : Continuous f) (hfs : HasCompactSupport f) (γ : ℝ) : ℝ :=
  let v := normalizedVEdge (fun i => primeEdgeLp f hfc hfs (i.1 ^ i.2))
  ∑ i ∈ s, ∑ j ∈ s,
    (Real.cos (labelPhase γ i + labelPhase γ j) * vClassError S i.1 j.1 i.2 j.2) *
      ⟪v i, v j⟫

theorem abs_signedPhoton_le_twistedPhoton (p : ℕ) (hp : 1 < p)
    (s : Finset (ℕ × ℕ)) (f : ℝ → ℝ)
    (hfc : Continuous f) (hfs : HasCompactSupport f) (γ : ℝ) :
    |signedPhoton p s f hfc hfs γ| ≤ twistedPhotonGram p s f hfc hfs γ := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have h := abs_signedSynthesis_le_sum
    (fun _ : Unit => (12 : ℝ) / ((p : ℝ) - 1)) (fun _ i => vMassNorm i)
    (normalizedVEdge (fun i => primeEdgeLp f hfc hfs (i.1 ^ i.2))) s (labelPhase γ)
    (fun _ => div_nonneg (by norm_num) (by linarith))
  rw [phase_synthesis_eq_gram] at h
  change |signedPhoton p s f hfc hfs γ| ≤ _ at h
  convert h using 1
  unfold twistedPhotonGram
  dsimp only
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [peterssonGram, Fintype.sum_unique, labelPhase, twistKernel, mul_sub]
  ring

/-- Exact signed mass/class/photon decomposition, with all cross terms. -/
theorem signedCusp_eq_diagonal_add_error_sub_photon
    {H p : ℕ} (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (hH : 0 < H) (s : Finset (ℕ × ℕ))
    (hprime : ∀ i ∈ s, i.1.Prime) (hpos : ∀ i ∈ s, 1 ≤ i.2)
    (hlevel : ∀ i ∈ s, i.1 ^ i.2 < p)
    (f : ℝ → ℝ) (hfc : Continuous f) (hfs : HasCompactSupport f) (γ : ℝ) :
    signedCusp M s f hfc hfs γ =
      (∑ i ∈ s, Real.cos (2 * labelPhase γ i) * fullWeightedPrimeTerm f (i.1 ^ i.2)) +
        signedClassError S s f hfc hfs γ - signedPhoton p s f hfc hfs γ := by
  let v := normalizedVEdge (fun i => primeEdgeLp f hfc hfs (i.1 ^ i.2))
  have hdiag : ∀ i ∈ s,
      (massInnerVAll i.1 i.1 i.2 i.2 : ℝ) * ⟪v i, v i⟫ =
        fullWeightedPrimeTerm f (i.1 ^ i.2) := by
    intro i hi
    have h := massVHilbertGram_polyaEdges_eq_primeTerms {i}
      (by intro j hj; simpa only [Finset.mem_singleton.mp hj] using hprime i hi)
      (by intro j hj; simpa only [Finset.mem_singleton.mp hj] using hpos i hi)
      f hfc hfs
    simpa only [massVHilbertGram, Finset.sum_singleton] using h
  have hmass :
      (∑ i ∈ s, ∑ j ∈ s, (massInnerVAll i.1 j.1 i.2 j.2 : ℝ) *
        (Real.cos (labelPhase γ i + labelPhase γ j) * ⟪v i, v j⟫)) =
      ∑ i ∈ s, Real.cos (2 * labelPhase γ i) * fullWeightedPrimeTerm f (i.1 ^ i.2) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_eq_single i]
    · rw [← hdiag i hi, ← two_mul]
      ring
    · intro j hj hji
      rw [massInnerVAll_zero_of_pair_ne (hprime i hi) (hprime j hj)
        (hpos i hi) (hpos j hj) (by simpa only [Prod.mk.eta] using Ne.symm hji)]
      simp
    · exact fun hn => (hn hi).elim
  rw [← hmass]
  unfold signedCusp signedPhoton signedClassError
  rw [signedSynthesis_eq_gram, signedSynthesis_eq_gram]
  dsimp only
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [cuspPacketGram_eq_trace]
  have hsplit := vTraceProduct_eq_photon_add_complement S M hH
    (hprime i hi) (hprime j hj) (hpos i hi) (hpos j hj)
    (hlevel i hi) (hlevel j hj)
  change vTraceProduct S i.1 j.1 i.2 j.2 = vMassNorm i * vMassNorm j +
    Matrix.trace (cuspPacketV M i.1 i.2 * cuspPacketV M j.1 j.2) at hsplit
  have herr := normalized_vTraceProduct_eq_mass_add_error S i.1 j.1 i.2 j.2
  simp only [peterssonGram, Fintype.sum_unique]
  linear_combination
    (Real.cos (labelPhase γ i + labelPhase γ j) * ⟪v i, v j⟫) * herr -
      ((12 : ℝ) / ((p : ℝ) - 1) *
        Real.cos (labelPhase γ i + labelPhase γ j) * ⟪v i, v j⟫) * hsplit

theorem signedClassError_tendsto_zero
    {Hk pk : ℕ → ℕ} (S : ∀ k, InvolutedHeckeTower (Hk k) (pk k))
    (hE : ∀ k, EichlerTraceTower (S k)) (hp : Tendsto pk atTop atTop)
    (γ : ℕ → ℝ) {x : ℝ} (hx : 1 < x) {f : ℝ → ℝ} (hf : IsWindow x f) :
    Tendsto (fun k => signedClassError (S k) (primePowerLabels (pk k)) f
      hf.smooth.continuous (PairGramExpansion.isWindow_hasCompactSupport hf) (γ k))
      atTop (nhds 0) := by
  apply vClassError_boundedMultiplier_tendsto_zero_of_eichler_tower S hE hp
    (fun k => primePowerLabels (pk k))
  · intro k i hi; exact (mem_primePowerLabels_iff.mp hi).2.2.1
  · intro k i hi; exact (mem_primePowerLabels_iff.mp hi).2.2.2.2
  · intro k i hi j hj hij; exact primePowerLabels_injective (pk k) hi hj hij
  · intro k i hi j hj; exact Real.abs_cos_le_one _
  · exact hx
  · exact hf

theorem signedPhoton_tendsto_zero
    {pk : ℕ → ℕ} (hp0 : ∀ k, (pk k).Prime) (hp : Tendsto pk atTop atTop)
    (γ : ℕ → ℝ) {x : ℝ} (hx : 1 < x) {f : ℝ → ℝ} (hf : IsWindow x f) :
    Tendsto (fun k => signedPhoton (pk k) (primePowerLabels (pk k)) f
      hf.smooth.continuous (PairGramExpansion.isWindow_hasCompactSupport hf) (γ k))
      atTop (nhds 0) := by
  apply squeeze_zero_norm (a := fun k => twistedPhotonGram (pk k)
    (primePowerLabels (pk k)) f hf.smooth.continuous
      (PairGramExpansion.isWindow_hasCompactSupport hf) (γ k))
  · intro k
    rw [Real.norm_eq_abs]
    exact abs_signedPhoton_le_twistedPhoton (pk k) (hp0 k).one_lt _ _ _ _ _
  · exact twistedPhotonGram_tendsto_zero hp0 hp γ hx hf

/-- Global, uniform in any moving phase: the entire signed cusp packet has
only the explicitly modulated prime diagonal left after level exhaustion. -/
theorem signedCusp_sub_diagonal_tendsto_zero
    {Hk pk : ℕ → ℕ} (S : ∀ k, InvolutedHeckeTower (Hk k) (pk k))
    (M : ∀ k, HeckeEichlerMetric (S k)) (hH : ∀ k, 0 < Hk k)
    (hE : ∀ k, EichlerTraceTower (S k)) (hp : Tendsto pk atTop atTop)
    (γ : ℕ → ℝ) {x : ℝ} (hx : 1 < x) {f : ℝ → ℝ} (hf : IsWindow x f) :
    Tendsto (fun k => signedCusp (M k) (primePowerLabels (pk k)) f
        hf.smooth.continuous (PairGramExpansion.isWindow_hasCompactSupport hf) (γ k) -
      ∑ i ∈ primePowerLabels (pk k),
        Real.cos (2 * labelPhase (γ k) i) * fullWeightedPrimeTerm f (i.1 ^ i.2))
      atTop (nhds 0) := by
  have heq : ∀ k, signedCusp (M k) (primePowerLabels (pk k)) f
      hf.smooth.continuous (PairGramExpansion.isWindow_hasCompactSupport hf) (γ k) =
      (∑ i ∈ primePowerLabels (pk k), Real.cos (2 * labelPhase (γ k) i) *
        fullWeightedPrimeTerm f (i.1 ^ i.2)) +
      signedClassError (S k) (primePowerLabels (pk k)) f hf.smooth.continuous
        (PairGramExpansion.isWindow_hasCompactSupport hf) (γ k) -
      signedPhoton (pk k) (primePowerLabels (pk k)) f hf.smooth.continuous
        (PairGramExpansion.isWindow_hasCompactSupport hf) (γ k) := by
    intro k
    apply signedCusp_eq_diagonal_add_error_sub_photon (S k) (M k) (hH k)
    · intro i hi; exact (mem_primePowerLabels_iff.mp hi).2.2.1
    · intro i hi; exact (mem_primePowerLabels_iff.mp hi).2.2.2.1
    · intro i hi; exact (mem_primePowerLabels_iff.mp hi).2.2.2.2
  have h := (signedClassError_tendsto_zero S hE hp γ hx hf).sub
    (signedPhoton_tendsto_zero (fun k => (S k).level_prime) hp γ hx hf)
  have h' := h
  simp only [sub_self] at h'
  apply h'.congr'
  filter_upwards with k
  rw [heq]
  ring

def signedPrimeTerm (γ : ℝ) (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  Real.cos (2 * γ * Real.log (n : ℝ)) * fullWeightedPrimeTerm f n

def signedPrimeEnergy (γ : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑' n, signedPrimeTerm γ f n

theorem summable_signedPrimeTerm (γ : ℝ)
    {x : ℝ} (hx : 1 < x) {f : ℝ → ℝ} (hf : IsWindow x f) :
    Summable (signedPrimeTerm γ f) := by
  apply Summable.of_norm_bounded (summable_fullWeightedPrimeTerm hx hf)
  intro n
  rw [signedPrimeTerm, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (fullWeightedPrimeTerm_nonneg f n)]
  exact mul_le_of_le_one_left (fullWeightedPrimeTerm_nonneg f n) (Real.abs_cos_le_one _)

theorem signed_diagonal_eq_range (p : ℕ) (hp : 0 < p) (γ : ℝ) (f : ℝ → ℝ) :
    (∑ i ∈ primePowerLabels p, Real.cos (2 * labelPhase γ i) *
      fullWeightedPrimeTerm f (i.1 ^ i.2)) =
      ∑ n ∈ Finset.range p, signedPrimeTerm γ f n := by
  classical
  have hrange : Finset.range p = insert 0 (Finset.Ico 1 p) := by
    ext n
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hzero : signedPrimeTerm γ f 0 = 0 := by
    simp [signedPrimeTerm, fullWeightedPrimeTerm]
  rw [hrange, Finset.sum_insert (by simp), hzero, zero_add]
  have hreindex : (∑ i ∈ primePowerLabels p, signedPrimeTerm γ f (i.1 ^ i.2)) =
      ∑ n ∈ (Finset.Ico 1 p).filter IsPrimePow, signedPrimeTerm γ f n := by
    rw [← image_primePowerLabels_eq_filter, Finset.sum_image
      (fun i hi j hj h => primePowerLabels_injective p hi hj h)]
  calc
    _ = ∑ i ∈ primePowerLabels p, signedPrimeTerm γ f (i.1 ^ i.2) := by
      simp only [signedPrimeTerm, labelPhase, mul_assoc]
    _ = _ := hreindex
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n hn
      by_cases hpp : IsPrimePow n
      · simp [hpp]
      · have hΛ := ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp
        simp [hpp, signedPrimeTerm, fullWeightedPrimeTerm, hΛ]

/-- The explicit global signed limit for a fixed phase. It is the cosine
transform of the prime-energy distribution, not a variance identification. -/
theorem signedCusp_tendsto_signedPrimeEnergy
    {Hk pk : ℕ → ℕ} (S : ∀ k, InvolutedHeckeTower (Hk k) (pk k))
    (M : ∀ k, HeckeEichlerMetric (S k)) (hH : ∀ k, 0 < Hk k)
    (hE : ∀ k, EichlerTraceTower (S k)) (hp : Tendsto pk atTop atTop)
    (γ : ℝ) {x : ℝ} (hx : 1 < x) {f : ℝ → ℝ} (hf : IsWindow x f) :
    Tendsto (fun k => signedCusp (M k) (primePowerLabels (pk k)) f
      hf.smooth.continuous (PairGramExpansion.isWindow_hasCompactSupport hf) γ)
      atTop (nhds (signedPrimeEnergy γ f)) := by
  have hdiag := ((summable_signedPrimeTerm γ hx hf).hasSum.tendsto_sum_nat).comp hp
  have hdiff := signedCusp_sub_diagonal_tendsto_zero S M hH hE hp (fun _ => γ) hx hf
  simp_rw [signed_diagonal_eq_range _ (S _).level_prime.pos] at hdiff
  simpa only [Function.comp_apply, sub_add_cancel, zero_add, signedPrimeEnergy]
    using hdiff.add hdiag

theorem signedPrimeEnergy_zero (f : ℝ → ℝ) :
    signedPrimeEnergy 0 f = fullWeightedPrimeEnergy f := by
  simp [signedPrimeEnergy, signedPrimeTerm, fullWeightedPrimeEnergy]

end
end RHClose.SignedCuspPairing

#print axioms RHClose.SignedCuspPairing.signedSynthesis
#print axioms RHClose.SignedCuspPairing.signedSynthesis_eq_gram
#print axioms RHClose.SignedCuspPairing.abs_signedSynthesis_le_sum
#print axioms RHClose.SignedCuspPairing.signedCusp
#print axioms RHClose.SignedCuspPairing.signedPhoton
#print axioms RHClose.SignedCuspPairing.signedClassError
#print axioms RHClose.SignedCuspPairing.abs_signedPhoton_le_twistedPhoton
#print axioms RHClose.SignedCuspPairing.signedCusp_eq_diagonal_add_error_sub_photon
#print axioms RHClose.SignedCuspPairing.signedClassError_tendsto_zero
#print axioms RHClose.SignedCuspPairing.signedPhoton_tendsto_zero
#print axioms RHClose.SignedCuspPairing.signedCusp_sub_diagonal_tendsto_zero
#print axioms RHClose.SignedCuspPairing.signedPrimeTerm
#print axioms RHClose.SignedCuspPairing.signedPrimeEnergy
#print axioms RHClose.SignedCuspPairing.summable_signedPrimeTerm
#print axioms RHClose.SignedCuspPairing.signed_diagonal_eq_range
#print axioms RHClose.SignedCuspPairing.signedCusp_tendsto_signedPrimeEnergy
#print axioms RHClose.SignedCuspPairing.signedPrimeEnergy_zero
