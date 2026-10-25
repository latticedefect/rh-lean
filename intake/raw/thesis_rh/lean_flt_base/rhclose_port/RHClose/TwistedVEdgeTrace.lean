import RHClose.BrandtVEdgeTrace
import RHClose.HopfPhasePrimeWave
import RHClose.BrandtVPhotonSplit

/-!+# The full Pólya prime-energy limit with the Hopf twist retained

The relative phase of two prime-power hops is a cosine Gram multiplier.
It equals one on the diagonal and has absolute value at most one. Thus the
existing V-basis mass identity is unchanged, and the existing rapid-tail
class-error estimate applies uniformly even to a level-dependent phase.

The tower and Eichler trace law remain explicit inputs. These are the actual
Pólya L2 edge coefficients, not the moving Householder horizon coefficients.
This module proves the prime-energy limit, not the variance or Lévy limit
for that same packet, and does not prove RH.
-/

namespace RHClose.TwistedVEdgeTrace

open Filter MeasureTheory Complex
open RiemannHypothesis
open RHClose.InvoluteQToP RHClose.BrandtEichlerTrace
open RHClose.BrandtAllPrimePowerV RHClose.BrandtVEdgeTrace
open RHClose.PolyaPeterssonEdge RHClose.PolyaPrimeEnergyLimit
open RHClose.PrimePowerLabelSupport RHClose.HopfPhasePrimeWave
open RHClose.BrandtVPhotonSplit RHClose.GlobalPeterssonLift
open scoped BigOperators Topology RealInnerProductSpace ComplexConjugate

noncomputable section

def twistKernel (γ : ℝ) (i j : ℕ × ℕ) : ℝ :=
  Real.cos (γ * (Real.log ((i.1 ^ i.2 : ℕ) : ℝ) -
    Real.log ((j.1 ^ j.2 : ℕ) : ℝ)))

theorem twistKernel_eq_phaseProduct (γ : ℝ) (i j : ℕ × ℕ) :
    twistKernel γ i j =
      (toothPhase (i.1 ^ i.2) γ * conj (toothPhase (j.1 ^ j.2) γ)).re :=
  (toothPhase_pair_re_cos _ _ _).symm

theorem twistKernel_self (γ : ℝ) (i : ℕ × ℕ) :
    twistKernel γ i i = 1 := by simp [twistKernel]

theorem abs_twistKernel_le (γ : ℝ) (i j : ℕ × ℕ) :
    |twistKernel γ i j| ≤ 1 := Real.abs_cos_le_one _

def twistedTraceGram {H p : ℕ} (S : InvolutedHeckeTower H p)
    (s : Finset (ℕ × ℕ)) (f : ℝ → ℝ)
    (hfc : Continuous f) (hfs : HasCompactSupport f) (γ : ℝ) : ℝ :=
  let e := fun i : ℕ × ℕ => primeEdgeLp f hfc hfs (i.1 ^ i.2)
  let v := normalizedVEdge e
  ∑ i ∈ s, ∑ j ∈ s,
    (12 / ((p : ℝ) - 1) * vTraceProduct S i.1 j.1 i.2 j.2) *
      (twistKernel γ i j * ⟪v i, v j⟫)

def twistedClassError {H p : ℕ} (S : InvolutedHeckeTower H p)
    (s : Finset (ℕ × ℕ)) (f : ℝ → ℝ)
    (hfc : Continuous f) (hfs : HasCompactSupport f) (γ : ℝ) : ℝ :=
  let e := fun i : ℕ × ℕ => primeEdgeLp f hfc hfs (i.1 ^ i.2)
  let v := normalizedVEdge e
  ∑ i ∈ s, ∑ j ∈ s,
    (twistKernel γ i j * vClassError S i.1 j.1 i.2 j.2) * ⟪v i, v j⟫

/-- The twist preserves every diagonal prime-power energy, while the full
cross-tooth arithmetic contribution remains explicit in the error. -/
theorem twistedTraceGram_eq_primeTerms_add_error
    {H p : ℕ} (S : InvolutedHeckeTower H p)
    (s : Finset (ℕ × ℕ))
    (hprime : ∀ i ∈ s, i.1.Prime)
    (hpos : ∀ i ∈ s, 1 ≤ i.2)
    (f : ℝ → ℝ) (hfc : Continuous f) (hfs : HasCompactSupport f) (γ : ℝ) :
    twistedTraceGram S s f hfc hfs γ =
      (∑ i ∈ s, fullWeightedPrimeTerm f (i.1 ^ i.2)) +
        twistedClassError S s f hfc hfs γ := by
  let e := fun i : ℕ × ℕ => primeEdgeLp f hfc hfs (i.1 ^ i.2)
  let v := normalizedVEdge e
  have hmass : ∀ i ∈ s, ∀ j ∈ s,
      (massInnerVAll i.1 j.1 i.2 j.2 : ℝ) * twistKernel γ i j =
      (massInnerVAll i.1 j.1 i.2 j.2 : ℝ) := by
    intro i hi j hj
    by_cases hij : i = j
    · subst j
      rw [twistKernel_self, mul_one]
    · have hpair : (i.1, i.2) ≠ (j.1, j.2) := by simpa only [Prod.mk.eta] using hij
      rw [massInnerVAll_zero_of_pair_ne
        (hprime i hi) (hprime j hj) (hpos i hi) (hpos j hj) hpair]
      simp
  have hsplit : twistedTraceGram S s f hfc hfs γ =
      massVHilbertGram s v + twistedClassError S s f hfc hfs γ := by
    unfold twistedTraceGram twistedClassError massVHilbertGram
    dsimp only
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [normalized_vTraceProduct_eq_mass_add_error]
    change ((massInnerVAll i.1 j.1 i.2 j.2 : ℝ) +
      vClassError S i.1 j.1 i.2 j.2) * (twistKernel γ i j * ⟪v i, v j⟫) = _
    calc
      _ = ((massInnerVAll i.1 j.1 i.2 j.2 : ℝ) * twistKernel γ i j) *
            ⟪v i, v j⟫ +
          (twistKernel γ i j * vClassError S i.1 j.1 i.2 j.2) * ⟪v i, v j⟫ := by ring
      _ = _ := by rw [hmass i hi j hj]
  rw [hsplit]
  congr 1
  exact massVHilbertGram_polyaEdges_eq_primeTerms s hprime hpos f hfc hfs

/-- The phase is allowed to vary arbitrarily with the outer level. Its
modulus-one character does not consume any rapid-tail budget. -/
theorem twistedClassError_tendsto_zero
    {Hk pk : ℕ → ℕ} (S : ∀ k, InvolutedHeckeTower (Hk k) (pk k))
    (hE : ∀ k, EichlerTraceTower (S k)) (hp : Tendsto pk atTop atTop)
    (γ : ℕ → ℝ)
    {x : ℝ} (hx : 1 < x) {f : ℝ → ℝ} (hf : IsWindow x f) :
    Tendsto
      (fun k => twistedClassError (S k) (primePowerLabels (pk k)) f
        hf.smooth.continuous
        (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf) (γ k))
      atTop (nhds 0) := by
  apply vClassError_boundedMultiplier_tendsto_zero_of_eichler_tower S hE hp
    (fun k => primePowerLabels (pk k))
  · intro k i hi
    exact (mem_primePowerLabels_iff.mp hi).2.2.1
  · intro k i hi
    exact (mem_primePowerLabels_iff.mp hi).2.2.2.2
  · intro k i hi j hj heq
    exact primePowerLabels_injective (pk k) hi hj heq
  · intro k i hi j hj
    exact abs_twistKernel_le (γ k) i j
  · exact hx
  · exact hf

/-- Complete twisted prime-energy limit, using every good prime-power
tooth below each level, on a supplied cofinal Eichler tower. No convergence
of the phase parameter itself is needed. -/
theorem twistedTraceGram_tendsto_fullPrime
    {Hk pk : ℕ → ℕ} (S : ∀ k, InvolutedHeckeTower (Hk k) (pk k))
    (hE : ∀ k, EichlerTraceTower (S k)) (hp : Tendsto pk atTop atTop)
    (γ : ℕ → ℝ)
    {x : ℝ} (hx : 1 < x) {f : ℝ → ℝ} (hf : IsWindow x f) :
    Tendsto
      (fun k => twistedTraceGram (S k) (primePowerLabels (pk k)) f
        hf.smooth.continuous
        (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf) (γ k))
      atTop (nhds (fullWeightedPrimeEnergy f)) := by
  have herror := twistedClassError_tendsto_zero S hE hp γ hx hf
  have hprime := sum_primePowerLabels_tendsto_fullPrime pk hp
    (fun k => (S k).level_prime) hx hf
  have hsum := hprime.add herror
  have heq :
      (fun k => twistedTraceGram (S k) (primePowerLabels (pk k)) f
        hf.smooth.continuous
        (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf) (γ k)) =
      (fun k => (∑ i ∈ primePowerLabels (pk k), fullWeightedPrimeTerm f (i.1 ^ i.2)) +
        twistedClassError (S k) (primePowerLabels (pk k)) f hf.smooth.continuous
          (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf) (γ k)) := by
    funext k
    apply twistedTraceGram_eq_primeTerms_add_error
    · intro i hi
      exact (mem_primePowerLabels_iff.mp hi).2.2.1
    · intro i hi
      exact (mem_primePowerLabels_iff.mp hi).2.2.2.1
  rw [heq]
  simpa only [add_zero] using hsum

/-! ## The same twist after removing the photon -/

def twistedPhotonGram (p : ℕ) (s : Finset (ℕ × ℕ)) (f : ℝ → ℝ)
    (hfc : Continuous f) (hfs : HasCompactSupport f) (γ : ℝ) : ℝ :=
  let e := fun i : ℕ × ℕ => primeEdgeLp f hfc hfs (i.1 ^ i.2)
  let v := normalizedVEdge e
  (12 / ((p : ℝ) - 1)) *
    ∑ i ∈ s, ∑ j ∈ s,
      (twistKernel γ i j * vMassNorm i * vMassNorm j) * ⟪v i, v j⟫

def twistedCuspTraceGram {H p : ℕ} (S : InvolutedHeckeTower H p)
    (M : HeckeEichlerMetric S) (s : Finset (ℕ × ℕ)) (f : ℝ → ℝ)
    (hfc : Continuous f) (hfs : HasCompactSupport f) (γ : ℝ) : ℝ :=
  let e := fun i : ℕ × ℕ => primeEdgeLp f hfc hfs (i.1 ^ i.2)
  let v := normalizedVEdge e
  ∑ i ∈ s, ∑ j ∈ s,
    (12 / ((p : ℝ) - 1) *
      Matrix.trace (cuspPacketV M i.1 i.2 * cuspPacketV M j.1 j.2)) *
      (twistKernel γ i j * ⟪v i, v j⟫)

theorem twistedTraceGram_eq_photon_add_cusp
    {H p : ℕ} (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (hH : 0 < H) (s : Finset (ℕ × ℕ))
    (hprime : ∀ i ∈ s, i.1.Prime) (hpos : ∀ i ∈ s, 1 ≤ i.2)
    (hlevel : ∀ i ∈ s, i.1 ^ i.2 < p)
    (f : ℝ → ℝ) (hfc : Continuous f) (hfs : HasCompactSupport f) (γ : ℝ) :
    twistedTraceGram S s f hfc hfs γ =
      twistedPhotonGram p s f hfc hfs γ + twistedCuspTraceGram S M s f hfc hfs γ := by
  unfold twistedTraceGram twistedPhotonGram twistedCuspTraceGram
  dsimp only
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [vTraceProduct_eq_photon_add_complement S M hH
    (hprime i hi) (hprime j hj) (hpos i hi) (hpos j hj)
    (hlevel i hi) (hlevel j hj)]
  change _ = _ + (12 / ((p : ℝ) - 1) *
    Matrix.trace (cuspPacketV M i.1 i.2 * cuspPacketV M j.1 j.2)) * _
  unfold cuspPacketV
  simp only [Prod.mk.eta]
  ring

/-- Uniform photon envelope for the twisted Hilbert edge family. -/
theorem abs_twistedPhoton_sum_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : ℕ → E) (s : Finset (ℕ × ℕ))
    (hprime : ∀ i ∈ s, i.1.Prime) (hpos : ∀ i ∈ s, 1 ≤ i.2) (γ : ℝ) :
    (let v := normalizedVEdge (fun i : ℕ × ℕ => e (i.1 ^ i.2))
     |∑ i ∈ s, ∑ j ∈ s,
       (twistKernel γ i j * vMassNorm i * vMassNorm j) * ⟪v i, v j⟫|) ≤
      (∑ i ∈ s, ((i.1 ^ i.2 : ℕ) : ℝ) ^ 5 * ‖e (i.1 ^ i.2)‖) ^ 2 := by
  let v := normalizedVEdge (fun i : ℕ × ℕ => e (i.1 ^ i.2))
  dsimp only
  have hbase := abs_error_contraction_le v s
    (fun i j => twistKernel γ i j * vMassNorm i * vMassNorm j)
  refine hbase.trans ?_
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s,
        (((i.1 ^ i.2 : ℕ) : ℝ) ^ 5 * ‖e (i.1 ^ i.2)‖) *
        (((j.1 ^ j.2 : ℕ) : ℝ) ^ 5 * ‖e (j.1 ^ j.2)‖) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      have hmi := (vMassNorm_pos (hprime i hi) (hpos i hi)).le
      have hmj := (vMassNorm_pos (hprime j hj) (hpos j hj)).le
      have hvi := norm_normalizedVEdge_le
        (fun i : ℕ × ℕ => e (i.1 ^ i.2)) (hprime i hi)
      have hvj := norm_normalizedVEdge_le
        (fun i : ℕ × ℕ => e (i.1 ^ i.2)) (hprime j hj)
      have hmpi := vMassNorm_le_pow5 (hprime i hi) (hpos i hi)
      have hmpj := vMassNorm_le_pow5 (hprime j hj) (hpos j hj)
      rw [abs_mul, abs_mul, abs_of_nonneg hmi, abs_of_nonneg hmj]
      calc
        _ ≤ (1 * ((i.1 ^ i.2 : ℕ) : ℝ) ^ 5 * ((j.1 ^ j.2 : ℕ) : ℝ) ^ 5) *
            ‖e (i.1 ^ i.2)‖ * ‖e (j.1 ^ j.2)‖ := by
          gcongr
          exact abs_twistKernel_le γ i j
        _ = _ := by ring
    _ = _ := by rw [sq, Finset.sum_mul_sum]

theorem twistedPhotonGram_tendsto_zero
    {pk : ℕ → ℕ} (hprimeLevel : ∀ k, (pk k).Prime)
    (hp : Tendsto pk atTop atTop) (γ : ℕ → ℝ)
    {x : ℝ} (hx : 1 < x) {f : ℝ → ℝ} (hf : IsWindow x f) :
    Tendsto
      (fun k => twistedPhotonGram (pk k) (primePowerLabels (pk k)) f
        hf.smooth.continuous
        (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf) (γ k))
      atTop (nhds 0) := by
  let e : ℕ → Lp ℝ 2 (volume : Measure ℝ) := fun n =>
    primeEdgeLp f hf.smooth.continuous
      (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf) n
  let w : ℕ → ℝ := fun n => (n : ℝ) ^ 5 * ‖e n‖
  have hsum : Summable w :=
    RHClose.PolyaWeightedJumpRapidTail.summable_pow5_primeEdge_norm hx hf
  let B : ℝ := ∑' n, w n
  have hnn : ∀ n, 0 ≤ w n := fun n => by dsimp [w]; positivity
  have hB0 : 0 ≤ B := tsum_nonneg hnn
  have hcast : Tendsto (fun k => (pk k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hp
  have hden : Tendsto (fun k => (pk k : ℝ) - 1) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1 : ℝ) hcast
  have hlimit : Tendsto (fun k => (12 : ℝ) / ((pk k : ℝ) - 1) * B ^ 2)
      atTop (nhds 0) := by
    simpa using (hden.const_div_atTop 12).mul_const (B ^ 2)
  refine squeeze_zero_norm (a := fun k => (12 : ℝ) / ((pk k : ℝ) - 1) * B ^ 2) ?_ hlimit
  intro k
  let s := primePowerLabels (pk k)
  have hprime : ∀ i ∈ s, i.1.Prime := by
    intro i hi
    exact (mem_primePowerLabels_iff.mp hi).2.2.1
  have hpos : ∀ i ∈ s, 1 ≤ i.2 := by
    intro i hi
    exact (mem_primePowerLabels_iff.mp hi).2.2.2.1
  have hmass : (∑ i ∈ s, w (i.1 ^ i.2)) ≤ B := by
    have himg : (∑ i ∈ s, w (i.1 ^ i.2)) =
        ∑ n ∈ s.image (fun i => i.1 ^ i.2), w n := by
      rw [Finset.sum_image (fun i hi j hj h =>
        primePowerLabels_injective (pk k) hi hj h)]
    rw [himg]
    exact hsum.sum_le_tsum _ (fun n _ => hnn n)
  have hmass0 : 0 ≤ ∑ i ∈ s, w (i.1 ^ i.2) :=
    Finset.sum_nonneg (fun i _ => hnn _)
  have hmassSq : (∑ i ∈ s, w (i.1 ^ i.2)) ^ 2 ≤ B ^ 2 := by nlinarith
  have hp1 : (1 : ℝ) < pk k := by exact_mod_cast (hprimeLevel k).one_lt
  have hfactor0 : 0 ≤ (12 : ℝ) / ((pk k : ℝ) - 1) :=
    div_nonneg (by norm_num) (sub_nonneg.mpr hp1.le)
  rw [Real.norm_eq_abs, twistedPhotonGram, abs_mul, abs_of_nonneg hfactor0]
  exact mul_le_mul_of_nonneg_left
    ((abs_twistedPhoton_sum_le e s hprime hpos (γ k)).trans hmassSq) hfactor0

/-- The complete phase-dependent, photon-free V trace Gram has the full
Pólya prime-energy limit on the supplied arithmetic tower. -/
theorem twistedCuspTraceGram_tendsto_fullPrime
    {Hk pk : ℕ → ℕ} (S : ∀ k, InvolutedHeckeTower (Hk k) (pk k))
    (M : ∀ k, HeckeEichlerMetric (S k)) (hH : ∀ k, 0 < Hk k)
    (hE : ∀ k, EichlerTraceTower (S k)) (hp : Tendsto pk atTop atTop)
    (γ : ℕ → ℝ)
    {x : ℝ} (hx : 1 < x) {f : ℝ → ℝ} (hf : IsWindow x f) :
    Tendsto
      (fun k => twistedCuspTraceGram (S k) (M k) (primePowerLabels (pk k)) f
        hf.smooth.continuous
        (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf) (γ k))
      atTop (nhds (fullWeightedPrimeEnergy f)) := by
  have hfull := twistedTraceGram_tendsto_fullPrime S hE hp γ hx hf
  have hphoton := twistedPhotonGram_tendsto_zero (fun k => (S k).level_prime) hp γ hx hf
  have hdiff := hfull.sub hphoton
  have hpoint : ∀ k, twistedTraceGram (S k) (primePowerLabels (pk k)) f
        hf.smooth.continuous
        (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf) (γ k) =
      twistedPhotonGram (pk k) (primePowerLabels (pk k)) f hf.smooth.continuous
        (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf) (γ k) +
      twistedCuspTraceGram (S k) (M k) (primePowerLabels (pk k)) f hf.smooth.continuous
        (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf) (γ k) := by
    intro k
    apply twistedTraceGram_eq_photon_add_cusp (S k) (M k) (hH k)
    · intro i hi
      exact (mem_primePowerLabels_iff.mp hi).2.2.1
    · intro i hi
      exact (mem_primePowerLabels_iff.mp hi).2.2.2.1
    · intro i hi
      exact (mem_primePowerLabels_iff.mp hi).2.2.2.2
  simpa only [hpoint, add_sub_cancel_left, sub_zero] using hdiff

end

end RHClose.TwistedVEdgeTrace

#print axioms RHClose.TwistedVEdgeTrace.twistKernel
#print axioms RHClose.TwistedVEdgeTrace.twistKernel_eq_phaseProduct
#print axioms RHClose.TwistedVEdgeTrace.twistKernel_self
#print axioms RHClose.TwistedVEdgeTrace.abs_twistKernel_le
#print axioms RHClose.TwistedVEdgeTrace.twistedTraceGram
#print axioms RHClose.TwistedVEdgeTrace.twistedClassError
#print axioms RHClose.TwistedVEdgeTrace.twistedTraceGram_eq_primeTerms_add_error
#print axioms RHClose.TwistedVEdgeTrace.twistedClassError_tendsto_zero
#print axioms RHClose.TwistedVEdgeTrace.twistedTraceGram_tendsto_fullPrime
#print axioms RHClose.TwistedVEdgeTrace.twistedPhotonGram
#print axioms RHClose.TwistedVEdgeTrace.twistedCuspTraceGram
#print axioms RHClose.TwistedVEdgeTrace.twistedTraceGram_eq_photon_add_cusp
#print axioms RHClose.TwistedVEdgeTrace.abs_twistedPhoton_sum_le
#print axioms RHClose.TwistedVEdgeTrace.twistedPhotonGram_tendsto_zero
#print axioms RHClose.TwistedVEdgeTrace.twistedCuspTraceGram_tendsto_fullPrime
