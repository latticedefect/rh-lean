import RHClose.MovingDoubleSumConvergence
import RHClose.TwistedVEdgeTrace
import RHClose.WardVClassBound
import RHClose.TwistedCuspSynthesis

/-!
# Moving twisted class error from fixed pairs

The arithmetic inputs are convergence at each fixed pair of prime-power
teeth and a polynomial Ward bound. The existing rapid Polya edge decay
handles the moving support and an arbitrary level-dependent Hopf phase.
-/

namespace RHClose.TwistedVFixedPairLimit

open Filter RHClose.BrandtVEdgeTrace RHClose.TwistedVEdgeTrace
open RHClose.PrimePowerLabelSupport RHClose.BrandtAllPrimePowerV
open RHClose.PolyaPeterssonEdge RHClose.MovingDoubleSumConvergence
open RHClose.InvoluteQToP RiemannHypothesis MeasureTheory
open RHClose.WardVClassBound
open RHClose.PolyaPrimeEnergyLimit
open RHClose.TwistedCuspSynthesis
open scoped BigOperators Topology RealInnerProductSpace

noncomputable section

def ValidTooth : Set (ℕ × ℕ) :=
  {i | i.1.Prime ∧ 0 < i.2}

def toothNumber (i : ℕ × ℕ) : ℕ := i.1 ^ i.2

private theorem toothNumber_injective :
    Function.Injective (fun i : ValidTooth => toothNumber i.1) := by
  intro i j h
  change i.1.1 ^ i.1.2 = j.1.1 ^ j.1.2 at h
  apply Subtype.ext
  have hip : i.1.1.Prime ∧ 0 < i.1.2 := i.2
  have hjp : j.1.1.Prime ∧ 0 < j.1.2 := j.2
  obtain ⟨hq, ha⟩ := Nat.Prime.pow_inj' hip.1 hjp.1
    (Nat.ne_of_gt hip.2) (Nat.ne_of_gt hjp.2) h
  exact Prod.ext hq ha

theorem twistedClassError_tendsto_zero_of_fixedPairs
    {Hk pk : ℕ → ℕ} (S : ∀ k, InvolutedHeckeTower (Hk k) (pk k))
    (gamma : ℕ → ℝ)
    (D : ℝ) (hD : 0 ≤ D)
    (hbound : ∀ k, ∀ i ∈ primePowerLabels (pk k),
      ∀ j ∈ primePowerLabels (pk k),
      |vClassError (S k) i.1 j.1 i.2 j.2| ≤
        D * (toothNumber i : ℝ) ^ 5 * (toothNumber j : ℝ) ^ 5)
    (hfixed : ∀ i j : ℕ × ℕ,
      i ∈ ValidTooth → j ∈ ValidTooth →
      Tendsto (fun k => vClassError (S k) i.1 j.1 i.2 j.2)
        atTop (nhds 0))
    {x : ℝ} (hx : 1 < x) {f : ℝ → ℝ} (hf : IsWindow x f) :
    Tendsto
      (fun k => twistedClassError (S k) (primePowerLabels (pk k)) f
        hf.smooth.continuous
        (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf)
        (gamma k)) atTop (nhds 0) := by
  classical
  let e : ℕ → Lp ℝ 2 (volume : Measure ℝ) := fun n =>
    primeEdgeLp f hf.smooth.continuous
      (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf) n
  let weight : ℕ → ℝ := fun n => (n : ℝ) ^ 5 * ‖e n‖
  have hsummable : Summable weight := by
    simpa only [weight, e] using
      (RHClose.PolyaWeightedJumpRapidTail.summable_pow5_primeEdge_norm hx hf)
  let W : ℕ × ℕ → ℝ :=
    ValidTooth.indicator fun i => weight (toothNumber i)
  have hWsum : Summable W := by
    have hs : Summable (fun i : ValidTooth => weight (toothNumber i.1)) :=
      hsummable.comp_injective toothNumber_injective
    exact (summable_subtype_iff_indicator (s := ValidTooth)).mp hs
  have hW0 (i : ℕ × ℕ) : 0 ≤ W i := by
    simp only [W]
    by_cases hi : i ∈ ValidTooth
    · simp only [Set.indicator_of_mem hi, weight]
      positivity
    · simp [Set.indicator_of_notMem hi]
  let v : (ℕ × ℕ) → Lp ℝ 2 (volume : Measure ℝ) :=
    normalizedVEdge (fun i => e (toothNumber i))
  let F : ℕ → (ℕ × ℕ) → (ℕ × ℕ) → ℝ := fun k i j =>
    if i ∈ ValidTooth ∧ j ∈ ValidTooth then
      (twistKernel (gamma k) i j *
        vClassError (S k) i.1 j.1 i.2 j.2) * ⟪v i, v j⟫
    else 0
  have hpoint (i j : ℕ × ℕ) : Tendsto (fun k => F k i j) atTop (nhds 0) := by
    by_cases h : i ∈ ValidTooth ∧ j ∈ ValidTooth
    · have hv := hfixed i j h.1 h.2
      have hphase : ∀ k, |twistKernel (gamma k) i j| ≤ 1 :=
        fun k => abs_twistKernel_le (gamma k) i j
      have hbound' : ∀ k, |F k i j| ≤
          |vClassError (S k) i.1 j.1 i.2 j.2| * |⟪v i, v j⟫| := by
        intro k
        simp only [F, if_pos h, abs_mul]
        have ht : |twistKernel (gamma k) i j| *
            |vClassError (S k) i.1 j.1 i.2 j.2| ≤
            |vClassError (S k) i.1 j.1 i.2 j.2| := by
          nlinarith [mul_nonneg (sub_nonneg.mpr (hphase k))
            (abs_nonneg (vClassError (S k) i.1 j.1 i.2 j.2))]
        exact mul_le_mul_of_nonneg_right
          ht (abs_nonneg _)
      apply squeeze_zero_norm (a := fun k =>
        |vClassError (S k) i.1 j.1 i.2 j.2| * |⟪v i, v j⟫|)
      · intro k
        simpa only [Real.norm_eq_abs] using hbound' k
      · simpa only [zero_mul] using
          (tendsto_zero_iff_norm_tendsto_zero.mp hv).mul_const |⟪v i, v j⟫|
    · simpa only [F, if_neg h] using tendsto_const_nhds
  have hmajor (k : ℕ) (i : ℕ × ℕ) (hi : i ∈ primePowerLabels (pk k))
      (j : ℕ × ℕ) (hj : j ∈ primePowerLabels (pk k)) :
      |F k i j| ≤ D * W i * W j := by
    have hvi : ‖v i‖ ≤ ‖e (toothNumber i)‖ :=
      norm_normalizedVEdge_le (fun i => e (toothNumber i))
        (mem_primePowerLabels_iff.mp hi).2.2.1
    have hvj : ‖v j‖ ≤ ‖e (toothNumber j)‖ :=
      norm_normalizedVEdge_le (fun i => e (toothNumber i))
        (mem_primePowerLabels_iff.mp hj).2.2.1
    have hvalidi : i ∈ ValidTooth :=
      ⟨(mem_primePowerLabels_iff.mp hi).2.2.1,
        (mem_primePowerLabels_iff.mp hi).2.2.2.1⟩
    have hvalidj : j ∈ ValidTooth :=
      ⟨(mem_primePowerLabels_iff.mp hj).2.2.1,
        (mem_primePowerLabels_iff.mp hj).2.2.2.1⟩
    have hinner : |⟪v i, v j⟫| ≤ ‖e (toothNumber i)‖ * ‖e (toothNumber j)‖ := by
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul hvi hvj (norm_nonneg _) (norm_nonneg _))
    have herr := hbound k i hi j hj
    have hphase := abs_twistKernel_le (gamma k) i j
    have hvalid : i ∈ ValidTooth ∧ j ∈ ValidTooth := ⟨hvalidi, hvalidj⟩
    simp only [W, Set.indicator_of_mem hvalidi,
      Set.indicator_of_mem hvalidj, weight] at ⊢
    simp only [F, if_pos hvalid, abs_mul] at ⊢
    calc
      |twistKernel (gamma k) i j| *
          |vClassError (S k) i.1 j.1 i.2 j.2| * |⟪v i, v j⟫| ≤
          |vClassError (S k) i.1 j.1 i.2 j.2| * |⟪v i, v j⟫| := by
            have ht : |twistKernel (gamma k) i j| *
                |vClassError (S k) i.1 j.1 i.2 j.2| ≤
                |vClassError (S k) i.1 j.1 i.2 j.2| := by
              nlinarith [mul_nonneg (sub_nonneg.mpr hphase)
                (abs_nonneg (vClassError (S k) i.1 j.1 i.2 j.2))]
            exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)
      _ ≤ (D * (toothNumber i : ℝ) ^ 5 * (toothNumber j : ℝ) ^ 5) *
          (‖e (toothNumber i)‖ * ‖e (toothNumber j)‖) := by
            gcongr
      _ = _ := by ring
  have hsum := tendsto_moving_double_sum_zero
    (primePowerLabels ∘ pk) F W hWsum hW0 D hD hpoint hmajor
  have heq (k : ℕ) :
      (∑ i ∈ primePowerLabels (pk k),
        ∑ j ∈ primePowerLabels (pk k), F k i j) =
      twistedClassError (S k) (primePowerLabels (pk k)) f
        hf.smooth.continuous
        (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf)
        (gamma k) := by
    unfold twistedClassError
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    have hvalidi : i ∈ ValidTooth :=
      ⟨(mem_primePowerLabels_iff.mp hi).2.2.1,
        (mem_primePowerLabels_iff.mp hi).2.2.2.1⟩
    have hvalidj : j ∈ ValidTooth :=
      ⟨(mem_primePowerLabels_iff.mp hj).2.2.1,
        (mem_primePowerLabels_iff.mp hj).2.2.2.1⟩
    simp [F, hvalidi, hvalidj, v, e, toothNumber]
  simpa only [Function.comp_apply, heq] using hsum

/-- The uniform moving-tail bound follows from the tower's Ward laws and a
normalized rank bound. Thus only fixed-pair convergence remains arithmetic. -/
theorem twistedClassError_tendsto_zero_of_fixedPairs_rank
    {Hk pk : ℕ → ℕ} (S : ∀ k, InvolutedHeckeTower (Hk k) (pk k))
    (gamma : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hRank : ∀ k, (12 / ((pk k : ℝ) - 1)) * Hk k ≤ C)
    (hfixed : ∀ i j : ℕ × ℕ,
      i ∈ ValidTooth → j ∈ ValidTooth →
      Tendsto (fun k => vClassError (S k) i.1 j.1 i.2 j.2)
        atTop (nhds 0))
    {x : ℝ} (hx : 1 < x) {f : ℝ → ℝ} (hf : IsWindow x f) :
    Tendsto
      (fun k => twistedClassError (S k) (primePowerLabels (pk k)) f
        hf.smooth.continuous
        (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf)
        (gamma k)) atTop (nhds 0) := by
  apply twistedClassError_tendsto_zero_of_fixedPairs S gamma
    (4 * C + 2) (by linarith) ?_ hfixed hx hf
  intro k i hi j hj
  have hi' := mem_primePowerLabels_iff.mp hi
  have hj' := mem_primePowerLabels_iff.mp hj
  have hi1 : 1 ≤ i.2 := hi'.2.2.2.1
  have hj1 : 1 ≤ j.2 := hj'.2.2.2.1
  have hbase := vClassError_bound (S k)
    hi'.2.2.1 hj'.2.2.1 hi1 hj1
    hi'.2.2.2.2 hj'.2.2.2.2 hC (hRank k)
  have hni : (1 : ℝ) ≤ (i.1 ^ i.2 : ℕ) := by
    exact_mod_cast (one_le_pow₀ hi'.2.2.1.one_le)
  have hnj : (1 : ℝ) ≤ (j.1 ^ j.2 : ℕ) := by
    exact_mod_cast (one_le_pow₀ hj'.2.2.1.one_le)
  have hpowi : (((i.1 ^ i.2 : ℕ) : ℝ)) ^ 2 ≤
      (((i.1 ^ i.2 : ℕ) : ℝ)) ^ 5 :=
    pow_le_pow_right₀ hni (by omega)
  have hpowj : (((j.1 ^ j.2 : ℕ) : ℝ)) ^ 2 ≤
      (((j.1 ^ j.2 : ℕ) : ℝ)) ^ 5 :=
    pow_le_pow_right₀ hnj (by omega)
  change |vClassError (S k) i.1 j.1 i.2 j.2| ≤
    (4 * C + 2) * (((i.1 ^ i.2 : ℕ) : ℝ)) ^ 5 *
      (((j.1 ^ j.2 : ℕ) : ℝ)) ^ 5
  calc
    _ ≤ (4 * C + 2) * (((i.1 ^ i.2 : ℕ) : ℝ)) ^ 2 *
        (((j.1 ^ j.2 : ℕ) : ℝ)) ^ 2 := by simpa only [Nat.cast_pow] using hbase
    _ ≤ _ := by gcongr

/-- The complete twisted trace Gram now reaches the Pólya prime energy
using fixed-pair arithmetic limits and the Ward/rank bound. -/
theorem twistedTraceGram_tendsto_fullPrime_of_fixedPairs_rank
    {Hk pk : ℕ → ℕ} (S : ∀ k, InvolutedHeckeTower (Hk k) (pk k))
    (hp : Tendsto pk atTop atTop)
    (gamma : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hRank : ∀ k, (12 / ((pk k : ℝ) - 1)) * Hk k ≤ C)
    (hfixed : ∀ i j : ℕ × ℕ,
      i ∈ ValidTooth → j ∈ ValidTooth →
      Tendsto (fun k => vClassError (S k) i.1 j.1 i.2 j.2)
        atTop (nhds 0))
    {x : ℝ} (hx : 1 < x) {f : ℝ → ℝ} (hf : IsWindow x f) :
    Tendsto
      (fun k => twistedTraceGram (S k) (primePowerLabels (pk k)) f
        hf.smooth.continuous
        (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf)
        (gamma k)) atTop (nhds (fullWeightedPrimeEnergy f)) := by
  have herror := twistedClassError_tendsto_zero_of_fixedPairs_rank
    S gamma C hC hRank hfixed hx hf
  have hprime := sum_primePowerLabels_tendsto_fullPrime pk hp
    (fun k => (S k).level_prime) hx hf
  have hsum := hprime.add herror
  have heq :
      (fun k => twistedTraceGram (S k) (primePowerLabels (pk k)) f
        hf.smooth.continuous
        (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf) (gamma k)) =
      (fun k => (∑ i ∈ primePowerLabels (pk k),
          fullWeightedPrimeTerm f (i.1 ^ i.2)) +
        twistedClassError (S k) (primePowerLabels (pk k)) f
          hf.smooth.continuous
          (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf)
          (gamma k)) := by
    funext k
    apply twistedTraceGram_eq_primeTerms_add_error
    · intro i hi
      exact (mem_primePowerLabels_iff.mp hi).2.2.1
    · intro i hi
      exact (mem_primePowerLabels_iff.mp hi).2.2.2.1
  rw [heq]
  simpa only [add_zero] using hsum

/-- Photon clipping preserves that limit: the photon contraction already
vanishes by the earlier rapid-tail theorem, independently of Eichler trace. -/
theorem twistedCuspTraceGram_tendsto_fullPrime_of_fixedPairs_rank
    {Hk pk : ℕ → ℕ} (S : ∀ k, InvolutedHeckeTower (Hk k) (pk k))
    (M : ∀ k, HeckeEichlerMetric (S k)) (hH : ∀ k, 0 < Hk k)
    (hp : Tendsto pk atTop atTop)
    (gamma : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hRank : ∀ k, (12 / ((pk k : ℝ) - 1)) * Hk k ≤ C)
    (hfixed : ∀ i j : ℕ × ℕ,
      i ∈ ValidTooth → j ∈ ValidTooth →
      Tendsto (fun k => vClassError (S k) i.1 j.1 i.2 j.2)
        atTop (nhds 0))
    {x : ℝ} (hx : 1 < x) {f : ℝ → ℝ} (hf : IsWindow x f) :
    Tendsto
      (fun k => twistedCuspTraceGram (S k) (M k) (primePowerLabels (pk k)) f
        hf.smooth.continuous
        (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf)
        (gamma k)) atTop (nhds (fullWeightedPrimeEnergy f)) := by
  have hfull := twistedTraceGram_tendsto_fullPrime_of_fixedPairs_rank
    S hp gamma C hC hRank hfixed hx hf
  have hphoton := twistedPhotonGram_tendsto_zero
    (fun k => (S k).level_prime) hp gamma hx hf
  have hdiff := hfull.sub hphoton
  have hpoint : ∀ k,
      twistedTraceGram (S k) (primePowerLabels (pk k)) f
        hf.smooth.continuous
        (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf) (gamma k) =
      twistedPhotonGram (pk k) (primePowerLabels (pk k)) f
        hf.smooth.continuous
        (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf) (gamma k) +
      twistedCuspTraceGram (S k) (M k) (primePowerLabels (pk k)) f
        hf.smooth.continuous
        (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf) (gamma k) := by
    intro k
    apply twistedTraceGram_eq_photon_add_cusp (S k) (M k) (hH k)
    · intro i hi
      exact (mem_primePowerLabels_iff.mp hi).2.2.1
    · intro i hi
      exact (mem_primePowerLabels_iff.mp hi).2.2.2.1
    · intro i hi
      exact (mem_primePowerLabels_iff.mp hi).2.2.2.2
  simpa only [hpoint, add_sub_cancel_left, sub_zero] using hdiff

/-- The two concrete positive Hilbert syntheses inherit the same limit
under fixed-pair arithmetic convergence and Ward/rank domination. -/
theorem twistedCuspEnergy_tendsto_fullPrime_of_fixedPairs_rank
    {Hk pk : ℕ → ℕ} (S : ∀ k, InvolutedHeckeTower (Hk k) (pk k))
    (M : ∀ k, HeckeEichlerMetric (S k)) (hH : ∀ k, 0 < Hk k)
    (hp : Tendsto pk atTop atTop)
    (gamma : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hRank : ∀ k, (12 / ((pk k : ℝ) - 1)) * Hk k ≤ C)
    (hfixed : ∀ i j : ℕ × ℕ,
      i ∈ ValidTooth → j ∈ ValidTooth →
      Tendsto (fun k => vClassError (S k) i.1 j.1 i.2 j.2)
        atTop (nhds 0))
    {x : ℝ} (hx : 1 < x) {f : ℝ → ℝ} (hf : IsWindow x f) :
    Tendsto
      (fun k => twistedCuspEnergy (M k) (primePowerLabels (pk k)) f
        hf.smooth.continuous
        (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf)
        (gamma k)) atTop (nhds (fullWeightedPrimeEnergy f)) := by
  simp_rw [twistedCuspEnergy_eq_trace]
  exact twistedCuspTraceGram_tendsto_fullPrime_of_fixedPairs_rank
    S M hH hp gamma C hC hRank hfixed hx hf

end
end RHClose.TwistedVFixedPairLimit

#print axioms RHClose.TwistedVFixedPairLimit.twistedClassError_tendsto_zero_of_fixedPairs
#print axioms RHClose.TwistedVFixedPairLimit.twistedClassError_tendsto_zero_of_fixedPairs_rank
#print axioms RHClose.TwistedVFixedPairLimit.twistedTraceGram_tendsto_fullPrime_of_fixedPairs_rank
#print axioms RHClose.TwistedVFixedPairLimit.twistedCuspTraceGram_tendsto_fullPrime_of_fixedPairs_rank
#print axioms RHClose.TwistedVFixedPairLimit.twistedCuspEnergy_tendsto_fullPrime_of_fixedPairs_rank
