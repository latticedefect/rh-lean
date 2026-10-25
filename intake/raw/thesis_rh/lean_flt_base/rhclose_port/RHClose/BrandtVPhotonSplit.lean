import RHClose.BrandtVPhoton

/-!
# Rank-one photon split of finite matrix trace products

This file separates a shared unit eigenline from a product trace. The
resulting complement is an actual matrix remainder, not an arbitrary scalar
called a cusp term. Instantiation on the Brandt V packet follows from the
common photon eigenline and a nonzero class-set carrier.
-/

namespace RHClose.BrandtVPhotonSplit

open Matrix RHClose.BrandtVPhoton
open RHClose.InvoluteQToP RHClose.BrandtAllPrimePowerV
open RHClose.BrandtVPacketSynthesis
open RHClose.BrandtVEdgeTrace
open RHClose.GlobalPeterssonLift
open RHClose.PrimePowerLabelSupport RHClose.PolyaPeterssonEdge
open MeasureTheory Filter RiemannHypothesis
open scoped BigOperators RealInnerProductSpace Topology

noncomputable section

variable {H : ℕ}

/-- Orthogonal rank-one projector for a unit real vector. -/
def photonProjector (u : Fin H → ℝ) : Matrix (Fin H) (Fin H) ℝ :=
  Matrix.vecMulVec u u

theorem photonProjector_sq (u : Fin H → ℝ) (hu : u ⬝ᵥ u = 1) :
    photonProjector u * photonProjector u = photonProjector u := by
  unfold photonProjector
  rw [Matrix.vecMulVec_mul_vecMulVec, hu]
  simp

theorem trace_photonProjector (u : Fin H → ℝ) (hu : u ⬝ᵥ u = 1) :
    Matrix.trace (photonProjector u) = 1 := by
  simpa [photonProjector] using hu

theorem mul_photonProjector_of_eigen
    (u : Fin H → ℝ) (A : Matrix (Fin H) (Fin H) ℝ) (α : ℝ)
    (hAu : A *ᵥ u = α • u) :
    A * photonProjector u = α • photonProjector u := by
  unfold photonProjector
  rw [Matrix.mul_vecMulVec, hAu, Matrix.smul_vecMulVec]

/-- Exact trace split for two matrices with the same unit eigenline. -/
theorem trace_mul_eq_photon_add_complement
    (u : Fin H → ℝ) (hu : u ⬝ᵥ u = 1)
    (A B : Matrix (Fin H) (Fin H) ℝ) (α β : ℝ)
    (hAu : A *ᵥ u = α • u) (hBu : B *ᵥ u = β • u) :
    Matrix.trace (A * B) = α * β +
      Matrix.trace ((A - α • photonProjector u) *
        (B - β • photonProjector u)) := by
  let P := photonProjector u
  have hP : P * P = P := photonProjector_sq u hu
  have htrP : Matrix.trace P = 1 := trace_photonProjector u hu
  have hAP : A * P = α • P := mul_photonProjector_of_eigen u A α hAu
  have hBP : B * P = β • P := mul_photonProjector_of_eigen u B β hBu
  have htrPB : Matrix.trace (P * B) = β := by
    rw [Matrix.trace_mul_comm, hBP, Matrix.trace_smul, htrP]
    simp
  have htrAP : Matrix.trace (A * P) = α := by
    rw [hAP, Matrix.trace_smul, htrP]
    simp
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul]
  rw [show Matrix.trace (P * B) = β from htrPB,
    show Matrix.trace (A * P) = α from htrAP,
    hP, htrP]
  simp only [smul_eq_mul]
  ring

/-- The packet photon is nonzero whenever the class-set carrier is nonempty. -/
theorem packetPhoton_ne_zero {H p : ℕ} {S : InvolutedHeckeTower H p}
    (M : HeckeEichlerMetric S) (hH : 0 < H) : packetPhoton M ≠ 0 := by
  intro hzero
  have h := congrArg (fun v : Fin H → ℝ =>
    RHClose.JacquetLanglandsAdelicLift.eichlerDenormalization M *ᵥ v) hzero
  unfold packetPhoton at h
  dsimp only at h
  rw [Matrix.mulVec_mulVec,
    RHClose.JacquetLanglandsAdelicLift.eichlerDenormalization_mul_normalization M,
    Matrix.one_mulVec, Matrix.mulVec_zero] at h
  have hi := congrFun h ⟨0, hH⟩
  norm_num at hi

private theorem packetPhoton_dot_pos {H p : ℕ}
    {S : InvolutedHeckeTower H p} (M : HeckeEichlerMetric S)
    (hH : 0 < H) : 0 < packetPhoton M ⬝ᵥ packetPhoton M := by
  have h := (Matrix.dotProduct_self_star_pos_iff (v := packetPhoton M)).mpr
    (packetPhoton_ne_zero M hH)
  simpa using h

/-- The unit photon in canonical Eichler coordinates. -/
def unitPacketPhoton {H p : ℕ} {S : InvolutedHeckeTower H p}
    (M : HeckeEichlerMetric S) : Fin H → ℝ :=
  (1 / Real.sqrt (packetPhoton M ⬝ᵥ packetPhoton M)) • packetPhoton M

theorem unitPacketPhoton_dot_self {H p : ℕ}
    {S : InvolutedHeckeTower H p} (M : HeckeEichlerMetric S)
    (hH : 0 < H) :
    unitPacketPhoton M ⬝ᵥ unitPacketPhoton M = 1 := by
  let d := packetPhoton M ⬝ᵥ packetPhoton M
  have hd : 0 < d := packetPhoton_dot_pos M hH
  have hs : Real.sqrt d ≠ 0 := (Real.sqrt_pos.2 hd).ne'
  unfold unitPacketPhoton
  rw [smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul]
  rw [show packetPhoton M ⬝ᵥ packetPhoton M = d from rfl]
  calc
    (1 / Real.sqrt d) * ((1 / Real.sqrt d) * d) =
        (1 / Real.sqrt d) ^ 2 * d := by ring
    _ =
        (1 / Real.sqrt d) ^ 2 * (Real.sqrt d) ^ 2 := by
          rw [Real.sq_sqrt hd.le]
    _ = 1 := by field_simp [hs]

theorem packetV_unitPhoton_eigen {H p q a : ℕ}
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (hq : q.Prime) (ha : 1 ≤ a) (hlevel : q ^ a < p) :
    packetV S M q a *ᵥ unitPacketPhoton M =
      vMassNorm (q, a) • unitPacketPhoton M := by
  unfold unitPacketPhoton
  rw [Matrix.mulVec_smul, packetV_photon_eigen S M hq ha hlevel,
    smul_comm]

/-- Actual normalized V trace product, split into its one-dimensional
photon square and a complementary matrix trace. -/
theorem vTraceProduct_eq_photon_add_complement
    {H p q r a b : ℕ} (S : InvolutedHeckeTower H p)
    (M : HeckeEichlerMetric S) (hH : 0 < H)
    (hq : q.Prime) (hr : r.Prime) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hqa : q ^ a < p) (hrb : r ^ b < p) :
    vTraceProduct S q r a b =
      vMassNorm (q, a) * vMassNorm (r, b) +
        Matrix.trace
          ((packetV S M q a - vMassNorm (q, a) •
              photonProjector (unitPacketPhoton M)) *
           (packetV S M r b - vMassNorm (r, b) •
              photonProjector (unitPacketPhoton M))) := by
  rw [← trace_packetV_mul S M q r a b]
  exact trace_mul_eq_photon_add_complement (unitPacketPhoton M)
    (unitPacketPhoton_dot_self M hH)
    (packetV S M q a) (packetV S M r b)
    (vMassNorm (q, a)) (vMassNorm (r, b))
    (packetV_unitPhoton_eigen S M hq ha hqa)
    (packetV_unitPhoton_eigen S M hr hb hrb)

/-- The photon-free real symmetric V matrix. -/
def cuspPacketV {H p : ℕ} {S : InvolutedHeckeTower H p}
    (M : HeckeEichlerMetric S) (q a : ℕ) :
    Matrix (Fin H) (Fin H) ℝ :=
  packetV S M q a - vMassNorm (q, a) •
    photonProjector (unitPacketPhoton M)

theorem photonProjector_mulVec_unit (u : Fin H → ℝ)
    (hu : u ⬝ᵥ u = 1) :
    photonProjector u *ᵥ u = u := by
  simp [photonProjector, Matrix.vecMulVec_mulVec, hu]

/-- The complementary matrix genuinely kills the common photon vector. -/
theorem cuspPacketV_photon_zero {H p q a : ℕ}
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (hH : 0 < H) (hq : q.Prime) (ha : 1 ≤ a)
    (hlevel : q ^ a < p) :
    cuspPacketV M q a *ᵥ unitPacketPhoton M = 0 := by
  rw [cuspPacketV, Matrix.sub_mulVec,
    packetV_unitPhoton_eigen S M hq ha hlevel,
    Matrix.smul_mulVec,
    photonProjector_mulVec_unit _ (unitPacketPhoton_dot_self M hH)]
  simp

theorem cuspPacketV_transpose {H p : ℕ} {S : InvolutedHeckeTower H p}
    (M : HeckeEichlerMetric S) (q a : ℕ) :
    (cuspPacketV M q a)ᵀ = cuspPacketV M q a := by
  simp [cuspPacketV, photonProjector, Matrix.transpose_sub,
    Matrix.transpose_smul, Matrix.transpose_vecMulVec,
    packetV_transpose]

/-- Matrix-entry coefficient on the photon-free complement. -/
def cuspPacketCoeff {H p : ℕ} {S : InvolutedHeckeTower H p}
    (M : HeckeEichlerMetric S) (ij : Fin H × Fin H)
    (qa : ℕ × ℕ) : ℝ :=
  cuspPacketV M qa.1 qa.2 ij.1 ij.2

theorem cuspPacketGram_eq_trace {H p : ℕ}
    {S : InvolutedHeckeTower H p} (M : HeckeEichlerMetric S)
    (qa rb : ℕ × ℕ) :
    peterssonGram (fun _ : Fin H × Fin H => 12 / ((p : ℝ) - 1))
      (cuspPacketCoeff M) qa rb =
      12 / ((p : ℝ) - 1) *
        Matrix.trace (cuspPacketV M qa.1 qa.2 * cuspPacketV M rb.1 rb.2) := by
  classical
  unfold peterssonGram cuspPacketCoeff
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  exact (trace_mul_eq_entryGram _ _ (cuspPacketV_transpose M rb.1 rb.2)).symm

/-- The one-dimensional photon channel is itself a legitimate weighted
Hilbert-valued synthesis. -/
def photonEnergy {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p : ℕ) (v : (ℕ × ℕ) → E)
    (s : Finset (ℕ × ℕ)) : ℝ :=
  harmonicSynthesisEnergy
    (fun _ : Unit => 12 / ((p : ℝ) - 1))
    (fun _ i => vMassNorm i) v s

theorem photonEnergy_eq_normSq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p : ℕ) (v : (ℕ × ℕ) → E)
    (s : Finset (ℕ × ℕ)) :
    photonEnergy p v s = 12 / ((p : ℝ) - 1) *
      ‖∑ i ∈ s, vMassNorm i • v i‖ ^ 2 := by
  simp [photonEnergy, harmonicSynthesisEnergy, spectralSynthesis]

/-- The complete finite packet synthesis is exactly the photon synthesis
plus the photon-free matrix-entry synthesis. -/
theorem packetEnergy_eq_photon_add_cusp
    {H p : ℕ} (S : InvolutedHeckeTower H p)
    (M : HeckeEichlerMetric S) (hH : 0 < H)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : (ℕ × ℕ) → E) (s : Finset (ℕ × ℕ))
    (hprime : ∀ i ∈ s, i.1.Prime)
    (hpos : ∀ i ∈ s, 1 ≤ i.2)
    (hlevel : ∀ i ∈ s, i.1 ^ i.2 < p) :
    harmonicSynthesisEnergy
        (fun _ : Fin H × Fin H => 12 / ((p : ℝ) - 1))
        (packetCoeff S M) v s =
      photonEnergy p v s +
        harmonicSynthesisEnergy
          (fun _ : Fin H × Fin H => 12 / ((p : ℝ) - 1))
          (cuspPacketCoeff M) v s := by
  rw [packetEnergy_eq_vTraceGram S M]
  rw [harmonicSynthesisEnergy_eq_gram_contraction]
  rw [show photonEnergy p v s =
      ∑ i ∈ s, ∑ j ∈ s,
        (12 / ((p : ℝ) - 1) *
          (vMassNorm i * vMassNorm j)) * ⟪v i, v j⟫ by
        rw [photonEnergy, harmonicSynthesisEnergy_eq_gram_contraction]
        simp [peterssonGram, mul_assoc]]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [vTraceProduct_eq_photon_add_complement S M hH
    (hprime i hi) (hprime j hj) (hpos i hi) (hpos j hj)
    (hlevel i hi) (hlevel j hj)]
  rw [cuspPacketGram_eq_trace]
  simp only [cuspPacketV]
  ring

/-- The V photon eigenvalue grows far more slowly than the polynomial edge
majorant already known to be summable. -/
theorem vMassNorm_le_pow5 {q a : ℕ} (hq : q.Prime) (ha : 1 ≤ a) :
    vMassNorm (q, a) ≤ ((q ^ a : ℕ) : ℝ) ^ 5 := by
  have hqa : q ^ (a - 1) ≤ q ^ a :=
    Nat.pow_le_pow_right hq.pos (by omega)
  have hq2 : 2 ≤ q := hq.two_le
  have hqn : 2 ≤ q ^ a := hq2.trans (Nat.le_pow ha)
  have hqnR : (2 : ℝ) ≤ ((q ^ a : ℕ) : ℝ) := by exact_mod_cast hqn
  have hpow : (((q ^ a : ℕ) : ℝ)) ^ 2 ≤
      (((q ^ a : ℕ) : ℝ)) ^ 5 :=
    pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ ((q ^ a : ℕ) : ℝ))
      (by norm_num)
  have hqaR : (((q ^ (a - 1) : ℕ) : ℝ)) ≤ ((q ^ a : ℕ) : ℝ) := by
    exact_mod_cast hqa
  have hpow' : ((q : ℝ) ^ a) ^ 2 ≤ ((q : ℝ) ^ a) ^ 5 := by
    simpa only [Nat.cast_pow] using hpow
  have hqnR' : (2 : ℝ) ≤ (q : ℝ) ^ a := by
    simpa only [Nat.cast_pow] using hqnR
  have hqaR' : (q : ℝ) ^ (a - 1) ≤ (q : ℝ) ^ a := by
    simpa only [Nat.cast_pow] using hqaR
  change (q : ℝ) ^ (a - 1) + (q : ℝ) ^ a ≤ ((q ^ a : ℕ) : ℝ) ^ 5
  simp only [Nat.cast_pow]
  nlinarith [hpow', hqnR', hqaR']

/-- The photon synthesis norm is bounded by the existing weighted edge
ledger, on every finite prime-power support. -/
theorem photonSynthesis_norm_le_pow5
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : ℕ → E) (s : Finset (ℕ × ℕ))
    (hprime : ∀ i ∈ s, i.1.Prime)
    (hpos : ∀ i ∈ s, 1 ≤ i.2) :
    ‖∑ i ∈ s, vMassNorm i •
      normalizedVEdge (fun j : ℕ × ℕ => e (j.1 ^ j.2)) i‖ ≤
      ∑ i ∈ s, ((i.1 ^ i.2 : ℕ) : ℝ) ^ 5 * ‖e (i.1 ^ i.2)‖ := by
  calc
    _ ≤ ∑ i ∈ s, ‖vMassNorm i •
          normalizedVEdge (fun j : ℕ × ℕ => e (j.1 ^ j.2)) i‖ :=
        norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      have hm : 0 ≤ vMassNorm i := (vMassNorm_pos (hprime i hi) (hpos i hi)).le
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hm]
      calc
        vMassNorm i *
            ‖normalizedVEdge (fun j : ℕ × ℕ => e (j.1 ^ j.2)) i‖ ≤
          vMassNorm i * ‖e (i.1 ^ i.2)‖ :=
            mul_le_mul_of_nonneg_left
              (norm_normalizedVEdge_le _ (hprime i hi)) hm
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (vMassNorm_le_pow5 (hprime i hi) (hpos i hi)) (norm_nonneg _)

/-- On the canonical moving prime-power support, the rank-one photon
contribution vanishes. This uses the already-proved rapid Pólya edge tail,
not an extra arithmetic estimate. -/
theorem photonEnergy_tendsto_zero
    {pk : ℕ → ℕ} (hprimeLevel : ∀ k, (pk k).Prime)
    (hp : Tendsto pk atTop atTop)
    {x : ℝ} (hx : 1 < x) {f : ℝ → ℝ} (hf : IsWindow x f) :
    Tendsto
      (fun k =>
        let e := fun i : ℕ × ℕ => primeEdgeLp f hf.smooth.continuous
          (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf)
          (i.1 ^ i.2)
        photonEnergy (pk k) (normalizedVEdge e) (primePowerLabels (pk k)))
      atTop (nhds 0) := by
  let e : ℕ → Lp ℝ 2 (volume : Measure ℝ) := fun n =>
    primeEdgeLp f hf.smooth.continuous
      (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf) n
  let w : ℕ → ℝ := fun n => (n : ℝ) ^ 5 * ‖e n‖
  have hsum : Summable w :=
    RHClose.PolyaWeightedJumpRapidTail.summable_pow5_primeEdge_norm hx hf
  let B : ℝ := ∑' n : ℕ, w n
  have hnn : ∀ n, 0 ≤ w n := fun n => by dsimp [w]; positivity
  have hB0 : 0 ≤ B := tsum_nonneg hnn
  have hcast : Tendsto (fun k => (pk k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hp
  have hden : Tendsto (fun k => (pk k : ℝ) - 1) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1 : ℝ) hcast
  have hfactor : Tendsto (fun k => (12 : ℝ) / ((pk k : ℝ) - 1))
      atTop (nhds 0) := hden.const_div_atTop 12
  have hlimit : Tendsto (fun k => (12 : ℝ) / ((pk k : ℝ) - 1) * B ^ 2)
      atTop (nhds 0) := by simpa using hfactor.mul_const (B ^ 2)
  refine squeeze_zero_norm
    (a := fun k => (12 : ℝ) / ((pk k : ℝ) - 1) * B ^ 2) ?_ hlimit
  intro k
  rw [Real.norm_eq_abs]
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
  have hnorm :
      ‖∑ i ∈ s, vMassNorm i •
        normalizedVEdge (fun j : ℕ × ℕ => e (j.1 ^ j.2)) i‖ ≤ B :=
    (photonSynthesis_norm_le_pow5 e s hprime hpos).trans hmass
  have hsq :
      ‖∑ i ∈ s, vMassNorm i •
        normalizedVEdge (fun j : ℕ × ℕ => e (j.1 ^ j.2)) i‖ ^ 2 ≤ B ^ 2 := by
    nlinarith [norm_nonneg (∑ i ∈ s, vMassNorm i •
      normalizedVEdge (fun j : ℕ × ℕ => e (j.1 ^ j.2)) i)]
  have hp1 : (1 : ℝ) < pk k := by exact_mod_cast (hprimeLevel k).one_lt
  have hden0 : 0 < (pk k : ℝ) - 1 := by linarith
  have hfactor0 : 0 ≤ (12 : ℝ) / ((pk k : ℝ) - 1) := by positivity
  simpa only [s, e, photonEnergy_eq_normSq,
      abs_of_nonneg (mul_nonneg hfactor0 (sq_nonneg _))] using
    mul_le_mul_of_nonneg_left hsq hfactor0

/-- The complete photon-free V packet, on the literal moving prime-power
support, has the full Pólya prime-energy limit. The arithmetic tower, Eichler
metric and trace law remain supplied hypotheses. -/
theorem cuspPacketEnergy_tendsto_fullPrime
    {Hk pk : ℕ → ℕ} (Sk : ∀ k, InvolutedHeckeTower (Hk k) (pk k))
    (Mk : ∀ k, HeckeEichlerMetric (Sk k))
    (hH : ∀ k, 0 < Hk k)
    (hE : ∀ k, RHClose.BrandtEichlerTrace.EichlerTraceTower (Sk k))
    (hp : Tendsto pk atTop atTop)
    {x : ℝ} (hx : 1 < x) {f : ℝ → ℝ} (hf : IsWindow x f) :
    Tendsto
      (fun k =>
        let e := fun i : ℕ × ℕ => primeEdgeLp f hf.smooth.continuous
          (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf)
          (i.1 ^ i.2)
        harmonicSynthesisEnergy
          (fun _ : Fin (Hk k) × Fin (Hk k) => 12 / ((pk k : ℝ) - 1))
          (cuspPacketCoeff (Mk k)) (normalizedVEdge e)
          (primePowerLabels (pk k)))
      atTop (nhds (RHClose.PolyaPrimeEnergyLimit.fullWeightedPrimeEnergy f)) := by
  have hfull := packetEnergy_tendsto_fullPrime Sk Mk hE hp hx hf
  have hphoton := photonEnergy_tendsto_zero
    (fun k => (Sk k).level_prime) hp hx hf
  have hdiff := hfull.sub hphoton
  have hdiff' := show Tendsto _ atTop
      (nhds (RHClose.PolyaPrimeEnergyLimit.fullWeightedPrimeEnergy f)) by
        simpa only [sub_zero] using hdiff
  convert hdiff' using 1
  funext k
  let e : (ℕ × ℕ) → Lp ℝ 2 (volume : Measure ℝ) := fun i =>
    primeEdgeLp f hf.smooth.continuous
      (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf)
      (i.1 ^ i.2)
  let s := primePowerLabels (pk k)
  have hprime : ∀ i ∈ s, i.1.Prime := by
    intro i hi
    exact (mem_primePowerLabels_iff.mp hi).2.2.1
  have hpos : ∀ i ∈ s, 1 ≤ i.2 := by
    intro i hi
    exact (mem_primePowerLabels_iff.mp hi).2.2.2.1
  have hlevel : ∀ i ∈ s, i.1 ^ i.2 < pk k := by
    intro i hi
    exact (mem_primePowerLabels_iff.mp hi).2.2.2.2
  have hsplit := packetEnergy_eq_photon_add_cusp (Sk k) (Mk k) (hH k)
    (normalizedVEdge e) s hprime hpos hlevel
  dsimp [e, s] at hsplit ⊢
  linarith

end

end RHClose.BrandtVPhotonSplit

#print axioms RHClose.BrandtVPhotonSplit.trace_mul_eq_photon_add_complement
#print axioms RHClose.BrandtVPhotonSplit.vTraceProduct_eq_photon_add_complement
#print axioms RHClose.BrandtVPhotonSplit.cuspPacketV_photon_zero
#print axioms RHClose.BrandtVPhotonSplit.packetEnergy_eq_photon_add_cusp
#print axioms RHClose.BrandtVPhotonSplit.photonSynthesis_norm_le_pow5
#print axioms RHClose.BrandtVPhotonSplit.photonEnergy_tendsto_zero
#print axioms RHClose.BrandtVPhotonSplit.cuspPacketEnergy_tendsto_fullPrime
