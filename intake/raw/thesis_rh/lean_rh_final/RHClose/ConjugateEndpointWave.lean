import RHClose.HopfPhasePrimeWave

/-!
# The conjugate-linear endpoint and time reflection of the complete wave

Here the reflected variable t is the real throat coordinate. The genuine
complex spectral time z of CanonicalWickTrace is a separate variable; its
reflected pairing is checked in verification/September20KreinComplexTime.lean.

Keep the complex conjugation in time reversal. On an even window and an
endpoint-eigenvector seed with sign epsilon, the combined map sends the
complete phase wave at gamma to minus epsilon times the wave at -gamma.
The resulting pairing carries sum-log phases, whereas the ordinary norm
carries difference-log phases. All Q^e <= P terms remain inside each sum.

This is a concrete involution derived from the existing endpoint and window
reflections. It does not identify its pairing with Pólya variance or prove RH.
-/

namespace RHClose.ConjugateEndpointWave

open Complex Matrix MeasureTheory
open RHClose.InvoluteQToP RHClose.InvolutedBornWave
open RHClose.GoldenPackingLogShift RHClose.HopfPhasePrimeWave
open scoped BigOperators ComplexConjugate

noncomputable section

variable {H p : ℕ}

theorem toothPhase_conj (n : ℕ) (γ : ℝ) :
    conj (toothPhase n γ) = toothPhase n (-γ) := by
  unfold toothPhase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal,
    neg_mul, Complex.ofReal_neg]
  ring

theorem completePhaseWave_conj
    (S : InvolutedHeckeTower H p) (f : ℝ → ℝ) (psi : Fin H → ℝ)
    (γ t : ℝ) :
    (fun i => conj (completePhaseWave S f psi γ t i)) =
      completePhaseWave S f psi (-γ) t := by
  funext i
  simp only [completePhaseWave_apply, phasedCellTooth, map_sum, map_mul,
    Complex.conj_ofReal, toothPhase_conj]

theorem completePhaseWave_time_odd
    (S : InvolutedHeckeTower H p) (f : ℝ → ℝ) (hf : Function.Even f)
    (psi : Fin H → ℝ) (γ t : ℝ) :
    completePhaseWave S f psi γ (-t) = -completePhaseWave S f psi γ t := by
  funext i
  simp only [completePhaseWave_apply, phasedCellTooth, polyaLogShiftTooth_odd f hf,
    Complex.ofReal_neg, mul_neg, neg_mul, Finset.sum_neg_distrib, Pi.neg_apply]

/-- Both endpoint signs occur in the golden census; neither is discarded. -/
theorem completePhaseWave_endpoint_eigen
    (S : InvolutedHeckeTower H p) (f : ℝ → ℝ) (psi : Fin H → ℝ)
    (epsilon γ t : ℝ)
    (hepsilon : realHeckeMatrix S p *ᵥ psi = epsilon • psi) :
    complexEndpoint S *ᵥ completePhaseWave S f psi γ t =
      (epsilon : ℂ) • completePhaseWave S f psi γ t := by
  unfold completePhaseWave
  rw [Matrix.mulVec_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hvec : complexEndpoint S *ᵥ
      ((algebraMap ℝ ℂ) ∘ (realHeckeMatrix S n *ᵥ psi)) =
      (epsilon : ℂ) • ((algebraMap ℝ ℂ) ∘ (realHeckeMatrix S n *ᵥ psi)) := by
    funext i
    have hmap := RingHom.map_mulVec (algebraMap ℝ ℂ)
      (realHeckeMatrix S p) (realHeckeMatrix S n *ᵥ psi) i
    have hreal := congrFun (heckeTooth_endpoint_eigen S psi epsilon hepsilon n) i
    simpa [complexEndpoint, Function.comp_def] using hmap.symm.trans
      (congrArg (algebraMap ℝ ℂ) hreal)
  rw [Matrix.mulVec_smul, hvec, smul_comm]

theorem complexEndpoint_sq (S : InvolutedHeckeTower H p) :
    complexEndpoint S * complexEndpoint S = 1 := by
  have hreal := congrArg (Int.castRingHom ℝ).mapMatrix S.level_involution
  simp only [RingHom.mapMatrix_apply, Matrix.map_mul] at hreal
  rw [Matrix.map_one _ (Int.castRingHom ℝ).map_zero (Int.castRingHom ℝ).map_one] at hreal
  have hcomplex := congrArg (algebraMap ℝ ℂ).mapMatrix hreal
  simp only [RingHom.mapMatrix_apply, Matrix.map_mul] at hcomplex
  rw [Matrix.map_one _ (algebraMap ℝ ℂ).map_zero (algebraMap ℝ ℂ).map_one] at hcomplex
  simpa only [complexEndpoint, realHeckeMatrix] using hcomplex

theorem conj_complexEndpoint_mulVec
    (S : InvolutedHeckeTower H p) (v : Fin H → ℂ) :
    (fun i => conj ((complexEndpoint S *ᵥ v) i)) =
      complexEndpoint S *ᵥ (fun i => conj (v i)) := by
  funext i
  simp only [complexEndpoint, Matrix.mulVec, dotProduct, Matrix.map_apply,
    Complex.coe_algebraMap, map_sum, map_mul, Complex.conj_ofReal]

theorem realEndpoint_preserves_norm
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S) (v : Fin H → ℝ) :
    M.toHeckeInnerProduct.ip (realHeckeMatrix S p *ᵥ v)
      (realHeckeMatrix S p *ᵥ v) = M.toHeckeInnerProduct.ip v v := by
  have hsq : realHeckeMatrix S p * realHeckeMatrix S p = 1 := by
    have h := congrArg (Int.castRingHom ℝ).mapMatrix S.level_involution
    simp only [RingHom.mapMatrix_apply, Matrix.map_mul] at h
    rw [Matrix.map_one _ (Int.castRingHom ℝ).map_zero (Int.castRingHom ℝ).map_one] at h
    exact h
  have h := M.toHeckeInnerProduct.selfAdjoint p v (realHeckeMatrix S p *ᵥ v)
  change M.toHeckeInnerProduct.ip (realHeckeMatrix S p *ᵥ v)
      (realHeckeMatrix S p *ᵥ v) =
    M.toHeckeInnerProduct.ip v (realHeckeMatrix S p *ᵥ (realHeckeMatrix S p *ᵥ v)) at h
  rw [Matrix.mulVec_mulVec, hsq, Matrix.one_mulVec] at h
  exact h

theorem complexNorm_eq_real_imag_norms
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S) (v : Fin H → ℂ) :
    complexWeightedNormSquare (fun i => 1 / M.weight i) v =
      M.toHeckeInnerProduct.ip (fun i => (v i).re) (fun i => (v i).re) +
      M.toHeckeInnerProduct.ip (fun i => (v i).im) (fun i => (v i).im) := by
  unfold complexWeightedNormSquare HeckeEichlerMetric.toHeckeInnerProduct
  dsimp only
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.normSq_apply]
  ring

/-- The endpoint is an isometry for the same reciprocal-Eichler metric
used in the arithmetic trace, including complex amplitudes. -/
theorem complexEndpoint_preserves_norm
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S) (v : Fin H → ℂ) :
    complexWeightedNormSquare (fun i => 1 / M.weight i) (complexEndpoint S *ᵥ v) =
      complexWeightedNormSquare (fun i => 1 / M.weight i) v := by
  have hre : (fun i => (complexEndpoint S *ᵥ v) i |>.re) =
      realHeckeMatrix S p *ᵥ (fun i => (v i).re) := by
    funext i
    simp only [complexEndpoint, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Complex.coe_algebraMap, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have him : (fun i => (complexEndpoint S *ᵥ v) i |>.im) =
      realHeckeMatrix S p *ᵥ (fun i => (v i).im) := by
    funext i
    simp only [complexEndpoint, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Complex.coe_algebraMap, Complex.im_sum, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  rw [complexNorm_eq_real_imag_norms S M, hre, him,
    realEndpoint_preserves_norm S M, realEndpoint_preserves_norm S M,
    complexNorm_eq_real_imag_norms S M]

/-- Endpoint action on the class factor, conjugation and reflection on the
complex time factor. No quotient is taken before the complete sum. -/
def conjugateEndpointTime (S : InvolutedHeckeTower H p)
    (wave : ℝ → Fin H → ℂ) (t : ℝ) : Fin H → ℂ :=
  complexEndpoint S *ᵥ (fun i => conj (wave (-t) i))

/-- Conjugate-linear isometry at each reflected throat coordinate. -/
theorem conjugateEndpointTime_norm
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (wave : ℝ → Fin H → ℂ) (t : ℝ) :
    complexWeightedNormSquare (fun i => 1 / M.weight i)
        (conjugateEndpointTime S wave t) =
      complexWeightedNormSquare (fun i => 1 / M.weight i) (wave (-t)) := by
  unfold conjugateEndpointTime
  rw [complexEndpoint_preserves_norm S M]
  simp [complexWeightedNormSquare]

theorem conjugateEndpointTime_smul (S : InvolutedHeckeTower H p)
    (a : ℂ) (wave : ℝ → Fin H → ℂ) :
    conjugateEndpointTime S (a • wave) = conj a • conjugateEndpointTime S wave := by
  funext t
  unfold conjugateEndpointTime
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]
  exact Matrix.mulVec_smul (complexEndpoint S) (conj a)
    (fun i : Fin H => conj (wave (-t) i))

/-- The same operator preserves the integrated squared norm in the throat
coordinate. This uses Lebesgue reflection, with the class metric unchanged. -/
theorem integral_conjugateEndpointTime_norm
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (wave : ℝ → Fin H → ℂ) :
    (∫ t : ℝ, complexWeightedNormSquare (fun i => 1 / M.weight i)
      (conjugateEndpointTime S wave t)) =
    ∫ t : ℝ, complexWeightedNormSquare (fun i => 1 / M.weight i) (wave t) := by
  simp_rw [conjugateEndpointTime_norm S M]
  exact integral_neg_eq_self
    (fun t : ℝ => complexWeightedNormSquare (fun i => 1 / M.weight i) (wave t)) volume

theorem conjugateEndpointTime_involutive (S : InvolutedHeckeTower H p)
    (wave : ℝ → Fin H → ℂ) :
    conjugateEndpointTime S (conjugateEndpointTime S wave) = wave := by
  funext t
  unfold conjugateEndpointTime
  rw [conj_complexEndpoint_mulVec]
  simp only [neg_neg]
  rw [Matrix.mulVec_mulVec, complexEndpoint_sq, Matrix.one_mulVec]
  simp

/-- The exact endpoint/time action on every term of the Q=2,...,P wave,
including all prime powers and the ramified endpoint. -/
theorem conjugateEndpointTime_completePhaseWave
    (S : InvolutedHeckeTower H p) (f : ℝ → ℝ) (hf : Function.Even f)
    (psi : Fin H → ℝ) (epsilon γ t : ℝ)
    (hepsilon : realHeckeMatrix S p *ᵥ psi = epsilon • psi) :
    conjugateEndpointTime S (completePhaseWave S f psi γ) t =
      (-epsilon : ℂ) • completePhaseWave S f psi (-γ) t := by
  unfold conjugateEndpointTime
  rw [completePhaseWave_time_odd S f hf psi γ t]
  simp only [Pi.neg_apply, map_neg]
  change complexEndpoint S *ᵥ
      -(fun i => conj (completePhaseWave S f psi γ t i)) = _
  rw [Matrix.mulVec_neg, completePhaseWave_conj,
    completePhaseWave_endpoint_eigen S f psi epsilon (-γ) t hepsilon]
  simp

/-- The non-conjugated cross product is the product/sum-log phase channel. -/
theorem toothPhase_product_re_cos (m n : ℕ) (γ : ℝ) :
    (toothPhase m γ * toothPhase n γ).re =
      Real.cos (γ * (Real.log (m : ℝ) + Real.log (n : ℝ))) := by
  unfold toothPhase
  rw [← Complex.exp_add]
  have hz : -(Complex.I * ((γ * Real.log (m : ℝ) : ℝ) : ℂ)) -
      (Complex.I * ((γ * Real.log (n : ℝ) : ℝ) : ℂ)) =
      -Complex.I * ((γ * (Real.log (m : ℝ) + Real.log (n : ℝ)) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [← sub_eq_add_neg, hz, Complex.exp_re]
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, neg_zero, zero_mul, mul_zero, sub_zero,
    zero_add, neg_one_mul, Real.exp_zero, one_mul, Real.cos_neg]

theorem phased_real_product_re (m n : ℕ) (γ a b : ℝ) :
    (toothPhase m γ * (a : ℂ) * (toothPhase n γ * (b : ℂ))).re =
      a * b * Real.cos (γ * (Real.log (m : ℝ) + Real.log (n : ℝ))) := by
  have hprod : toothPhase m γ * (a : ℂ) * (toothPhase n γ * (b : ℂ)) =
      ((a * b : ℝ) : ℂ) * (toothPhase m γ * toothPhase n γ) := by
    push_cast
    ring
  rw [hprod, Complex.re_ofReal_mul, toothPhase_product_re_cos]

/-- The signed square channel of the entire wave carries log products.
Compare `completePhaseWave_normSq_cosGram`, which carries log ratios. -/
theorem completePhaseWave_square_re_sumLog
    (S : InvolutedHeckeTower H p) (f : ℝ → ℝ) (psi : Fin H → ℝ)
    (γ t : ℝ) (i : Fin H) :
    (completePhaseWave S f psi γ t i * completePhaseWave S f psi γ t i).re =
      ∑ m ∈ Finset.Icc 1 p, ∑ n ∈ Finset.Icc 1 p,
        (polyaLogShiftTooth f m t * (realHeckeMatrix S m *ᵥ psi) i) *
        (polyaLogShiftTooth f n t * (realHeckeMatrix S n *ᵥ psi) i) *
        Real.cos (γ * (Real.log (m : ℝ) + Real.log (n : ℝ))) := by
  rw [completePhaseWave_apply, Finset.sum_mul_sum]
  simp only [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro n _
  simpa only [phasedCellTooth, Complex.ofReal_mul, mul_assoc] using
    phased_real_product_re m n γ
      (polyaLogShiftTooth f m t * (realHeckeMatrix S m *ᵥ psi) i)
      (polyaLogShiftTooth f n t * (realHeckeMatrix S n *ᵥ psi) i)

/-- This is the actual pairing with the combined involution, including its
endpoint sign. It is not silently replaced by the unsigned norm square. -/
theorem conjugateEndpointTime_pairing
    (S : InvolutedHeckeTower H p) (f : ℝ → ℝ) (hf : Function.Even f)
    (psi : Fin H → ℝ) (epsilon γ t : ℝ) (i : Fin H)
    (hepsilon : realHeckeMatrix S p *ᵥ psi = epsilon • psi) :
    (conj (completePhaseWave S f psi γ t i) *
      conjugateEndpointTime S (completePhaseWave S f psi γ) t i).re =
      -epsilon *
        (completePhaseWave S f psi γ t i * completePhaseWave S f psi γ t i).re := by
  rw [conjugateEndpointTime_completePhaseWave S f hf psi epsilon γ t hepsilon]
  have hconj := congrFun (completePhaseWave_conj S f psi γ t) i
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← hconj]
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im]
  ring

/-- At zero Hopf frequency the wave is real. This records a normalization
check on the proposed involution pairing before any global identification. -/
theorem completePhaseWave_zero_im
    (S : InvolutedHeckeTower H p) (f : ℝ → ℝ) (psi : Fin H → ℝ)
    (t : ℝ) (i : Fin H) : (completePhaseWave S f psi 0 t i).im = 0 := by
  simp [completePhaseWave_apply, phasedCellTooth, toothPhase]

theorem conjugateEndpointTime_pairing_zero_frequency
    (S : InvolutedHeckeTower H p) (f : ℝ → ℝ) (hf : Function.Even f)
    (psi : Fin H → ℝ) (epsilon t : ℝ) (i : Fin H)
    (hepsilon : realHeckeMatrix S p *ᵥ psi = epsilon • psi) :
    (conj (completePhaseWave S f psi 0 t i) *
      conjugateEndpointTime S (completePhaseWave S f psi 0) t i).re =
      -epsilon * Complex.normSq (completePhaseWave S f psi 0 t i) := by
  rw [conjugateEndpointTime_pairing S f hf psi epsilon 0 t i hepsilon]
  simp only [Complex.mul_re, Complex.normSq_apply, completePhaseWave_zero_im,
    mul_zero, sub_zero, add_zero]

/-- Real and imaginary channels give the two positive sectors of complex
conjugation. The signed pairing is Re(z^2), not |z|^2. -/
theorem conjugation_sector_squares (z : ℂ) :
    Complex.normSq z + (z * z).re = 2 * z.re ^ 2 ∧
    Complex.normSq z - (z * z).re = 2 * z.im ^ 2 := by
  simp only [Complex.normSq_apply, Complex.mul_re]
  constructor <;> ring

end

end RHClose.ConjugateEndpointWave

#print axioms RHClose.ConjugateEndpointWave.toothPhase_conj
#print axioms RHClose.ConjugateEndpointWave.completePhaseWave_conj
#print axioms RHClose.ConjugateEndpointWave.completePhaseWave_time_odd
#print axioms RHClose.ConjugateEndpointWave.completePhaseWave_endpoint_eigen
#print axioms RHClose.ConjugateEndpointWave.complexEndpoint_sq
#print axioms RHClose.ConjugateEndpointWave.conj_complexEndpoint_mulVec
#print axioms RHClose.ConjugateEndpointWave.realEndpoint_preserves_norm
#print axioms RHClose.ConjugateEndpointWave.complexNorm_eq_real_imag_norms
#print axioms RHClose.ConjugateEndpointWave.complexEndpoint_preserves_norm
#print axioms RHClose.ConjugateEndpointWave.conjugateEndpointTime
#print axioms RHClose.ConjugateEndpointWave.conjugateEndpointTime_norm
#print axioms RHClose.ConjugateEndpointWave.conjugateEndpointTime_smul
#print axioms RHClose.ConjugateEndpointWave.integral_conjugateEndpointTime_norm
#print axioms RHClose.ConjugateEndpointWave.conjugateEndpointTime_involutive
#print axioms RHClose.ConjugateEndpointWave.conjugateEndpointTime_completePhaseWave
#print axioms RHClose.ConjugateEndpointWave.toothPhase_product_re_cos
#print axioms RHClose.ConjugateEndpointWave.phased_real_product_re
#print axioms RHClose.ConjugateEndpointWave.completePhaseWave_square_re_sumLog
#print axioms RHClose.ConjugateEndpointWave.conjugateEndpointTime_pairing
#print axioms RHClose.ConjugateEndpointWave.completePhaseWave_zero_im
#print axioms RHClose.ConjugateEndpointWave.conjugateEndpointTime_pairing_zero_frequency
#print axioms RHClose.ConjugateEndpointWave.conjugation_sector_squares
