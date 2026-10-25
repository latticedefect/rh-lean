import RHClose.BrandtVEdgeTrace
import RHClose.JacquetLanglandsAdelicLift
import RHClose.GlobalPeterssonLift

/-!
# Brandt V packet synthesis

The finite normalized V trace Gram is an actual vector-valued Petersson
synthesis: the packet coordinates are entries of the canonically normalized
Hecke matrices. This is a finite change of coordinates, not an arithmetic
Jacquet--Langlands theorem or a terminal RH estimate.
-/

namespace RHClose.BrandtVPacketSynthesis

open Matrix RHClose.InvoluteQToP RHClose.InvolutedBornWave
open RHClose.BrandtVEdgeTrace RHClose.JacquetLanglandsAdelicLift
open RHClose.GlobalPeterssonLift
open RHClose.PolyaPeterssonEdge RHClose.PrimePowerLabelSupport
open RHClose.PolyaPrimeEnergyLimit RHClose.BrandtEichlerTrace
open RHClose.BrandtAllPrimePowerV
open MeasureTheory Filter RiemannHypothesis
open scoped BigOperators RealInnerProductSpace

noncomputable section

variable {H p : ℕ} (S : InvolutedHeckeTower H p)
  (M : HeckeEichlerMetric S)

/-- The real symmetric packet matrix for a Plancherel prime-power tooth. -/
def packetV (q a : ℕ) : Matrix (Fin H) (Fin H) ℝ :=
  if a = 1 then (canonicalNormalizedHeckeLift S M).adelicHecke q
  else (canonicalNormalizedHeckeLift S M).adelicHecke (q ^ a) -
    (canonicalNormalizedHeckeLift S M).adelicHecke (q ^ (a - 2))

theorem packetV_transpose (q a : ℕ) : (packetV S M q a)ᵀ = packetV S M q a := by
  by_cases ha : a = 1
  · simp [packetV, ha, canonicalNormalizedHeckeLift_adjoint]
  · simp [packetV, ha, Matrix.transpose_sub, canonicalNormalizedHeckeLift_adjoint]

theorem packetV_eq_conj (q a : ℕ) :
    packetV S M q a = eichlerNormalization M * vHeckeMatrix S q a *
      eichlerDenormalization M := by
  by_cases ha : a = 1
  · simp [packetV, vHeckeMatrix, ha, canonicalNormalizedHeckeLift]
  · simp [packetV, vHeckeMatrix, ha, canonicalNormalizedHeckeLift,
      Matrix.mul_sub, Matrix.sub_mul]

theorem trace_packetV_mul (q r a b : ℕ) :
    Matrix.trace (packetV S M q a * packetV S M r b) =
      vTraceProduct S q r a b := by
  rw [packetV_eq_conj, packetV_eq_conj, vTraceProduct_eq_trace_mul]
  have hprod :
      (eichlerNormalization M * vHeckeMatrix S q a * eichlerDenormalization M) *
          (eichlerNormalization M * vHeckeMatrix S r b * eichlerDenormalization M) =
        eichlerNormalization M *
          (vHeckeMatrix S q a * vHeckeMatrix S r b) *
          eichlerDenormalization M := by
    calc
      _ = eichlerNormalization M * vHeckeMatrix S q a *
            (eichlerDenormalization M * eichlerNormalization M) *
            vHeckeMatrix S r b * eichlerDenormalization M := by
              simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [eichlerDenormalization_mul_normalization M]
        simp only [mul_one, Matrix.mul_assoc]
  rw [hprod]
  calc
    Matrix.trace (eichlerNormalization M *
        (vHeckeMatrix S q a * vHeckeMatrix S r b) *
        eichlerDenormalization M) =
      Matrix.trace (eichlerDenormalization M *
        (eichlerNormalization M *
          (vHeckeMatrix S q a * vHeckeMatrix S r b))) :=
            Matrix.trace_mul_comm _ _
    _ = _ := by
      rw [← Matrix.mul_assoc, eichlerDenormalization_mul_normalization M]
      simp

theorem trace_mul_eq_entryGram
    (A B : Matrix (Fin H) (Fin H) ℝ) (hB : Bᵀ = B) :
    Matrix.trace (A * B) =
      ∑ ij : Fin H × Fin H, A ij.1 ij.2 * B ij.1 ij.2 := by
  classical
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [← Finset.univ_product_univ, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hsym := congrArg (fun X : Matrix (Fin H) (Fin H) ℝ => X i j) hB
  simpa [Matrix.transpose_apply] using congrArg (fun x : ℝ => A i j * x) hsym

/-- Matrix entries of the actual normalized V operators, with the trace
normalization carried by the packet weight. -/
def packetCoeff (ij : Fin H × Fin H) (qa : ℕ × ℕ) : ℝ :=
  packetV S M qa.1 qa.2 ij.1 ij.2

theorem packetGram_eq_vTraceProduct (qa rb : ℕ × ℕ) :
    peterssonGram (fun _ : Fin H × Fin H => 12 / ((p : ℝ) - 1))
      (packetCoeff S M) qa rb =
      12 / ((p : ℝ) - 1) *
        vTraceProduct S qa.1 rb.1 qa.2 rb.2 := by
  classical
  unfold peterssonGram packetCoeff
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  rw [← trace_mul_eq_entryGram
    (packetV S M qa.1 qa.2) (packetV S M rb.1 rb.2)
    (packetV_transpose S M rb.1 rb.2)]
  exact trace_packetV_mul S M qa.1 rb.1 qa.2 rb.2

/-- The finite V trace Gram is exactly a Hilbert-valued synthesis energy in
the entries of the canonical Eichler-normalized operators. -/
theorem packetEnergy_eq_vTraceGram
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : (ℕ × ℕ) → E) (s : Finset (ℕ × ℕ)) :
    harmonicSynthesisEnergy
        (fun _ : Fin H × Fin H => 12 / ((p : ℝ) - 1))
        (packetCoeff S M) v s =
      ∑ i ∈ s, ∑ j ∈ s,
        (12 / ((p : ℝ) - 1) *
          vTraceProduct S i.1 j.1 i.2 j.2) * ⟪v i, v j⟫ := by
  rw [harmonicSynthesisEnergy_eq_gram_contraction]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [packetGram_eq_vTraceProduct]

/-- Conditional full prime-energy convergence of the actual finite packet
synthesis. This retains every prime-power tooth and its Hilbert covariance;
the tower, Eichler trace law, and positive Eichler metric remain supplied data. -/
theorem packetEnergy_tendsto_fullPrime
    {Hk pk : ℕ → ℕ} (Sk : ∀ k, InvolutedHeckeTower (Hk k) (pk k))
    (Mk : ∀ k, HeckeEichlerMetric (Sk k))
    (hE : ∀ k, EichlerTraceTower (Sk k))
    (hp : Tendsto pk atTop atTop)
    {x : ℝ} (hx : 1 < x) {f : ℝ → ℝ} (hf : IsWindow x f) :
    Tendsto
      (fun k =>
        let e := fun i : ℕ × ℕ => primeEdgeLp f hf.smooth.continuous
          (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf)
          (i.1 ^ i.2)
        harmonicSynthesisEnergy
          (fun _ : Fin (Hk k) × Fin (Hk k) => 12 / ((pk k : ℝ) - 1))
          (packetCoeff (Sk k) (Mk k)) (normalizedVEdge e)
          (primePowerLabels (pk k)))
      atTop (nhds (fullWeightedPrimeEnergy f)) := by
  have h := normalized_vTraceGram_tendsto_fullPrime Sk hE hp hx hf
  convert h using 1
  funext k
  exact packetEnergy_eq_vTraceGram (Sk k) (Mk k) _ _

end

end RHClose.BrandtVPacketSynthesis

#print axioms RHClose.BrandtVPacketSynthesis.packetGram_eq_vTraceProduct
#print axioms RHClose.BrandtVPacketSynthesis.packetEnergy_eq_vTraceGram
#print axioms RHClose.BrandtVPacketSynthesis.packetEnergy_tendsto_fullPrime
