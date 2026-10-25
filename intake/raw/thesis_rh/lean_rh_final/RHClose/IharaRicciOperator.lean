import RHClose.ComplexPrimeEndpoint
import RHClose.MovingBrandtVariance

/-!
# Ihara and Ricci act on the same Hecke operator

The Ihara pencil is an affine polynomial in the graph Laplacian. The
already-indexed Fricke endpoint commutes with that Laplacian, its flow
steps, and every iterate. Thus flowing does not mix the two endpoint
sectors. At a good inner prime, a Ramanujan mode has a flow contraction factor
depending on the inner prime only, not on the outer carrier rank.

This is an operator connection. It supplies neither an all-level Ramanujan
bound nor an identification of the limiting packet with the Pólya form.
The degree `q+1` is the Ward degree only at good primes. The ramified
endpoint has degree one and is used here as the commuting involution.
The ±endpoint labels follow `T_p`; the modular Fricke convention may
reverse these labels. No Kerr evolution equation is assumed here.
-/

namespace RHClose.IharaRicciOperator

open Matrix RHClose.InvoluteQToP RHClose.ComplexPrimeEndpoint
open RHClose.InvolutedBornWave RHClose.HeckeLOperator
open RHClose.HopfPhasePrimeWave
open RHClose.JacquetLanglandsAdelicLift RHClose.MovingBrandtVariance
open RHClose.BrandtVPacketSynthesis

noncomputable section
variable {H p : ℕ}

def heckeLaplacian (S : InvolutedHeckeTower H p) (q : ℕ) :
    Matrix (Fin H) (Fin H) ℂ :=
  ((q : ℂ) + 1) • 1 - complexTooth S q

def iharaPencil (S : InvolutedHeckeTower H p) (q : ℕ) (u : ℂ) :
    Matrix (Fin H) (Fin H) ℂ :=
  1 - u • complexTooth S q + ((q : ℂ) * u ^ 2) • 1

/-- The matrix form of the existing flow `x ↦ x - dt • L x`. -/
def ricciStep (S : InvolutedHeckeTower H p) (q : ℕ) (dt : ℂ) :
    Matrix (Fin H) (Fin H) ℂ := 1 - dt • heckeLaplacian S q

theorem pencil_eq_shifted_laplacian (S : InvolutedHeckeTower H p)
    (q : ℕ) (u : ℂ) :
    iharaPencil S q u = u • heckeLaplacian S q +
      ((1 - u) * (1 - (q : ℂ) * u)) • 1 := by
  ext i j
  by_cases h : i = j <;>
    simp [iharaPencil, heckeLaplacian, Matrix.one_apply, h] <;> ring

theorem ricciStep_mulVec (S : InvolutedHeckeTower H p)
    (q : ℕ) (dt : ℂ) (v : Fin H → ℂ) :
    ricciStep S q dt *ᵥ v = v - dt • (heckeLaplacian S q *ᵥ v) := by
  simp [ricciStep, Matrix.sub_mulVec, Matrix.smul_mulVec]

/-- The carrier's existing Ward law identifies the fixed flow mode. -/
theorem laplacian_kills_photon (S : InvolutedHeckeTower H p)
    {q : ℕ} (hq : q.Prime) (hgood : ¬ q ∣ p) :
    heckeLaplacian S q *ᵥ (fun _ => (1 : ℂ)) = 0 := by
  have hw : complexTooth S q *ᵥ (fun _ => (1 : ℂ)) =
      ((q : ℂ) + 1) • (fun _ => (1 : ℂ)) := by
    funext i
    have hi := congrFun (S.toHeckeTower.ward_prime q hq hgood) i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_one,
      complexTooth, realHeckeMatrix, Matrix.map_apply]
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_one] at hi
    exact_mod_cast hi
  simp [heckeLaplacian, Matrix.sub_mulVec, Matrix.smul_mulVec, hw]

/-- The photon factor of the Ihara pencil is exactly `(1-u)(1-qu)`;
the same mode is the flow-fixed kernel mode. -/
theorem pencil_photon_factor (S : InvolutedHeckeTower H p)
    {q : ℕ} (hq : q.Prime) (hgood : ¬ q ∣ p) (u : ℂ) :
    iharaPencil S q u *ᵥ (fun _ => (1 : ℂ)) =
      ((1 - u) * (1 - (q : ℂ) * u)) • (fun _ => (1 : ℂ)) := by
  rw [pencil_eq_shifted_laplacian, Matrix.add_mulVec, Matrix.smul_mulVec,
    laplacian_kills_photon S hq hgood]
  simp [Matrix.smul_mulVec]

theorem endpoint_commutes_laplacian (S : InvolutedHeckeTower H p) (q : ℕ) :
    Commute (complexEndpoint S) (heckeLaplacian S q) := by
  change complexTooth S p * heckeLaplacian S q =
    heckeLaplacian S q * complexTooth S p
  simp only [heckeLaplacian, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
    complexTooth_commute S p q]

theorem endpoint_commutes_ricciIter (S : InvolutedHeckeTower H p)
    (q : ℕ) (dt : ℂ) (k : ℕ) :
    Commute (complexEndpoint S) (ricciStep S q dt ^ k) := by
  apply Commute.pow_right
  change complexEndpoint S * ricciStep S q dt = ricciStep S q dt * complexEndpoint S
  simp only [ricciStep, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
    (endpoint_commutes_laplacian S q).eq]

/-- In particular, the two ±`T_p` subspaces are preserved
by every iterate; this holds for the actual endpoint already in the tower. -/
theorem ricciIter_preserves_endpoint_mode (S : InvolutedHeckeTower H p)
    (q : ℕ) (dt ε : ℂ) (k : ℕ) (v : Fin H → ℂ)
    (hv : complexEndpoint S *ᵥ v = ε • v) :
    complexEndpoint S *ᵥ (ricciStep S q dt ^ k *ᵥ v) =
      ε • (ricciStep S q dt ^ k *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, (endpoint_commutes_ricciIter S q dt k).eq,
    ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]

theorem ricciStep_eq_scaled_tooth (S : InvolutedHeckeTower H p) (q : ℕ) :
    ricciStep S q (1 / ((q : ℂ) + 1)) =
      (1 / ((q : ℂ) + 1)) • complexTooth S q := by
  have hq : (q : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (show q + 1 ≠ 0 by omega)
  ext i j
  simp only [ricciStep, heckeLaplacian, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp
  <;> ring

/-- The flow step, in canonical Eichler coordinates, is precisely the
already-defined Brandt Markov operator used by `MovingBrandtVariance`. -/
theorem normalized_ricciStep_eq_markov (S : InvolutedHeckeTower H p)
    (M : HeckeEichlerMetric S) (q : ℕ) :
    (eichlerNormalization M).map (algebraMap ℝ ℂ) *
        ricciStep S q (1 / ((q : ℂ) + 1)) =
      (goodPrimeMarkov S M q).map (algebraMap ℝ ℂ) *
        (eichlerNormalization M).map (algebraMap ℝ ℂ) := by
  let J := canonicalNormalizedHeckeLift S M
  have hi := congrArg (fun A : Matrix (Fin H) (Fin H) ℝ =>
      A.map (algebraMap ℝ ℂ)) (J.intertwines q)
  simp only [Matrix.map_mul] at hi
  have hm : (goodPrimeMarkov S M q).map (algebraMap ℝ ℂ) =
      (1 / ((q : ℂ) + 1)) • (J.adelicHecke q).map (algebraMap ℝ ℂ) := by
    ext i j
    simp [goodPrimeMarkov, packetV, Matrix.map_apply, Matrix.smul_apply, J]
  rw [ricciStep_eq_scaled_tooth, hm, Matrix.mul_smul, Matrix.smul_mul]
  exact congrArg (fun A => (1 / ((q : ℂ) + 1)) • A) hi

/-- Choosing `dt = 1/(q+1)` makes the mode's flow ratio `λ/(q+1)`.
The Ramanujan interval therefore supplies one strict Banach factor for
every outer level on which that interval has been proved. -/
theorem ramanujan_mode_contraction {q lam : ℝ} (hq : 1 < q)
    (hlam : |lam| ≤ 2 * Real.sqrt q) :
    |1 - (1 / (q + 1)) * (q + 1 - lam)| ≤ 2 * Real.sqrt q / (q + 1) ∧
      2 * Real.sqrt q / (q + 1) < 1 := by
  have hd : 0 < q + 1 := by linarith
  have heq : 1 - (1 / (q + 1)) * (q + 1 - lam) = lam / (q + 1) := by
    field_simp
    <;> ring
  rw [heq, abs_div, abs_of_pos hd]
  refine ⟨div_le_div_of_nonneg_right hlam hd.le, ?_⟩
  rw [div_lt_one hd]
  have hs := Real.sq_sqrt (show 0 ≤ q by linarith)
  have hsq : 1 < Real.sqrt q := (Real.lt_sqrt (by norm_num)).2 (by nlinarith)
  nlinarith [sq_pos_of_pos (sub_pos.mpr hsq)]

end
end RHClose.IharaRicciOperator

#print axioms RHClose.IharaRicciOperator.pencil_eq_shifted_laplacian
#print axioms RHClose.IharaRicciOperator.ricciIter_preserves_endpoint_mode
#print axioms RHClose.IharaRicciOperator.pencil_photon_factor
#print axioms RHClose.IharaRicciOperator.normalized_ricciStep_eq_markov
#print axioms RHClose.IharaRicciOperator.ramanujan_mode_contraction
