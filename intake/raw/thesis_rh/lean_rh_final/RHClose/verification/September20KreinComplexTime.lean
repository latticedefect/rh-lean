import RHClose.CanonicalWickTrace
import RHClose.KreinColorHalves
import RHClose.BrandtVPhotonSplit

/-!
Complex time and the unpaired positive Krein direction, checked separately
from the real throat reflection. For a fundamental symmetry J, the entire
clock is exp(zJ)=cosh(z) I+sinh(z) J, with reversal z -> -z.

The existing Krein cancellation theorem applies to J-P, where P is the
retained photon projector. The weighted balancing law, not merely the trace
of J, is the hypothesis that makes the signed square equal the photon square.
No RH conclusion or all-window balancing law is asserted by this audit.
-/

namespace RHClose.Verification.KreinComplexTime

open Complex Matrix RHClose.KreinColorHalves RHClose.BrandtVPhotonSplit
open scoped ComplexConjugate

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The spectral evolution used by CanonicalWickTrace, with z genuinely
complex. This is distinct from the real throat coordinate. -/
def spectralEvolution (lambda : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-z * (lambda : ℂ))

theorem spectralEvolution_reverse_product (lambda : ℝ) (z : ℂ) :
    spectralEvolution lambda (-z) * spectralEvolution lambda z = 1 := by
  unfold spectralEvolution
  rw [← Complex.exp_add]
  simp

/-- In a sesquilinear pairing, complex-time reversal appears at -conj z.
The conjugation then exactly restores the inverse spectral evolution. -/
theorem reflected_spectral_born_pair (lambda : ℝ) (z a : ℂ) :
    conj (spectralEvolution lambda (-conj z) * a) *
      (spectralEvolution lambda z * a) = (Complex.normSq a : ℂ) := by
  have hstar : conj (spectralEvolution lambda (-conj z)) =
      Complex.exp (z * (lambda : ℂ)) := by
    unfold spectralEvolution
    rw [← Complex.exp_conj]
    congr 1
    simp
  have hcancel : Complex.exp (z * (lambda : ℂ)) *
      spectralEvolution lambda z = 1 := by
    unfold spectralEvolution
    rw [← Complex.exp_add]
    simp
  rw [map_mul, hstar]
  calc
    _ = (Complex.exp (z * (lambda : ℂ)) * spectralEvolution lambda z) *
        (conj a * a) := by ring
    _ = _ := by rw [hcancel, one_mul]; exact Complex.normSq_eq_conj_mul_self.symm

/-- Complex-time reversal preserves the actual mode weights in the Krein
sum. The signature count is recovered only when those weights are one. -/
theorem reflected_signed_packet (sigma lambda : ι → ℝ) (a : ι → ℂ) (z : ℂ) :
    (∑ i, (sigma i : ℂ) *
      (conj (spectralEvolution (lambda i) (-conj z) * a i) *
        (spectralEvolution (lambda i) z * a i))).re =
      ∑ i, sigma i * Complex.normSq (a i) := by
  simp only [reflected_spectral_born_pair, Complex.re_sum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

def kreinClock (J : Matrix ι ι ℂ) (z : ℂ) : Matrix ι ι ℂ :=
  Complex.cosh z • 1 + Complex.sinh z • J

theorem kreinClock_neg_mul (J : Matrix ι ι ℂ) (hJ : J * J = 1) (z : ℂ) :
    kreinClock J (-z) * kreinClock J z = 1 := by
  have hscalar : Complex.cosh z * Complex.cosh z -
      Complex.sinh z * Complex.sinh z = 1 := by
    simpa only [pow_two] using Complex.cosh_sq_sub_sinh_sq z
  calc
    _ = (Complex.cosh z * Complex.cosh z -
        Complex.sinh z * Complex.sinh z) • (1 : Matrix ι ι ℂ) := by
      simp only [kreinClock, Complex.cosh_neg, Complex.sinh_neg,
        Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, hJ]
      module
    _ = 1 := by rw [hscalar]; simp

theorem kreinClock_commutes (J A : Matrix ι ι ℂ)
    (hJA : J * A = A * J) (z : ℂ) :
    kreinClock J z * A = A * kreinClock J z := by
  simp only [kreinClock, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hJA]

/-- Following the actual complex-time reversal keeps the complete weighted
square. It does not replace A^2 by the identity or erase its mode weights. -/
theorem complex_time_reflected_square
    (J A : Matrix ι ι ℂ) (hJ : J * J = 1)
    (hJA : J * A = A * J) (z : ℂ) :
    (kreinClock J (-z) * A) * (kreinClock J z * A) = A * A := by
  calc
    _ = kreinClock J (-z) * (A * kreinClock J z) * A := by
      simp only [Matrix.mul_assoc]
    _ = kreinClock J (-z) * (kreinClock J z * A) * A := by
      rw [← kreinClock_commutes J A hJA z]
    _ = (kreinClock J (-z) * kreinClock J z) * (A * A) := by
      simp only [Matrix.mul_assoc]
    _ = A * A := by rw [kreinClock_neg_mul J hJ z, Matrix.one_mul]

theorem complex_time_signed_trace
    (J A : Matrix ι ι ℂ) (hJ : J * J = 1)
    (hJA : J * A = A * J) (z : ℂ) :
    Matrix.trace (J * ((kreinClock J (-z) * A) * (kreinClock J z * A))) =
      Matrix.trace (J * (A * A)) := by
  rw [complex_time_reflected_square J A hJ hJA z]

/-- At an involutive endpoint A^2=I, the weighted trace really does reduce
to the signature index. This is separate from an arbitrary complete wave. -/
theorem complex_time_endpoint_index
    (J A : Matrix ι ι ℂ) (hJ : J * J = 1)
    (hJA : J * A = A * J) (hA : A * A = 1) (z : ℂ) :
    Matrix.trace (J * ((kreinClock J (-z) * A) * (kreinClock J z * A))) =
      Matrix.trace J := by
  rw [complex_time_signed_trace J A hJ hJA z, hA, Matrix.mul_one]

/-- The existing cancellation mechanism with the extra positive photon
retained: reverse J-P on the paired sector while preserving A^2. -/
theorem balanced_signed_square_eq_photon
    (A J P U : Matrix ι ι ℝ)
    (hU : U * U = 1)
    (hA : U * (A * A) = (A * A) * U)
    (hbalance : U * (J - P) = -(J - P) * U) :
    Matrix.trace (J * (A * A)) = Matrix.trace (P * (A * A)) := by
  have h := trace_character_mul_eq_zero_of_commute hU hA hbalance
  rw [Matrix.sub_mul, Matrix.trace_sub] at h
  exact sub_eq_zero.mp h

theorem photon_square_trace {H : ℕ} (A : Matrix (Fin H) (Fin H) ℝ)
    (u : Fin H → ℝ) (hu : u ⬝ᵥ u = 1) (e : ℝ)
    (hAu : A *ᵥ u = e • u) :
    Matrix.trace (photonProjector u * (A * A)) = e ^ 2 := by
  have hAP := mul_photonProjector_of_eigen u A e hAu
  rw [Matrix.trace_mul_comm, Matrix.mul_assoc, hAP, Matrix.mul_smul,
    hAP, smul_smul, Matrix.trace_smul, trace_photonProjector u hu]
  simp [pow_two]

/-- Weighted balancing leaves a nonnegative photon contribution. It is
strictly positive only when the window's photon amplitude e is nonzero. -/
theorem balanced_signed_square_nonneg {H : ℕ}
    (A J U : Matrix (Fin H) (Fin H) ℝ) (u : Fin H → ℝ)
    (hu : u ⬝ᵥ u = 1) (e : ℝ) (hAu : A *ᵥ u = e • u)
    (hU : U * U = 1) (hA : U * (A * A) = (A * A) * U)
    (hbalance : U * (J - photonProjector u) = -(J - photonProjector u) * U) :
    0 ≤ Matrix.trace (J * (A * A)) := by
  rw [balanced_signed_square_eq_photon A J (photonProjector u) U hU hA hbalance,
    photon_square_trace A u hu e hAu]
  exact sq_nonneg e

end

end RHClose.Verification.KreinComplexTime

#print axioms RHClose.Verification.KreinComplexTime.spectralEvolution_reverse_product
#print axioms RHClose.Verification.KreinComplexTime.reflected_spectral_born_pair
#print axioms RHClose.Verification.KreinComplexTime.reflected_signed_packet
#print axioms RHClose.Verification.KreinComplexTime.kreinClock_neg_mul
#print axioms RHClose.Verification.KreinComplexTime.kreinClock_commutes
#print axioms RHClose.Verification.KreinComplexTime.complex_time_reflected_square
#print axioms RHClose.Verification.KreinComplexTime.complex_time_signed_trace
#print axioms RHClose.Verification.KreinComplexTime.complex_time_endpoint_index
#print axioms RHClose.Verification.KreinComplexTime.balanced_signed_square_eq_photon
#print axioms RHClose.Verification.KreinComplexTime.photon_square_trace
#print axioms RHClose.Verification.KreinComplexTime.balanced_signed_square_nonneg
