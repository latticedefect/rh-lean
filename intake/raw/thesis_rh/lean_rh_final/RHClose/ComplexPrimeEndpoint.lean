import RHClose.ConjugateEndpointWave
import RHClose.KerrPackingInterference
import RHClose.verification.September20KreinComplexTime

/-!
# Complex-time reversal on the complete Q-to-P Hecke wave

Instantiates the existing complex-time clock with the actual endpoint T_P.
All n <= P are assembled before reversing time or squaring. The tower's
existing laws supply the involution and every commutation relation; no new
clock or square-preservation hypothesis is introduced.

The existing KerrPackingHeckeRealization also intertwines these clocks.
That realization is still supplied data; this file does not derive Kerr
shell dynamics. Complex-time reversal leaves the signed complete square
Tr(T_P A^2), whose arithmetic endpoint factor is retained in every cross term.
It is not the ordinary cusp conjugation calculation in SignedCuspPairing.

Reuse search: kreinClock/complete/Hecke/packing/intertwining across RHClose,
SpherePacking, ClassicalRH, RiemannHypothesis and PrimeNumberTheoremAnd.
The ingredients are ConjugateEndpointWave.complexEndpoint_sq,
InvoluteQToP.level_operator_commutes, KerrPackingInterference's all-shell
realization, and September20KreinComplexTime.complex_time_signed_trace.
-/

namespace RHClose.ComplexPrimeEndpoint

open Matrix RHClose.InvoluteQToP RHClose.InvolutedBornWave
open RHClose.HopfPhasePrimeWave RHClose.ConjugateEndpointWave
open RHClose.KerrPackingInterference RHClose.Verification.KreinComplexTime
open scoped BigOperators

noncomputable section

variable {H p : ℕ}

def complexTooth (S : InvolutedHeckeTower H p) (n : ℕ) :
    Matrix (Fin H) (Fin H) ℂ :=
  (realHeckeMatrix S n).map (algebraMap ℝ ℂ)

theorem complexTooth_commute (S : InvolutedHeckeTower H p) (m n : ℕ) :
    complexTooth S m * complexTooth S n = complexTooth S n * complexTooth S m := by
  have hr := congrArg (Int.castRingHom ℝ).mapMatrix (S.toHeckeTower.commute m n)
  simp only [RingHom.mapMatrix_apply, Matrix.map_mul] at hr
  have hc := congrArg (algebraMap ℝ ℂ).mapMatrix hr
  simp only [RingHom.mapMatrix_apply, Matrix.map_mul] at hc
  exact hc

/-- Complete arithmetic wave, including the ramified endpoint. The
coefficients may select the von-Mangoldt prime-power teeth. -/
def throughLevelOperator (S : InvolutedHeckeTower H p) (c : ℕ → ℂ) :
    Matrix (Fin H) (Fin H) ℂ :=
  ∑ n ∈ Finset.Icc 1 p, c n • complexTooth S n

theorem endpoint_commutes_throughLevel (S : InvolutedHeckeTower H p) (c : ℕ → ℂ) :
    complexEndpoint S * throughLevelOperator S c =
      throughLevelOperator S c * complexEndpoint S := by
  change complexTooth S p * throughLevelOperator S c =
    throughLevelOperator S c * complexTooth S p
  simp only [throughLevelOperator, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul, complexTooth_commute S p]

/-- The clock is exp(z T_P), with z genuinely complex. -/
def endpointClock (S : InvolutedHeckeTower H p) (z : ℂ) :
    Matrix (Fin H) (Fin H) ℂ := kreinClock (complexEndpoint S) z

theorem endpointClock_reverse (S : InvolutedHeckeTower H p) (z : ℂ) :
    endpointClock S (-z) * endpointClock S z = 1 :=
  kreinClock_neg_mul _ (complexEndpoint_sq S) z

/-- Complex-time reversal of the complete wave retains its entire square.
Only the clock cancels; A^2 is not replaced by the identity. -/
theorem reflected_throughLevel_square
    (S : InvolutedHeckeTower H p) (c : ℕ → ℂ) (z : ℂ) :
    (endpointClock S (-z) * throughLevelOperator S c) *
      (endpointClock S z * throughLevelOperator S c) =
      throughLevelOperator S c * throughLevelOperator S c :=
  complex_time_reflected_square _ _ (complexEndpoint_sq S)
    (endpoint_commutes_throughLevel S c) z

/-- The signed complex-time pairing evaluates to the actual endpoint-signed
arithmetic square, for every level and every complete coefficient packet. -/
theorem reflected_throughLevel_signed_trace
    (S : InvolutedHeckeTower H p) (c : ℕ → ℂ) (z : ℂ) :
    Matrix.trace (complexEndpoint S *
      ((endpointClock S (-z) * throughLevelOperator S c) *
       (endpointClock S z * throughLevelOperator S c))) =
      ∑ m ∈ Finset.Icc 1 p, ∑ n ∈ Finset.Icc 1 p,
        (c m * c n) * Matrix.trace
          (complexTooth S p * (complexTooth S m * complexTooth S n)) := by
  rw [reflected_throughLevel_square]
  change Matrix.trace (complexTooth S p *
    (throughLevelOperator S c * throughLevelOperator S c)) = _
  simp only [throughLevelOperator, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [complexTooth_commute S n m]
  ring

/-- The supplied geometric all-shell realization intertwines the genuine
complex clocks as well as the real endpoint operators. -/
theorem packing_complexClock_intertwines {G : ℕ}
    (S : InvolutedHeckeTower H p) (R : KerrPackingHeckeRealization S G) (z : ℂ) :
    R.toBrandt.map (algebraMap ℝ ℂ) *
        kreinClock ((R.packingStep p).map (algebraMap ℝ ℂ)) z =
      endpointClock S z * R.toBrandt.map (algebraMap ℝ ℂ) := by
  have h := congrArg (fun A : Matrix (Fin H) (Fin G) ℝ =>
    A.map (algebraMap ℝ ℂ)) (R.intertwines p)
  simp only [Matrix.map_mul] at h
  simp only [endpointClock, kreinClock, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  rw [h]
  rfl

end
end RHClose.ComplexPrimeEndpoint

#print axioms RHClose.ComplexPrimeEndpoint.complexTooth
#print axioms RHClose.ComplexPrimeEndpoint.complexTooth_commute
#print axioms RHClose.ComplexPrimeEndpoint.throughLevelOperator
#print axioms RHClose.ComplexPrimeEndpoint.endpoint_commutes_throughLevel
#print axioms RHClose.ComplexPrimeEndpoint.endpointClock
#print axioms RHClose.ComplexPrimeEndpoint.endpointClock_reverse
#print axioms RHClose.ComplexPrimeEndpoint.reflected_throughLevel_square
#print axioms RHClose.ComplexPrimeEndpoint.reflected_throughLevel_signed_trace
#print axioms RHClose.ComplexPrimeEndpoint.packing_complexClock_intertwines
