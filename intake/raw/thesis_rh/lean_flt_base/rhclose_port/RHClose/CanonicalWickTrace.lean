import RHClose.CanonicalHeckePacketTrace

/-!
# CanonicalWickTrace -- complex time for the complete Hecke wave

The complete all-tooth Hecke operator is assembled before it is squared in
`CanonicalHeckePacketTrace`.  This file packages its finite spectrum as the
entire complex-time partition function

`Z(z) = sum_i exp (-z * lambda_i)`.

On the positive real axis this is the spectral heat trace.  On the imaginary
axis it is the trace of unitary phase evolution.  Its second complex-time
derivative at the origin is exactly the coherent squared trace, including all
cross-prime terms and all spectral multiplicities.

This is a finite Wick-rotation identity.  It does not identify the Brandt
partition function with the Pólya covariance or prove a continuum limit.
-/

namespace RHClose.CanonicalWickTrace

open Matrix Complex
open scoped BigOperators
open RHClose.InvoluteQToP
open RHClose.JacquetLanglandsAdelicLift
open RHClose.CompleteWaveTraceStitch
open RHClose.GoldenHorizonTraceClose
open RHClose.CanonicalHeckePacketTrace

noncomputable section

variable {H p : ℕ}

/-- The eigenvalue of the canonically normalized complete Hecke operator in
packet `i`. -/
def canonicalWickEigenvalue
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (coefficient : ℕ → ℝ) (i : Fin H) : ℝ :=
  (canonicalCompleteAdelicOperator_isHermitian S M (Finset.Ico 1 p)
    (coherentHorizonCoefficient p coefficient)).eigenvalues i

/-- The entire finite spectral partition function of the complete Hecke wave.
Real `z` is Euclidean time and imaginary `z` is unitary time. -/
def canonicalWickTrace
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (coefficient : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑ i : Fin H, Complex.exp (-z * canonicalWickEigenvalue S M coefficient i)

/-- The first complex-time derivative of `canonicalWickTrace`, written as a
finite spectral sum. -/
def canonicalWickTraceFirst
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (coefficient : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑ i : Fin H, Complex.exp (-z * canonicalWickEigenvalue S M coefficient i) *
    -(canonicalWickEigenvalue S M coefficient i : ℂ)

/-- Differentiating the finite complex-time partition function is exact. -/
theorem hasDerivAt_canonicalWickTrace
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (coefficient : ℕ → ℝ) (z : ℂ) :
    HasDerivAt (canonicalWickTrace S M coefficient)
      (canonicalWickTraceFirst S M coefficient z) z := by
  unfold canonicalWickTrace canonicalWickTraceFirst
  apply HasDerivAt.fun_sum
  intro i _
  let lam : ℂ := canonicalWickEigenvalue S M coefficient i
  have hlin : HasDerivAt (fun w : ℂ => -w * lam) (-lam) z := by
    convert (hasDerivAt_id z).neg.mul_const lam using 1 <;> ring
  have hexp := (Complex.hasDerivAt_exp (-z * lam)).comp z hlin
  simpa only [Function.comp_apply] using hexp

/-- The derivative of the first derivative is the exponentially weighted
second spectral moment. -/
theorem hasDerivAt_canonicalWickTraceFirst
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (coefficient : ℕ → ℝ) (z : ℂ) :
    HasDerivAt (canonicalWickTraceFirst S M coefficient)
      (∑ i : Fin H,
        (Complex.exp (-z * canonicalWickEigenvalue S M coefficient i) *
          -(canonicalWickEigenvalue S M coefficient i : ℂ)) *
            -(canonicalWickEigenvalue S M coefficient i : ℂ)) z := by
  unfold canonicalWickTraceFirst
  apply HasDerivAt.fun_sum
  intro i _
  let lam : ℂ := canonicalWickEigenvalue S M coefficient i
  have hlin : HasDerivAt (fun w : ℂ => -w * lam) (-lam) z := by
    convert (hasDerivAt_id z).neg.mul_const lam using 1 <;> ring
  have hexp := (Complex.hasDerivAt_exp (-z * lam)).comp z hlin
  have hmul := hexp.mul_const (-lam)
  simpa only [Function.comp_apply] using hmul

/-- **Wick curvature identity.**  The second complex-time derivative at the
origin is exactly the coherent trace square.  Because the complete operator
was assembled before taking this derivative, the result retains every
cross-prime interference term and every packet multiplicity. -/
theorem canonicalWickTrace_second_at_zero
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (coefficient : ℕ → ℝ) :
    HasDerivAt (canonicalWickTraceFirst S M coefficient)
      (coherentHorizonTraceSquare S coefficient : ℂ) 0 := by
  have hderiv := hasDerivAt_canonicalWickTraceFirst S M coefficient 0
  have htrace := coherentHorizonTraceSquare_eq_sum_canonicalPacketContribution
    S M coefficient
  have hreal :
      coherentHorizonTraceSquare S coefficient =
        ∑ i : Fin H, canonicalWickEigenvalue S M coefficient i ^ 2 := by
    simpa [canonicalPacketContribution, canonicalWickEigenvalue] using htrace
  convert hderiv using 1
  · rw [hreal]
    push_cast
    simp [pow_two]

/-- At imaginary time each packet evolves by a unit-modulus phase. -/
theorem canonicalWick_phase_norm
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (coefficient : ℕ → ℝ) (t : ℝ) (i : Fin H) :
    ‖Complex.exp (-(Complex.I * t) *
      canonicalWickEigenvalue S M coefficient i)‖ = 1 := by
  rw [Complex.norm_exp]
  simp

/-! ## Involution-even complex time -/

/-- The time-reversal/Galois-even partition function.  The affine correction
makes its value at the Wick point equal to one without changing its second
derivative. -/
def canonicalEvenWickTrace
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (coefficient : ℕ → ℝ) (z : ℂ) : ℂ :=
  1 + (canonicalWickTrace S M coefficient z +
      canonicalWickTrace S M coefficient (-z)) / 2 - H

/-- The displayed first derivative of the evenized partition function. -/
def canonicalEvenWickTraceFirst
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (coefficient : ℕ → ℝ) (z : ℂ) : ℂ :=
  (canonicalWickTraceFirst S M coefficient z -
    canonicalWickTraceFirst S M coefficient (-z)) / 2

/-- The even partition is normalized at complex time zero. -/
@[simp]
theorem canonicalEvenWickTrace_zero
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (coefficient : ℕ → ℝ) :
    canonicalEvenWickTrace S M coefficient 0 = 1 := by
  simp [canonicalEvenWickTrace, canonicalWickTrace]

/-- Time reversal is literal evenness. -/
theorem canonicalEvenWickTrace_neg
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (coefficient : ℕ → ℝ) (z : ℂ) :
    canonicalEvenWickTrace S M coefficient (-z) =
      canonicalEvenWickTrace S M coefficient z := by
  unfold canonicalEvenWickTrace
  ring_nf

/-- The involution-even partition is flat to first order at the Wick point. -/
theorem canonicalEvenWickTrace_flat
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (coefficient : ℕ → ℝ) :
    HasDerivAt (canonicalEvenWickTrace S M coefficient) 0 0 := by
  have hp := hasDerivAt_canonicalWickTrace S M coefficient 0
  have hn := (hasDerivAt_canonicalWickTrace S M coefficient (-(0 : ℂ))).comp
    (0 : ℂ) (hasDerivAt_neg (0 : ℂ))
  have hbase := (hasDerivAt_const (x := (0 : ℂ)) (c := (1 : ℂ))).add
    ((hp.add hn).div_const 2)
  have htotal := hbase.add
    (hasDerivAt_const (x := (0 : ℂ)) (c := -(H : ℂ)))
  simpa [canonicalEvenWickTrace, Function.comp_apply] using htotal

/-- The first derivative of the even partition has the complete coherent trace
square as its derivative at zero.  Equivalently, the even partition's second
complex-time derivative is the full cross-prime trace square. -/
theorem canonicalEvenWickTrace_curvature
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (coefficient : ℕ → ℝ) :
    HasDerivAt (canonicalEvenWickTraceFirst S M coefficient)
      (coherentHorizonTraceSquare S coefficient : ℂ) 0 := by
  have hp := canonicalWickTrace_second_at_zero S M coefficient
  have hnegPoint : HasDerivAt (canonicalWickTraceFirst S M coefficient)
      (coherentHorizonTraceSquare S coefficient : ℂ) (-(0 : ℂ)) := by
    simpa using canonicalWickTrace_second_at_zero S M coefficient
  have hn := hnegPoint.comp (0 : ℂ) (hasDerivAt_neg (0 : ℂ))
  unfold canonicalEvenWickTraceFirst
  convert (hp.sub hn).div_const 2 using 1
  · ring

#print axioms hasDerivAt_canonicalWickTrace
#print axioms hasDerivAt_canonicalWickTraceFirst
#print axioms canonicalWickTrace_second_at_zero
#print axioms canonicalWick_phase_norm
#print axioms canonicalEvenWickTrace_zero
#print axioms canonicalEvenWickTrace_neg
#print axioms canonicalEvenWickTrace_flat
#print axioms canonicalEvenWickTrace_curvature

end

end RHClose.CanonicalWickTrace
