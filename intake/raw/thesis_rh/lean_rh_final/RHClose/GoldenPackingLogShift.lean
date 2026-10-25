import RHClose.GoldenPackingCombOperator
import RHClose.InvolutedBornWave
import RiemannHypothesis.PolyaKernelSchwartz

/-!
# GoldenPackingLogShift -- the literal cell-by-throat Hecke wave

This module removes the arbitrary `windowTooth` from the fibered packing wave.
At arithmetic index `n`, the window factor is the midpoint Pólya jump with
displacement `log n`, scaled by the square root of the exact prime coefficient
`vonMangoldt n / sqrt n`.

The resulting wave is the explicit joint action suggested by
`T_n(P) tensor tau_(log n)`: the Hecke operator acts on the Brandt cell and the
logarithmic jump acts on the throat coordinate.  The diagonal tooth square is
exactly the Pólya prime integrand coefficient, while the complete wave retains
all cross-tooth products.  Evenness of `Phi` and of the window gives throat
oddness; a Fricke-odd seed gives cell oddness; their diagonal product fixes the
complete amplitude.

These are pointwise finite identities.  This file does not prove that the
integrated complete cross-tooth norm equals the Pólya energy or variance, nor
does it prove the cofinal level limit or RH.
-/

namespace RHClose.GoldenPackingLogShift

open Matrix
open MeasureTheory
open RHClose.InvoluteQToP RHClose.InvolutedBornWave
open RHClose.WeightedJumpIdentity
open RHClose.PolyaPrimeEnergyLimit
open RiemannHypothesis.PolyaKernel

noncomputable section

variable {H p : ℕ}

/-- The literal Pólya throat vector carried by the `n`-th Hecke shell. -/
def polyaLogShiftTooth (f : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt (vonMangoldtSqrtCoefficient n) *
    midpointJump Phi f (Real.log (n : ℝ)) t

/-- Squaring one tooth gives exactly the coefficient
`vonMangoldt(n)/sqrt(n)` multiplying its Pólya midpoint-jump square. -/
theorem polyaLogShiftTooth_sq (f : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    polyaLogShiftTooth f n t ^ 2 =
      vonMangoldtSqrtCoefficient n *
        midpointJump Phi f (Real.log (n : ℝ)) t ^ 2 := by
  unfold polyaLogShiftTooth
  rw [mul_pow, Real.sq_sqrt (vonMangoldtSqrtCoefficient_nonneg n)]

/-- Every cross-tooth term remains visible with its exact geometric-mean
prime coefficient. -/
theorem polyaLogShiftTooth_mul (f : ℝ → ℝ) (m n : ℕ) (t : ℝ) :
    polyaLogShiftTooth f m t * polyaLogShiftTooth f n t =
      (Real.sqrt (vonMangoldtSqrtCoefficient m) *
        Real.sqrt (vonMangoldtSqrtCoefficient n)) *
      (midpointJump Phi f (Real.log (m : ℝ)) t *
        midpointJump Phi f (Real.log (n : ℝ)) t) := by
  unfold polyaLogShiftTooth
  ring

/-- Centering a nonnegative weighted jump does not change its integral.  This
is the exact change of variables from the repository's one-sided jump
convention to the throat-centered packing convention. -/
theorem integral_midpointJump_sq_eq_weightedJump
    (phi f : ℝ → ℝ) (hphi : ∀ t, 0 ≤ phi t) (u : ℝ) :
    (∫ t : ℝ, midpointJump phi f u t ^ 2) = weightedJump phi f u := by
  unfold weightedJump
  have hshift := integral_add_right_eq_self (μ := volume)
    (fun w : ℝ => phi w * phi (w + u) * (f w - f (w + u)) ^ 2) (-u / 2)
  rw [← hshift]
  apply integral_congr_ae
  filter_upwards with t
  unfold midpointJump
  rw [mul_pow, Real.sq_sqrt (mul_nonneg (hphi _) (hphi _))]
  ring

/-- The integrated square of one literal Pólya throat vector is precisely the
existing `weightedJump` at displacement `log n`. -/
theorem integral_polyaLogShiftTooth_sq (f : ℝ → ℝ) (n : ℕ) :
    (∫ t : ℝ, polyaLogShiftTooth f n t ^ 2) =
      vonMangoldtSqrtCoefficient n *
        weightedJump Phi f (Real.log (n : ℝ)) := by
  simp_rw [polyaLogShiftTooth_sq]
  rw [integral_const_mul,
    integral_midpointJump_sq_eq_weightedJump Phi f
      RHClose.PhiPositivity.phiNonneg_holds]

/-- The diagonal throat energy through level `p`.  It is defined from the
literal centered packing teeth, before introducing any cross-tooth term. -/
def diagonalPackingThroatEnergyTo (p : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 p, ∫ t : ℝ, polyaLogShiftTooth f n t ^ 2

/-- The complete throat-factor diagonal of the log-shift packing carrier is
exactly the existing finite Pólya prime energy, with every prime power
`n ≤ p` and no fitted normalization.  The cell-factor norms are deliberately
not inserted into this statement. -/
theorem diagonalPackingThroatEnergyTo_eq_fullWeightedPrimeEnergyTo
    (p : ℕ) (f : ℝ → ℝ) :
    diagonalPackingThroatEnergyTo p f = fullWeightedPrimeEnergyTo p f := by
  rw [fullWeightedPrimeEnergyTo_eq_Icc]
  unfold diagonalPackingThroatEnergyTo
  apply Finset.sum_congr rfl
  intro n hn
  rw [integral_polyaLogShiftTooth_sq]
  rfl

/-- For an even window, every logarithmic tooth is odd under throat
reflection, independently of its arithmetic displacement. -/
theorem polyaLogShiftTooth_odd (f : ℝ → ℝ) (hf : Function.Even f)
    (n : ℕ) (t : ℝ) :
    polyaLogShiftTooth f n (-t) = -polyaLogShiftTooth f n t := by
  unfold polyaLogShiftTooth
  rw [midpointJump_odd Phi f (fun u => polya_even u) hf]
  ring

/-- The complete through-level cell-by-throat amplitude.  All `n <= p` are
included; non-prime-powers vanish automatically through `vonMangoldt`. -/
def packingLogShiftWave (S : InvolutedHeckeTower H p) (f : ℝ → ℝ)
    (psi : Fin H → ℝ) : Fin H × ℝ → ℝ :=
  fiberedCompleteHeckeWave S (Finset.Icc 1 p) (polyaLogShiftTooth f) psi

/-- At each throat coordinate, the actual reciprocal-Eichler norm of the
literal log-shift wave is exactly the complete all-`n ≤ p` height-Gram
contraction.  In particular, every prime-power cross term is retained. -/
theorem packingLogShiftWave_ip_self_eq_heightGram
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (f : ℝ → ℝ) (psi : Fin H → ℝ) (t : ℝ) :
    M.toHeckeInnerProduct.ip
        (fun i => packingLogShiftWave S f psi (i, t))
        (fun i => packingLogShiftWave S f psi (i, t)) =
      ∑ m ∈ Finset.Icc 1 p, ∑ n ∈ Finset.Icc 1 p,
        polyaLogShiftTooth f m t * polyaLogShiftTooth f n t *
          RHClose.DeBruijnBudget.heightGram M.toHeckeInnerProduct psi m n := by
  change M.toHeckeInnerProduct.ip
      (completeHeckeWave S (Finset.Icc 1 p)
        (fun n => polyaLogShiftTooth f n t) psi)
      (completeHeckeWave S (Finset.Icc 1 p)
        (fun n => polyaLogShiftTooth f n t) psi) = _
  exact completeHeckeWave_ip_self_eq_heightGram S M.toHeckeInnerProduct
    (Finset.Icc 1 p) (fun n => polyaLogShiftTooth f n t) psi

/-- The ramified endpoint organizes the complete literal log-shift wave into
one negative interference term.  With the reciprocal Eichler weights, that
interference is exactly the negative full all-`n <= p` height Gram, so no
prime-power cross term is discarded. -/
theorem packingLogShiftWave_endpointInterference_eq_neg_heightGram
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (f : ℝ → ℝ) (psi : Fin H → ℝ) (t : ℝ)
    (hcell : realHeckeMatrix S p *ᵥ psi = -psi) :
    weightedPairing (fun i => 1 / M.weight i)
        (fun i => packingLogShiftWave S f psi (i, t))
        (realHeckeMatrix S p *ᵥ
          (fun i => packingLogShiftWave S f psi (i, t))) =
      -(∑ m ∈ Finset.Icc 1 p, ∑ n ∈ Finset.Icc 1 p,
        polyaLogShiftTooth f m t * polyaLogShiftTooth f n t *
          RHClose.DeBruijnBudget.heightGram M.toHeckeInnerProduct psi m n) := by
  change weightedPairing (fun i => 1 / M.weight i)
      (completeHeckeWave S (Finset.Icc 1 p)
        (fun n => polyaLogShiftTooth f n t) psi)
      (realHeckeMatrix S p *ᵥ
        completeHeckeWave S (Finset.Icc 1 p)
          (fun n => polyaLogShiftTooth f n t) psi) = _
  rw [completeWave_endpoint_interference S (Finset.Icc 1 p)
    (fun n => polyaLogShiftTooth f n t) (fun i => 1 / M.weight i) psi hcell]
  rw [← packingLogShiftWave_ip_self_eq_heightGram S M f psi t]
  change -RHClose.GlobalBornSquareChannel.weightedNormSquare
      (fun i => 1 / M.weight i)
        (completeHeckeWave S (Finset.Icc 1 p)
          (fun n => polyaLogShiftTooth f n t) psi) =
    -M.toHeckeInnerProduct.ip
        (completeHeckeWave S (Finset.Icc 1 p)
          (fun n => polyaLogShiftTooth f n t) psi)
        (completeHeckeWave S (Finset.Icc 1 p)
          (fun n => polyaLogShiftTooth f n t) psi)
  congr 1
  unfold RHClose.GlobalBornSquareChannel.weightedNormSquare
    HeckeEichlerMetric.toHeckeInnerProduct
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Integrated form of the preceding identity: the literal cell-by-throat
norm is the integrated complete height Gram, with no diagonalization or
discarding of cross-prime-power interference. -/
theorem integral_packingLogShiftWave_ip_self_eq_heightGram
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (f : ℝ → ℝ) (psi : Fin H → ℝ) :
    (∫ t : ℝ, M.toHeckeInnerProduct.ip
        (fun i => packingLogShiftWave S f psi (i, t))
        (fun i => packingLogShiftWave S f psi (i, t))) =
      ∫ t : ℝ, ∑ m ∈ Finset.Icc 1 p, ∑ n ∈ Finset.Icc 1 p,
        polyaLogShiftTooth f m t * polyaLogShiftTooth f n t *
          RHClose.DeBruijnBudget.heightGram M.toHeckeInnerProduct psi m n := by
  apply integral_congr_ae
  filter_upwards with t
  exact packingLogShiftWave_ip_self_eq_heightGram S M f psi t

/-- Integrated endpoint-interference form of the complete all-tooth Gram.
The equality is algebraic at every throat coordinate, so it needs no separate
integrability hypothesis. -/
theorem integral_packingLogShiftWave_endpointInterference_eq_neg_heightGram
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (f : ℝ → ℝ) (psi : Fin H → ℝ)
    (hcell : realHeckeMatrix S p *ᵥ psi = -psi) :
    (∫ t : ℝ, weightedPairing (fun i => 1 / M.weight i)
        (fun i => packingLogShiftWave S f psi (i, t))
        (realHeckeMatrix S p *ᵥ
          (fun i => packingLogShiftWave S f psi (i, t)))) =
      ∫ t : ℝ, -(∑ m ∈ Finset.Icc 1 p, ∑ n ∈ Finset.Icc 1 p,
        polyaLogShiftTooth f m t * polyaLogShiftTooth f n t *
          RHClose.DeBruijnBudget.heightGram M.toHeckeInnerProduct psi m n) := by
  apply integral_congr_ae
  filter_upwards with t
  exact packingLogShiftWave_endpointInterference_eq_neg_heightGram
    S M f psi t hcell

/-- Cell oddness of the seed makes the literal log-shift wave endpoint-odd. -/
theorem packingLogShiftWave_endpoint_odd (S : InvolutedHeckeTower H p)
    (f : ℝ → ℝ) (psi : Fin H → ℝ)
    (hcell : realHeckeMatrix S p *ᵥ psi = -psi) :
    endpointOnCell S (packingLogShiftWave S f psi) =
      -packingLogShiftWave S f psi := by
  exact fiberedCompleteHeckeWave_odd S (Finset.Icc 1 p)
    (polyaLogShiftTooth f) psi hcell

/-- The two genuine involutions act on separate factors.  For an even window
and a Fricke-odd cell seed, the complete amplitude is fixed by their diagonal
product `W_p tensor (t -> -t)`. -/
theorem packingLogShiftWave_diagonal_even (S : InvolutedHeckeTower H p)
    (f : ℝ → ℝ) (hf : Function.Even f) (psi : Fin H → ℝ)
    (hcell : realHeckeMatrix S p *ᵥ psi = -psi) :
    diagonalEndpointReflection S (fun t : ℝ => -t)
        (packingLogShiftWave S f psi) = packingLogShiftWave S f psi := by
  apply fiberedCompleteHeckeWave_diagonal_even S (Finset.Icc 1 p)
    (polyaLogShiftTooth f) psi (fun t : ℝ => -t) hcell
  intro n _ t
  exact polyaLogShiftTooth_odd f hf n t

#print axioms polyaLogShiftTooth_sq
#print axioms polyaLogShiftTooth_mul
#print axioms integral_midpointJump_sq_eq_weightedJump
#print axioms integral_polyaLogShiftTooth_sq
#print axioms diagonalPackingThroatEnergyTo_eq_fullWeightedPrimeEnergyTo
#print axioms packingLogShiftWave_ip_self_eq_heightGram
#print axioms integral_packingLogShiftWave_ip_self_eq_heightGram
#print axioms packingLogShiftWave_endpointInterference_eq_neg_heightGram
#print axioms integral_packingLogShiftWave_endpointInterference_eq_neg_heightGram
#print axioms polyaLogShiftTooth_odd
#print axioms packingLogShiftWave_endpoint_odd
#print axioms packingLogShiftWave_diagonal_even

end

end RHClose.GoldenPackingLogShift
