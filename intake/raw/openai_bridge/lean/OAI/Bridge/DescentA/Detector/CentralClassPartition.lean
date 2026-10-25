import OAI.NumberTheory.DirichletL.Detector.CentralClassPartition
import OAI.Bridge.DescentA.Continuation
import OAI.Bridge.DescentA.Detector.CentralClassArithmetic
import OAI.Bridge.DescentA.Detector.CentralCubeNorm
import OAI.Bridge.DescentA.Detector.CentralExponent
import OAI.Bridge.DescentA.Detector.CentralPrimeSum
import OAI.Bridge.DescentA.Detector.CompensationActual
import OAI.Bridge.DescentA.Detector.EulerRegion
import OAI.Bridge.DescentA.Detector.FiniteProductBounds
import OAI.Bridge.DescentA.Detector.GlobalCorrection
import OAI.Bridge.DescentA.Detector.GlobalHolomorphic
import OAI.Bridge.DescentA.Detector.GlobalRegion
import OAI.Bridge.DescentA.Detector.HighLFactorization
import OAI.Bridge.DescentA.Detector.HighRowsSelectedActual
import OAI.Bridge.DescentA.Detector.HighRowsSelectedBound
import OAI.Bridge.DescentA.Detector.HighRowsSelectedError
import OAI.Bridge.DescentA.Detector.HighRowsSelectedRamified
import OAI.Bridge.DescentA.Detector.HighRowsSelectedTerms
import OAI.Bridge.DescentA.Detector.HighRowsSelectedUnramified
import OAI.Bridge.DescentA.Detector.MarkedProduct
import OAI.Bridge.DescentA.Detector.PrincipalResidueActual
import OAI.Bridge.DescentA.Detector.RayPoolGood
import OAI.Bridge.DescentA.Detector.SourceExclusions
import OAI.Bridge.DescentA.Detector.SpectralCompensation
import OAI.Bridge.DescentA.Detector.TuplePrincipal
import OAI.Bridge.DescentA.Hecke.DetectorRowCountCrossing
import OAI.Bridge.DescentA.Hecke.DetectorRowCountOptimization
import OAI.Bridge.DescentA.Hecke.Signal
import OAI.Bridge.DescentA.Hecke.SignalBounds
import OAI.Bridge.DescentA.Hecke.SignalShift
import OAI.Bridge.DescentA.PrimeRows.Agreement
import OAI.Bridge.DescentA.PrimeRows.BufferedBin
import OAI.Bridge.DescentA.PrimeRows.BufferedContour
import OAI.Bridge.DescentA.PrimeRows.BufferedGrowth
import OAI.Bridge.DescentA.PrimeRows.BufferedHeightGrowth
import OAI.Bridge.DescentA.PrimeRows.BufferedIntegral
import OAI.Bridge.DescentA.PrimeRows.BufferedJoinDecay
import OAI.Bridge.DescentA.PrimeRows.BufferedJoins
import OAI.Bridge.DescentA.PrimeRows.CanonicalCubeChoice
import OAI.Bridge.DescentA.PrimeRows.CanonicalCubeReduction
import OAI.Bridge.DescentA.PrimeRows.CanonicalRayCube
import OAI.Bridge.DescentA.PrimeRows.CanonicalReduction
import OAI.Bridge.DescentA.PrimeRows.CanonicalTails
import OAI.Bridge.DescentA.PrimeRows.CentralCosts
import OAI.Bridge.DescentA.PrimeRows.CentralCube
import OAI.Bridge.DescentA.PrimeRows.CentralError
import OAI.Bridge.DescentA.PrimeRows.CentralIntegral
import OAI.Bridge.DescentA.PrimeRows.CentralProduct
import OAI.Bridge.DescentA.PrimeRows.CentralRectangle
import OAI.Bridge.DescentA.PrimeRows.CentralTargetCost
import OAI.Bridge.DescentA.PrimeRows.CentralWTail
import OAI.Bridge.DescentA.PrimeRows.CentralZTail
import OAI.Bridge.DescentA.PrimeRows.CoarseAmplitude
import OAI.Bridge.DescentA.PrimeRows.CoarsePhysical
import OAI.Bridge.DescentA.PrimeRows.CoarseUniform
import OAI.Bridge.DescentA.PrimeRows.Continuation
import OAI.Bridge.DescentA.PrimeRows.CubeBinPartition
import OAI.Bridge.DescentA.PrimeRows.CubeCalibration
import OAI.Bridge.DescentA.PrimeRows.CubeCommonProfile
import OAI.Bridge.DescentA.PrimeRows.CubeErrorSaving
import OAI.Bridge.DescentA.PrimeRows.CubeFiniteError
import OAI.Bridge.DescentA.PrimeRows.CubeFiniteIntegral
import OAI.Bridge.DescentA.PrimeRows.CubeFixedPrimes
import OAI.Bridge.DescentA.PrimeRows.CubePrimeBound
import OAI.Bridge.DescentA.PrimeRows.DyadBound
import OAI.Bridge.DescentA.PrimeRows.DyadIntegral
import OAI.Bridge.DescentA.PrimeRows.FirstBoundary
import OAI.Bridge.DescentA.PrimeRows.FirstContinuation
import OAI.Bridge.DescentA.PrimeRows.FirstIntegral
import OAI.Bridge.DescentA.PrimeRows.FirstJoint
import OAI.Bridge.DescentA.PrimeRows.FirstTail
import OAI.Bridge.DescentA.PrimeRows.FirstTransport
import OAI.Bridge.DescentA.PrimeRows.FirstWGrowth
import OAI.Bridge.DescentA.PrimeRows.FirstWShift
import OAI.Bridge.DescentA.PrimeRows.FixedIntegral
import OAI.Bridge.DescentA.PrimeRows.HorizontalIntegral
import OAI.Bridge.DescentA.PrimeRows.IteratedShift
import OAI.Bridge.DescentA.PrimeRows.LargeDyad
import OAI.Bridge.DescentA.PrimeRows.LargeSaving
import OAI.Bridge.DescentA.PrimeRows.LargeTail
import OAI.Bridge.DescentA.PrimeRows.MarkedContinuation
import OAI.Bridge.DescentA.PrimeRows.MarkedExclusions
import OAI.Bridge.DescentA.PrimeRows.MarkedHolomorphic
import OAI.Bridge.DescentA.PrimeRows.Measurable
import OAI.Bridge.DescentA.PrimeRows.NonprincipalBoundary
import OAI.Bridge.DescentA.PrimeRows.NonprincipalContour
import OAI.Bridge.DescentA.PrimeRows.NonprincipalShift
import OAI.Bridge.DescentA.PrimeRows.PhysicalBound
import OAI.Bridge.DescentA.PrimeRows.PhysicalDyad
import OAI.Bridge.DescentA.PrimeRows.PhysicalLargeTail
import OAI.Bridge.DescentA.PrimeRows.PhysicalPartition
import OAI.Bridge.DescentA.PrimeRows.PhysicalSmallTail
import OAI.Bridge.DescentA.PrimeRows.Product
import OAI.Bridge.DescentA.PrimeRows.RestoreCorrection
import OAI.Bridge.DescentA.PrimeRows.ScalarGrowth
import OAI.Bridge.DescentA.PrimeRows.SelectedBounds
import OAI.Bridge.DescentA.PrimeRows.SlotSums
import OAI.Bridge.DescentA.PrimeRows.SmallDyad
import OAI.Bridge.DescentA.PrimeRows.SmallTail
import OAI.Bridge.DescentA.PrimeRows.SourceTransport
import OAI.Bridge.DescentA.PrimeRows.TupleBound
import OAI.Bridge.DescentA.PrimeRows.TupleFactor
import OAI.Bridge.DescentA.PrimeRows.TupleGrowth
import OAI.Bridge.DescentA.PrimeRows.TupleSums
import OAI.Bridge.DescentA.PrimeRows.UniformError
import OAI.Bridge.DescentA.PrimeRows.UniformJoins
import OAI.Bridge.DescentA.PrimeRows.UniformSlices
import OAI.Bridge.DescentA.PrimeRows.UniformTail
import OAI.Bridge.DescentA.PrimeRows.WGrowth
import OAI.Bridge.DescentA.PrimeRows.WZTransport
import OAI.Bridge.DescentA.PrimeRows.WeightedTuple
import OAI.Bridge.DescentA.PrimeRows.XBoundary
import OAI.Bridge.DescentA.PrimeRows.XGrowth
import OAI.Bridge.DescentA.PrimeRows.XShift
import OAI.Bridge.DescentA.PrimeRows.ZBoundary
import OAI.Bridge.DescentA.PrimeRows.ZContour
import OAI.Bridge.DescentA.PrimeRows.ZGrowth
import OAI.Bridge.DescentA.PrimeRows.ZShift
import OAI.Bridge.DescentA.PrincipalSignalComparison
import OAI.Bridge.DescentA.PrincipalSlotEstimate
import OAI.Bridge.DescentA.Supremum

/-! Boundary copy of `OAI.NumberTheory.DirichletL.Detector.CentralClassPartition` at θ = 18001/24000 (generated by `scripts/gen_half.py`, config `descA_patches`). -/

namespace OAI

noncomputable section
open scoped Classical BigOperators
namespace SevenEighths.ProbeHighRowFamily
open HeckeFamily HeckeInverseAmplification ProbePhysical ProbeMellinBoundary
open HeckeDetectorAmplitudeFirst HeckeDetectorFiberPartition


lemma cubeArithmeticSum_amplitude_partition_descA {N : ℕ} {Slot : Type*}
    (S : Finset (Ideal O)) (hS : SourceExclusions_descA S) (hmax : ∀P∈S,P.IsMaximal)
    (η : Character) (rows : Finset FreeRow) (T : Fin N→Finset ProbePhysical.PrimeIdeal)
    (hT : ∀j P,P∈T j→P.val∉S) (W : Fin N→ℝ→ℂ) (Yp : Fin N→ℝ)
    (a e : ℝ) (t : HeightSpace) (slots : Finset Slot) (U cap mesh : ℝ)
    (hm : 0< mesh) (widths : Slot→ℝ) (Q : FreeRow→Slot→ℂ) :
    cubeArithmeticSum_descA S hS hmax η rows T hT W Yp a e t=
      ∑bin : BinLabel slots cap mesh,cubeArithmeticSum_descA S hS hmax η
        (amplitudeRows rows slots U cap mesh hm widths Q bin) T hT W Yp a e t := by
  unfold cubeArithmeticSum_descA
  exact sum_amplitudeRows rows slots U cap mesh hm widths Q _

theorem cubeArithmeticSum_class_uniform_descA {N : ℕ} {Slot : Type*}
    (S : Finset (Ideal O)) (hS : SourceExclusions_descA S) (hmax : ∀P∈S,P.IsMaximal)
    (η : Character) (rows : Finset FreeRow) (T : Fin N→Finset ProbePhysical.PrimeIdeal)
    (hT : ∀j P,P∈T j→P.val∉S) (W : Fin N→ℝ→ℂ) (Yp : Fin N→ℝ)
    (a e : ℝ) (t : HeightSpace) (slots : Finset Slot) (U cap mesh : ℝ)
    (hm : 0< mesh) (hcap : cap≤1/2) (widths : Slot→ℝ) (Q : FreeRow→Slot→ℂ)
    (A : ℝ) (hA : 0≤ A)
    (hclass : ∀bin : BinLabel slots cap mesh,
      (amplitudeRows rows slots U cap mesh hm widths Q bin).Nonempty →
      ‖cubeArithmeticSum_descA S hS hmax η (amplitudeRows rows slots U cap mesh hm widths Q bin)
        T hT W Yp a e t‖≤ A) :
    ‖cubeArithmeticSum_descA S hS hmax η rows T hT W Yp a e t‖≤
      (HeckeDetectorClassBudget.alphabetBound mesh:ℝ)^slots.card*A := by
  rw [cubeArithmeticSum_amplitude_partition_descA S hS hmax η rows T hT W Yp a e t slots U cap mesh hm widths Q]
  calc
    _ ≤ ∑bin : BinLabel slots cap mesh,A := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro bin _
      by_cases hn : (amplitudeRows rows slots U cap mesh hm widths Q bin).Nonempty
      · exact hclass bin hn
      · have he := Finset.not_nonempty_iff_eq_empty.mp hn
        simpa only [he,cubeArithmeticSum_descA,Finset.sum_empty,norm_zero] using hA
    _ = (Fintype.card (BinLabel slots cap mesh):ℝ)*A := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hA
      exact_mod_cast HeckeDetectorClassBudget.bin_card_le slots cap mesh hcap hm
end SevenEighths.ProbeHighRowFamily

end

end OAI
