import OAI.NumberTheory.DirichletL.Detector.FinalAssemblyUnconditional
import OAI.Bridge.HalfChain.Continuation
import OAI.Bridge.HalfChain.Detector.CentralClassArithmetic
import OAI.Bridge.HalfChain.Detector.CentralClassPartition
import OAI.Bridge.HalfChain.Detector.CentralCubeNorm
import OAI.Bridge.HalfChain.Detector.CentralExponent
import OAI.Bridge.HalfChain.Detector.CentralMixedMargins
import OAI.Bridge.HalfChain.Detector.CentralPrimeSum
import OAI.Bridge.HalfChain.Detector.CompensationActual
import OAI.Bridge.HalfChain.Detector.DetectorBatch
import OAI.Bridge.HalfChain.Detector.DetectorInverseFields
import OAI.Bridge.HalfChain.Detector.DetectorInverseMarkedField
import OAI.Bridge.HalfChain.Detector.DetectorInverseRawField
import OAI.Bridge.HalfChain.Detector.DetectorMomentPrimeGeometry
import OAI.Bridge.HalfChain.Detector.DetectorPlainMarkedFineField
import OAI.Bridge.HalfChain.Detector.DetectorPlainUnmarkedField
import OAI.Bridge.HalfChain.Detector.DetectorPlainUnmarkedRestrictedField
import OAI.Bridge.HalfChain.Detector.EulerRegion
import OAI.Bridge.HalfChain.Detector.FinalAssemblyArithmetic
import OAI.Bridge.HalfChain.Detector.FinalAssemblyCertifiedBands
import OAI.Bridge.HalfChain.Detector.FinalAssemblyChosenData
import OAI.Bridge.HalfChain.Detector.FinalAssemblyClass
import OAI.Bridge.HalfChain.Detector.FinalAssemblyCollected
import OAI.Bridge.HalfChain.Detector.FinalAssemblyCountParameters
import OAI.Bridge.HalfChain.Detector.FinalAssemblyData
import OAI.Bridge.HalfChain.Detector.FinalAssemblyFixedHigh
import OAI.Bridge.HalfChain.Detector.FinalAssemblyHigh
import OAI.Bridge.HalfChain.Detector.FinalAssemblyIntegral
import OAI.Bridge.HalfChain.Detector.FinalAssemblyMomentInput
import OAI.Bridge.HalfChain.Detector.FinalAssemblyNormalized
import OAI.Bridge.HalfChain.Detector.FinalAssemblySource
import OAI.Bridge.HalfChain.Detector.FinalAssemblySourceCount
import OAI.Bridge.HalfChain.Detector.FiniteProductBounds
import OAI.Bridge.HalfChain.Detector.FiniteProductX
import OAI.Bridge.HalfChain.Detector.GlobalCorrection
import OAI.Bridge.HalfChain.Detector.GlobalHolomorphic
import OAI.Bridge.HalfChain.Detector.GlobalRegion
import OAI.Bridge.HalfChain.Detector.HighLFactorization
import OAI.Bridge.HalfChain.Detector.HighRowsSelectedActual
import OAI.Bridge.HalfChain.Detector.HighRowsSelectedBound
import OAI.Bridge.HalfChain.Detector.HighRowsSelectedError
import OAI.Bridge.HalfChain.Detector.HighRowsSelectedRamified
import OAI.Bridge.HalfChain.Detector.HighRowsSelectedTerms
import OAI.Bridge.HalfChain.Detector.HighRowsSelectedUnramified
import OAI.Bridge.HalfChain.Detector.LowCentralTuple
import OAI.Bridge.HalfChain.Detector.LowCommonBound
import OAI.Bridge.HalfChain.Detector.LowGaussianCentral
import OAI.Bridge.HalfChain.Detector.LowGaussianDyad
import OAI.Bridge.HalfChain.Detector.LowGaussianSum
import OAI.Bridge.HalfChain.Detector.LowGramScale
import OAI.Bridge.HalfChain.Detector.LowNormalized
import OAI.Bridge.HalfChain.Detector.LowSlotScales
import OAI.Bridge.HalfChain.Detector.LowSourceScales
import OAI.Bridge.HalfChain.Detector.LowWindowBound
import OAI.Bridge.HalfChain.Detector.MarkedProduct
import OAI.Bridge.HalfChain.Detector.PrincipalContours
import OAI.Bridge.HalfChain.Detector.PrincipalInput
import OAI.Bridge.HalfChain.Detector.PrincipalNormalized
import OAI.Bridge.HalfChain.Detector.PrincipalPhysical
import OAI.Bridge.HalfChain.Detector.PrincipalPhysicalRemainder
import OAI.Bridge.HalfChain.Detector.PrincipalRemainderBounds
import OAI.Bridge.HalfChain.Detector.PrincipalResidueActual
import OAI.Bridge.HalfChain.Detector.PrincipalTransport
import OAI.Bridge.HalfChain.Detector.RayPoolGood
import OAI.Bridge.HalfChain.Detector.RayPoolThresholds
import OAI.Bridge.HalfChain.Detector.SourceAmplitudeClasses
import OAI.Bridge.HalfChain.Detector.SourceBatch
import OAI.Bridge.HalfChain.Detector.SourceExclusions
import OAI.Bridge.HalfChain.Detector.SpectralCompensation
import OAI.Bridge.HalfChain.Detector.TuplePrincipal
import OAI.Bridge.HalfChain.Dictionary.InverseMarkedReferenceDeletedEnergy
import OAI.Bridge.HalfChain.Dictionary.InverseMarkedReferenceFiberEnergy
import OAI.Bridge.HalfChain.Dictionary.InverseMarkedReferencePrimeGates
import OAI.Bridge.HalfChain.Hecke.CommonProbe
import OAI.Bridge.HalfChain.Hecke.DetectorCountFromMoments
import OAI.Bridge.HalfChain.Hecke.DetectorFixedAmplitudeCount
import OAI.Bridge.HalfChain.Hecke.DetectorRowCountCrossing
import OAI.Bridge.HalfChain.Hecke.DetectorRowCountOptimization
import OAI.Bridge.HalfChain.Hecke.Dirichlet
import OAI.Bridge.HalfChain.Hecke.Signal
import OAI.Bridge.HalfChain.Hecke.SignalBounds
import OAI.Bridge.HalfChain.Hecke.SignalIdentity
import OAI.Bridge.HalfChain.Hecke.SignalShift
import OAI.Bridge.HalfChain.Moments.DetectorEnergyInitialState
import OAI.Bridge.HalfChain.Moments.DetectorPlainCapacity
import OAI.Bridge.HalfChain.Moments.DetectorPlainExceptional
import OAI.Bridge.HalfChain.Moments.DetectorPlainMarkedState
import OAI.Bridge.HalfChain.Moments.DetectorPlainMomentParameters
import OAI.Bridge.HalfChain.Moments.DetectorPlainSlotProfile
import OAI.Bridge.HalfChain.Moments.NaturalFixedRaySourceFixedIdeal
import OAI.Bridge.HalfChain.Moments.NaturalFixedRaySourceFreeExceptional
import OAI.Bridge.HalfChain.ParametersCentralBudget
import OAI.Bridge.HalfChain.ParametersFixedSource
import OAI.Bridge.HalfChain.ParametersHighData
import OAI.Bridge.HalfChain.ParametersHighDataFine
import OAI.Bridge.HalfChain.PrimeRows.Agreement
import OAI.Bridge.HalfChain.PrimeRows.BufferedBin
import OAI.Bridge.HalfChain.PrimeRows.BufferedContour
import OAI.Bridge.HalfChain.PrimeRows.BufferedGrowth
import OAI.Bridge.HalfChain.PrimeRows.BufferedHeightGrowth
import OAI.Bridge.HalfChain.PrimeRows.BufferedIntegral
import OAI.Bridge.HalfChain.PrimeRows.BufferedJoinDecay
import OAI.Bridge.HalfChain.PrimeRows.BufferedJoins
import OAI.Bridge.HalfChain.PrimeRows.CanonicalCubeChoice
import OAI.Bridge.HalfChain.PrimeRows.CanonicalCubeReduction
import OAI.Bridge.HalfChain.PrimeRows.CanonicalRayCube
import OAI.Bridge.HalfChain.PrimeRows.CanonicalReduction
import OAI.Bridge.HalfChain.PrimeRows.CanonicalTails
import OAI.Bridge.HalfChain.PrimeRows.CentralCosts
import OAI.Bridge.HalfChain.PrimeRows.CentralCube
import OAI.Bridge.HalfChain.PrimeRows.CentralError
import OAI.Bridge.HalfChain.PrimeRows.CentralIntegral
import OAI.Bridge.HalfChain.PrimeRows.CentralProduct
import OAI.Bridge.HalfChain.PrimeRows.CentralRectangle
import OAI.Bridge.HalfChain.PrimeRows.CentralSupportedSplit
import OAI.Bridge.HalfChain.PrimeRows.CentralTargetCost
import OAI.Bridge.HalfChain.PrimeRows.CentralWTail
import OAI.Bridge.HalfChain.PrimeRows.CentralZTail
import OAI.Bridge.HalfChain.PrimeRows.CoarseAmplitude
import OAI.Bridge.HalfChain.PrimeRows.CoarsePhysical
import OAI.Bridge.HalfChain.PrimeRows.CoarseUniform
import OAI.Bridge.HalfChain.PrimeRows.Continuation
import OAI.Bridge.HalfChain.PrimeRows.CubeBinPartition
import OAI.Bridge.HalfChain.PrimeRows.CubeCalibration
import OAI.Bridge.HalfChain.PrimeRows.CubeCommonProfile
import OAI.Bridge.HalfChain.PrimeRows.CubeErrorSaving
import OAI.Bridge.HalfChain.PrimeRows.CubeFiniteError
import OAI.Bridge.HalfChain.PrimeRows.CubeFiniteIntegral
import OAI.Bridge.HalfChain.PrimeRows.CubeFixedPrimes
import OAI.Bridge.HalfChain.PrimeRows.CubeFloorArithmetic
import OAI.Bridge.HalfChain.PrimeRows.CubeFloorCollected
import OAI.Bridge.HalfChain.PrimeRows.CubeFloorGlobal
import OAI.Bridge.HalfChain.PrimeRows.CubeFloorGlobalIntegral
import OAI.Bridge.HalfChain.PrimeRows.CubeFloorNormalized
import OAI.Bridge.HalfChain.PrimeRows.CubeFloorSaving
import OAI.Bridge.HalfChain.PrimeRows.CubeNormalizer
import OAI.Bridge.HalfChain.PrimeRows.CubePrimeBound
import OAI.Bridge.HalfChain.PrimeRows.CubeSupportedWitness
import OAI.Bridge.HalfChain.PrimeRows.DetectorReady
import OAI.Bridge.HalfChain.PrimeRows.DyadBound
import OAI.Bridge.HalfChain.PrimeRows.DyadIntegral
import OAI.Bridge.HalfChain.PrimeRows.FirstBoundary
import OAI.Bridge.HalfChain.PrimeRows.FirstContinuation
import OAI.Bridge.HalfChain.PrimeRows.FirstIntegral
import OAI.Bridge.HalfChain.PrimeRows.FirstJoint
import OAI.Bridge.HalfChain.PrimeRows.FirstTail
import OAI.Bridge.HalfChain.PrimeRows.FirstTransport
import OAI.Bridge.HalfChain.PrimeRows.FirstWGrowth
import OAI.Bridge.HalfChain.PrimeRows.FirstWShift
import OAI.Bridge.HalfChain.PrimeRows.FixedIntegral
import OAI.Bridge.HalfChain.PrimeRows.HorizontalIntegral
import OAI.Bridge.HalfChain.PrimeRows.IteratedShift
import OAI.Bridge.HalfChain.PrimeRows.LargeDyad
import OAI.Bridge.HalfChain.PrimeRows.LargeSaving
import OAI.Bridge.HalfChain.PrimeRows.LargeTail
import OAI.Bridge.HalfChain.PrimeRows.MarkedContinuation
import OAI.Bridge.HalfChain.PrimeRows.MarkedExclusions
import OAI.Bridge.HalfChain.PrimeRows.MarkedHolomorphic
import OAI.Bridge.HalfChain.PrimeRows.Measurable
import OAI.Bridge.HalfChain.PrimeRows.NonfloorCount
import OAI.Bridge.HalfChain.PrimeRows.NonfloorExponent
import OAI.Bridge.HalfChain.PrimeRows.NonfloorTransport
import OAI.Bridge.HalfChain.PrimeRows.NonprincipalBoundary
import OAI.Bridge.HalfChain.PrimeRows.NonprincipalContour
import OAI.Bridge.HalfChain.PrimeRows.NonprincipalShift
import OAI.Bridge.HalfChain.PrimeRows.NormalizedTransport
import OAI.Bridge.HalfChain.PrimeRows.NormalizedTransportSaving
import OAI.Bridge.HalfChain.PrimeRows.PhysicalBound
import OAI.Bridge.HalfChain.PrimeRows.PhysicalDyad
import OAI.Bridge.HalfChain.PrimeRows.PhysicalLargeTail
import OAI.Bridge.HalfChain.PrimeRows.PhysicalPartition
import OAI.Bridge.HalfChain.PrimeRows.PhysicalSmallTail
import OAI.Bridge.HalfChain.PrimeRows.Product
import OAI.Bridge.HalfChain.PrimeRows.RestoreCorrection
import OAI.Bridge.HalfChain.PrimeRows.ScalarGrowth
import OAI.Bridge.HalfChain.PrimeRows.SelectedBounds
import OAI.Bridge.HalfChain.PrimeRows.SlotSums
import OAI.Bridge.HalfChain.PrimeRows.SmallDyad
import OAI.Bridge.HalfChain.PrimeRows.SmallTail
import OAI.Bridge.HalfChain.PrimeRows.SourceTransport
import OAI.Bridge.HalfChain.PrimeRows.TupleBound
import OAI.Bridge.HalfChain.PrimeRows.TupleFactor
import OAI.Bridge.HalfChain.PrimeRows.TupleGrowth
import OAI.Bridge.HalfChain.PrimeRows.TupleSums
import OAI.Bridge.HalfChain.PrimeRows.UniformError
import OAI.Bridge.HalfChain.PrimeRows.UniformJoins
import OAI.Bridge.HalfChain.PrimeRows.UniformSlices
import OAI.Bridge.HalfChain.PrimeRows.UniformTail
import OAI.Bridge.HalfChain.PrimeRows.WGrowth
import OAI.Bridge.HalfChain.PrimeRows.WZTransport
import OAI.Bridge.HalfChain.PrimeRows.WeightedTuple
import OAI.Bridge.HalfChain.PrimeRows.XBoundary
import OAI.Bridge.HalfChain.PrimeRows.XGrowth
import OAI.Bridge.HalfChain.PrimeRows.XShift
import OAI.Bridge.HalfChain.PrimeRows.ZBoundary
import OAI.Bridge.HalfChain.PrimeRows.ZContour
import OAI.Bridge.HalfChain.PrimeRows.ZGrowth
import OAI.Bridge.HalfChain.PrimeRows.ZShift
import OAI.Bridge.HalfChain.PrincipalSignalComparison
import OAI.Bridge.HalfChain.PrincipalSlotEstimate
import OAI.Bridge.HalfChain.Supremum

/-! Boundary copy of `OAI.NumberTheory.DirichletL.Detector.FinalAssemblyUnconditional` at θ = 1/2 (generated by `scripts/gen_half.py`, config `half_patches`). -/

namespace OAI

noncomputable section
open scoped Classical BigOperators SchwartzMap ContDiff ComplexConjugate

namespace SevenEighths.ProbeFinalAssemblyUnconditional
open ProbeFinalAssembly ProbeFinalAssemblyCertifiedBands
open CenteredMomentEnergyCertifiedExistence CenteredMomentDetectorPlainMomentParameters
open CenteredMomentDetectorPlainSlotProfile

/-- **Open input at θ = ½: the band below `51/100`.** OpenAI's terminal energy certificate
(`CenteredMomentEnergyCertifiedExistence.terminal_certificate`, hypothesis `hbeta`) needs `51/100 ≤ β`; at θ = ½ the case
`½ < β < 51/100` is not covered. -/
theorem terminal_band_half (hβ : 1/2 < HeckeZeroSupremum.beta) : (51/100:ℝ) ≤ HeckeZeroSupremum.beta := by
  sorry

theorem detector_certified_bands_half:DetectorCertifiedBands_half:=by
  intro hβ D _hfine F bΦ hbΦ
  have hp:=fixed_parameters_half D
  apply terminal_certificate (α:=Fin D.N) F.modulus ⊤ le_top
    (fun x=>conj (F.W x)) 1 2 (1/4) (9/4) bΦ 0 1 (33/50) (33/50) 2
      (kappaPlain_half D) (stageError_half D)
  · norm_num
  · exact conjugate_source_support_half F
  · exact Complex.conjCLE.contDiff.comp (F.W.smooth ⊤)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact hbΦ
  · norm_num
  · norm_num
  · exact hp.2.2.2.2.1.le
  · exact hp.2.2.1
  · linarith [terminal_band_half hβ]
  · unfold kappaPlain_half
    linarith


theorem zeta_nonzero_half (s:ℂ)(hs:(1/2:ℝ)<s.re):riemannZeta s≠0:=
  zeta_of_certified_half detector_certified_bands_half s hs

end SevenEighths.ProbeFinalAssemblyUnconditional

end

end OAI
