import OAI.NumberTheory.DirichletL.Detector.DetectorPlainUnmarkedField
import OAI.Bridge.PhotonHigh.Continuation
import OAI.Bridge.PhotonHigh.Detector.CentralDyadicWeight
import OAI.Bridge.PhotonHigh.Detector.CentralExponent
import OAI.Bridge.PhotonHigh.Detector.CentralMixedMargins
import OAI.Bridge.PhotonHigh.Detector.EulerRegion
import OAI.Bridge.PhotonHigh.Detector.FinalAssemblyData
import OAI.Bridge.PhotonHigh.Detector.FinalAssemblySource
import OAI.Bridge.PhotonHigh.Detector.FiniteProductBounds
import OAI.Bridge.PhotonHigh.Detector.FiniteProductX
import OAI.Bridge.PhotonHigh.Detector.GlobalCorrection
import OAI.Bridge.PhotonHigh.Detector.GlobalHolomorphic
import OAI.Bridge.PhotonHigh.Detector.GlobalRegion
import OAI.Bridge.PhotonHigh.Detector.GramFrequencySummation
import OAI.Bridge.PhotonHigh.Detector.HighRowsSelectedActual
import OAI.Bridge.PhotonHigh.Detector.HighRowsSelectedBound
import OAI.Bridge.PhotonHigh.Detector.HighRowsSelectedError
import OAI.Bridge.PhotonHigh.Detector.HighRowsSelectedRamified
import OAI.Bridge.PhotonHigh.Detector.HighRowsSelectedTerms
import OAI.Bridge.PhotonHigh.Detector.HighRowsSelectedUnramified
import OAI.Bridge.PhotonHigh.Detector.LowCentralTuple
import OAI.Bridge.PhotonHigh.Detector.LowCommonBound
import OAI.Bridge.PhotonHigh.Detector.LowGaussianCentral
import OAI.Bridge.PhotonHigh.Detector.LowGaussianDyad
import OAI.Bridge.PhotonHigh.Detector.LowGaussianRemote
import OAI.Bridge.PhotonHigh.Detector.LowGaussianSum
import OAI.Bridge.PhotonHigh.Detector.LowGramScale
import OAI.Bridge.PhotonHigh.Detector.LowInverseNormalize
import OAI.Bridge.PhotonHigh.Detector.LowNominalEnergy
import OAI.Bridge.PhotonHigh.Detector.LowNominalGeometry
import OAI.Bridge.PhotonHigh.Detector.LowNormalized
import OAI.Bridge.PhotonHigh.Detector.LowPhysicalInverseBound
import OAI.Bridge.PhotonHigh.Detector.LowReflectedLength
import OAI.Bridge.PhotonHigh.Detector.LowRemoteMass
import OAI.Bridge.PhotonHigh.Detector.LowSelectedBound
import OAI.Bridge.PhotonHigh.Detector.LowSlotScales
import OAI.Bridge.PhotonHigh.Detector.LowSourceScales
import OAI.Bridge.PhotonHigh.Detector.LowWindowBound
import OAI.Bridge.PhotonHigh.Detector.PrincipalContours
import OAI.Bridge.PhotonHigh.Detector.PrincipalNormalized
import OAI.Bridge.PhotonHigh.Detector.PrincipalPhysical
import OAI.Bridge.PhotonHigh.Detector.PrincipalPhysicalRemainder
import OAI.Bridge.PhotonHigh.Detector.PrincipalRemainderBounds
import OAI.Bridge.PhotonHigh.Detector.PrincipalResidueActual
import OAI.Bridge.PhotonHigh.Detector.PrincipalTransport
import OAI.Bridge.PhotonHigh.Detector.RayPoolThresholds
import OAI.Bridge.PhotonHigh.Hecke.CommonProbe
import OAI.Bridge.PhotonHigh.Hecke.Dirichlet
import OAI.Bridge.PhotonHigh.Hecke.Signal
import OAI.Bridge.PhotonHigh.Hecke.SignalBounds
import OAI.Bridge.PhotonHigh.Hecke.SignalIdentity
import OAI.Bridge.PhotonHigh.Hecke.SignalShift
import OAI.Bridge.PhotonHigh.Moments.DetectorEnergyInitialState
import OAI.Bridge.PhotonHigh.Moments.DetectorPlainCapacity
import OAI.Bridge.PhotonHigh.Moments.DetectorPlainExceptional
import OAI.Bridge.PhotonHigh.Moments.DetectorPlainMarkedState
import OAI.Bridge.PhotonHigh.Moments.DetectorPlainMomentParameters
import OAI.Bridge.PhotonHigh.Moments.DetectorPlainSlotProfile
import OAI.Bridge.PhotonHigh.Moments.NaturalFixedRaySourceFixedIdeal
import OAI.Bridge.PhotonHigh.Moments.NaturalFixedRaySourceFreeExceptional
import OAI.Bridge.PhotonHigh.ParametersCentralBudget
import OAI.Bridge.PhotonHigh.ParametersHighData
import OAI.Bridge.PhotonHigh.ParametersSlotLengths
import OAI.Bridge.PhotonHigh.PrimeRows.CanonicalCubeChoice
import OAI.Bridge.PhotonHigh.PrimeRows.CanonicalCubeReduction
import OAI.Bridge.PhotonHigh.PrimeRows.CanonicalRayCube
import OAI.Bridge.PhotonHigh.PrimeRows.CanonicalReduction
import OAI.Bridge.PhotonHigh.PrimeRows.CanonicalTails
import OAI.Bridge.PhotonHigh.PrimeRows.CentralErrorSaving
import OAI.Bridge.PhotonHigh.PrimeRows.CentralFiniteError
import OAI.Bridge.PhotonHigh.PrimeRows.CubeErrorSaving
import OAI.Bridge.PhotonHigh.PrimeRows.CubeFiniteError
import OAI.Bridge.PhotonHigh.PrimeRows.CubeNormalizer
import OAI.Bridge.PhotonHigh.PrimeRows.DyadBound
import OAI.Bridge.PhotonHigh.PrimeRows.DyadIntegral
import OAI.Bridge.PhotonHigh.PrimeRows.FixedIntegral
import OAI.Bridge.PhotonHigh.PrimeRows.GeometricTail
import OAI.Bridge.PhotonHigh.PrimeRows.LargeDyad
import OAI.Bridge.PhotonHigh.PrimeRows.LargeSaving
import OAI.Bridge.PhotonHigh.PrimeRows.LargeTail
import OAI.Bridge.PhotonHigh.PrimeRows.NonprincipalShift
import OAI.Bridge.PhotonHigh.PrimeRows.PhysicalBound
import OAI.Bridge.PhotonHigh.PrimeRows.PhysicalDyad
import OAI.Bridge.PhotonHigh.PrimeRows.PhysicalLargeTail
import OAI.Bridge.PhotonHigh.PrimeRows.PhysicalSmallTail
import OAI.Bridge.PhotonHigh.PrimeRows.Product
import OAI.Bridge.PhotonHigh.PrimeRows.SelectedBounds
import OAI.Bridge.PhotonHigh.PrimeRows.SlotSums
import OAI.Bridge.PhotonHigh.PrimeRows.SmallTail
import OAI.Bridge.PhotonHigh.PrimeRows.SourceTransport
import OAI.Bridge.PhotonHigh.PrimeRows.TailScales
import OAI.Bridge.PhotonHigh.PrimeRows.TupleBound
import OAI.Bridge.PhotonHigh.PrimeRows.TupleSums
import OAI.Bridge.PhotonHigh.PrimeRows.WGrowth
import OAI.Bridge.PhotonHigh.PrimeRows.WZTransport
import OAI.Bridge.PhotonHigh.PrincipalSignalComparison
import OAI.Bridge.PhotonHigh.PrincipalSlotEstimate
import OAI.Bridge.PhotonHigh.Reflection.LowBranchSum
import OAI.Bridge.PhotonHigh.Reflection.LowCaps
import OAI.Bridge.PhotonHigh.Reflection.LowChoiceEnergy
import OAI.Bridge.PhotonHigh.Reflection.LowCompletedFiber
import OAI.Bridge.PhotonHigh.Reflection.LowCompletedRows
import OAI.Bridge.PhotonHigh.Reflection.LowDyads
import OAI.Bridge.PhotonHigh.Reflection.LowExponent
import OAI.Bridge.PhotonHigh.Reflection.LowFixedMember
import OAI.Bridge.PhotonHigh.Reflection.LowFrozenEnergy
import OAI.Bridge.PhotonHigh.Reflection.LowFull
import OAI.Bridge.PhotonHigh.Reflection.LowFullBudget
import OAI.Bridge.PhotonHigh.Reflection.LowGlobalBudget
import OAI.Bridge.PhotonHigh.Reflection.LowInactiveEnergy
import OAI.Bridge.PhotonHigh.Reflection.LowMemberBudget
import OAI.Bridge.PhotonHigh.Reflection.LowMemberGeometry
import OAI.Bridge.PhotonHigh.Reflection.LowOriginalEnergy
import OAI.Bridge.PhotonHigh.Reflection.LowRetained
import OAI.Bridge.PhotonHigh.Reflection.LowRetainedBudget
import OAI.Bridge.PhotonHigh.Reflection.LowSector
import OAI.Bridge.PhotonHigh.Supremum

/-! Photon-geometry copy of `OAI.NumberTheory.DirichletL.Detector.DetectorPlainUnmarkedField` (generated by `scripts/gen_photon_high.py`; see `Bridge/PhotonGeometry.lean`). -/

namespace OAI

noncomputable section
open scoped Classical BigOperators SchwartzMap
open Filter

namespace SevenEighths.ProbeDetectorPlainUnmarkedField
open HeckeDyadic HeckeRowClosure HeckeInverseAmplification
open CenteredMomentDetectorPlainFiberSource
open HeckeFamily HeckeDetectorRawFiber HeckeDetectorBatch ProbeHighRowFamily
open HeckeDetectorRowwisePolynomial HeckeDetectorDyadicProfiles
open CenteredMomentDetectorDictionary CenteredMomentDetectorEnergyInitialState
open CenteredMomentDetectorPlainExceptional CenteredMomentDetectorPlainUnmarkedState
open CenteredMomentDetectorPlainMomentParameters CenteredMomentDetectorPlainProfileControl
open CenteredMomentEnergyState CenteredMomentEnergyBands CenteredMomentNaturalFixedRaySource
open QuadraticInitialBound
local notation "O" => HeckeFamily.O




variable {Δ:ℝ}

theorem retained_unmarked_bound_photon (D:Parameters.HighData_photon Δ)
    {M:Ideal O}[NeZero M]{H:Subgroup (O⧸M)ˣ}{Label:Type*}
    {U a tstar T heightAllowance:ℝ}{i:ℕ}
    (F:Fiber M H Label (Fin D.N) U a D.ε tstar T heightAllowance i)
    (η:Character)(Q:Ideal O)(hU:1<U)
    (hη:(η.modulus.absNorm:ℝ)≤U^(delta_photon D))
    (degree:ℕ)(S:Finset (ℕ×ℕ))(A:ℝ)
    (hzero:ZeroAt Q (1/4) (9/4) radialSupportUpper 0 1 2 (stageError_photon D) U degree S A)
    (j k:ℕ)(σ t:ℝ):
    retainedSourceEnergy (initialKeep η Q) F η ∅ j k σ t radialMajorant ≤
      A*diagonalControl radialMajorant*(detectorProfiles F.reverse j k σ t).control S ^2*
        U^(max 1 (2*F.m)+delta_photon D+stageError_photon D) := by
  let s:=state F η Q radialMajorant radialSupportUpper (delta_photon D) hU.le
    (fixed_parameters_photon D).1.le radialSupportUpper_spec.2 radialMajorant_nonneg hη
  have hs:=unmarked_state_admission_photon D F η Q radialMajorant radialSupportUpper hU
    radialSupportUpper_spec.2 radialMajorant_nonneg hη
  have hwidth:s.width=max 1 (2*F.m)+delta_photon D:=hs.2.2.2.2.2.2.1
  have hband:s.width≤2:=hs.2.2.2.2.2.2.2.2.1
  have hscale:1≤U^F.m ∧ U^F.m≤U:=⟨hs.2.2.2.2.2.2.2.2.2.1,hs.2.2.2.2.2.2.2.2.2.2.1⟩
  have hz:=hzero s rfl hband (detectorProfiles F.reverse j k σ t) 0 (U^F.m) (U^F.m)
    (zero_lt_one.trans_le hscale.1) (zero_lt_one.trans_le hscale.1)
    (by simpa only [Real.rpow_one] using hscale.2)
    (by simpa only [Real.rpow_one] using hscale.2)
  rw [actual_source_eq F η Q radialMajorant radialSupportUpper (delta_photon D) hU.le
    (fixed_parameters_photon D).1.le radialSupportUpper_spec.2 radialMajorant_nonneg hη j k σ t]
  have hrad:s.radial.profile=radialMajorant:=rfl
  simpa only [hwidth,hrad,norm_zero,add_zero,one_pow,mul_one] using hz


end SevenEighths.ProbeDetectorPlainUnmarkedField

end

end OAI
