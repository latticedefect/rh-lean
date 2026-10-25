import OAI.NumberTheory.DirichletL.Moments.NaturalFixedRaySourceFixedIdeal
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

/-! Photon-geometry copy of `OAI.NumberTheory.DirichletL.Moments.NaturalFixedRaySourceFixedIdeal` (generated by `scripts/gen_photon_high.py`; see `Bridge/PhotonGeometry.lean`). -/

namespace OAI

noncomputable section
open scoped Classical BigOperators

namespace SevenEighths.CenteredMomentNaturalFixedRaySource
open HeckeFamily HeckeInverseAmplification ProbeHighRowFamily
open CenteredMomentDetectorDictionary CenteredMomentNaturalRowSource
open CenteredExceptionalProfile CenteredMomentSecondHeightFamily ConcretePrimeRowBridge
local notation "O" => HeckeFamily.O

variable {Δ : ℝ} {D : Parameters.HighData_photon Δ}

def sourceFixedIdeal_photon (F : ProbeFinalAssembly.SourceData_photon D) : Ideal O :=
  F.modulus⊓Ideal.span {(72:O)}

lemma sourceFixedIdeal_ne_zero_photon (F : ProbeFinalAssembly.SourceData_photon D) : sourceFixedIdeal_photon F≠0 :=
  Ideal.inf_ne_bot_of_ne_bot (NeZero.ne F.modulus)
    (Ideal.span_singleton_eq_bot.not.mpr (by norm_num : (72:O)≠0))

lemma sourceFixedIdeal_ne_top_photon (F : ProbeFinalAssembly.SourceData_photon D) : sourceFixedIdeal_photon F≠⊤ := by
  have hmem : Ideal.span {goodLambda}∈F.S := by
    apply F.exclusions.bad
    change Ideal.span {goodLambda}∈({Ideal.span {goodLambda},Ideal.span {(2:O)}} : Finset (Ideal O))
    simp
  have hle : F.modulus≤Ideal.span {goodLambda} := by
    apply Ideal.dvd_iff_le.mp
    exact Finset.dvd_prod_of_mem (fun P : Ideal O=>P) hmem
  have hprime := (F.maximal _ hmem).isPrime
  intro h
  exact hprime.ne_top (top_le_iff.mp (h ▸ (inf_le_left.trans hle : sourceFixedIdeal_photon F≤Ideal.span {goodLambda})))

lemma sourceFixedIdeal_le_modulus_photon (F : ProbeFinalAssembly.SourceData_photon D) : sourceFixedIdeal_photon F≤F.modulus := inf_le_left
lemma sourceFixedIdeal_le_72_photon (F : ProbeFinalAssembly.SourceData_photon D) : sourceFixedIdeal_photon F≤Ideal.span {(72:O)} := inf_le_right

def sourceExceptional_photon (F : ProbeFinalAssembly.SourceData_photon D) (η : Character) (u : FreeRow) : Prop :=
  FixedInducingRow η (internalQ (sourceFixedIdeal_photon F) η)
    (fixedBadMask*idealGenerator 1) 1 u.val



end SevenEighths.CenteredMomentNaturalFixedRaySource

end

end OAI
