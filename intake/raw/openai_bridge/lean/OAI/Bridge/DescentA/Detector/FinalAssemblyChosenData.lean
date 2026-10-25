import OAI.NumberTheory.DirichletL.Detector.FinalAssemblyChosenData
import OAI.Bridge.DescentA.Continuation
import OAI.Bridge.DescentA.Detector.CentralClassArithmetic
import OAI.Bridge.DescentA.Detector.CentralClassPartition
import OAI.Bridge.DescentA.Detector.CentralCubeNorm
import OAI.Bridge.DescentA.Detector.CentralExponent
import OAI.Bridge.DescentA.Detector.CentralMixedMargins
import OAI.Bridge.DescentA.Detector.CentralPrimeSum
import OAI.Bridge.DescentA.Detector.CompensationActual
import OAI.Bridge.DescentA.Detector.DetectorBatch
import OAI.Bridge.DescentA.Detector.EulerRegion
import OAI.Bridge.DescentA.Detector.FinalAssemblyArithmetic
import OAI.Bridge.DescentA.Detector.FinalAssemblyClass
import OAI.Bridge.DescentA.Detector.FinalAssemblyCollected
import OAI.Bridge.DescentA.Detector.FinalAssemblyCountParameters
import OAI.Bridge.DescentA.Detector.FinalAssemblyData
import OAI.Bridge.DescentA.Detector.FinalAssemblyFixedHigh
import OAI.Bridge.DescentA.Detector.FinalAssemblyHigh
import OAI.Bridge.DescentA.Detector.FinalAssemblyIntegral
import OAI.Bridge.DescentA.Detector.FinalAssemblyMomentInput
import OAI.Bridge.DescentA.Detector.FinalAssemblyNormalized
import OAI.Bridge.DescentA.Detector.FinalAssemblySource
import OAI.Bridge.DescentA.Detector.FinalAssemblySourceCount
import OAI.Bridge.DescentA.Detector.FiniteProductBounds
import OAI.Bridge.DescentA.Detector.FiniteProductX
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
import OAI.Bridge.DescentA.Detector.LowCentralTuple
import OAI.Bridge.DescentA.Detector.LowCommonBound
import OAI.Bridge.DescentA.Detector.LowGaussianCentral
import OAI.Bridge.DescentA.Detector.LowGaussianDyad
import OAI.Bridge.DescentA.Detector.LowGaussianSum
import OAI.Bridge.DescentA.Detector.LowGramScale
import OAI.Bridge.DescentA.Detector.LowNormalized
import OAI.Bridge.DescentA.Detector.LowSlotScales
import OAI.Bridge.DescentA.Detector.LowSourceScales
import OAI.Bridge.DescentA.Detector.LowWindowBound
import OAI.Bridge.DescentA.Detector.MarkedProduct
import OAI.Bridge.DescentA.Detector.PrincipalContours
import OAI.Bridge.DescentA.Detector.PrincipalInput
import OAI.Bridge.DescentA.Detector.PrincipalNormalized
import OAI.Bridge.DescentA.Detector.PrincipalPhysical
import OAI.Bridge.DescentA.Detector.PrincipalPhysicalRemainder
import OAI.Bridge.DescentA.Detector.PrincipalRemainderBounds
import OAI.Bridge.DescentA.Detector.PrincipalResidueActual
import OAI.Bridge.DescentA.Detector.PrincipalTransport
import OAI.Bridge.DescentA.Detector.RayPoolGood
import OAI.Bridge.DescentA.Detector.RayPoolThresholds
import OAI.Bridge.DescentA.Detector.SourceAmplitudeClasses
import OAI.Bridge.DescentA.Detector.SourceBatch
import OAI.Bridge.DescentA.Detector.SourceExclusions
import OAI.Bridge.DescentA.Detector.SpectralCompensation
import OAI.Bridge.DescentA.Detector.TuplePrincipal
import OAI.Bridge.DescentA.Hecke.CommonProbe
import OAI.Bridge.DescentA.Hecke.DetectorCountFromMoments
import OAI.Bridge.DescentA.Hecke.DetectorFixedAmplitudeCount
import OAI.Bridge.DescentA.Hecke.DetectorRowCountCrossing
import OAI.Bridge.DescentA.Hecke.DetectorRowCountOptimization
import OAI.Bridge.DescentA.Hecke.Dirichlet
import OAI.Bridge.DescentA.Hecke.Signal
import OAI.Bridge.DescentA.Hecke.SignalBounds
import OAI.Bridge.DescentA.Hecke.SignalIdentity
import OAI.Bridge.DescentA.Hecke.SignalShift
import OAI.Bridge.DescentA.ParametersCentralBudget
import OAI.Bridge.DescentA.ParametersFixedSource
import OAI.Bridge.DescentA.ParametersHighData
import OAI.Bridge.DescentA.ParametersHighDataFine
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
import OAI.Bridge.DescentA.PrimeRows.CentralSupportedSplit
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
import OAI.Bridge.DescentA.PrimeRows.CubeFloorArithmetic
import OAI.Bridge.DescentA.PrimeRows.CubeFloorCollected
import OAI.Bridge.DescentA.PrimeRows.CubeFloorGlobal
import OAI.Bridge.DescentA.PrimeRows.CubeFloorGlobalIntegral
import OAI.Bridge.DescentA.PrimeRows.CubeFloorNormalized
import OAI.Bridge.DescentA.PrimeRows.CubeFloorSaving
import OAI.Bridge.DescentA.PrimeRows.CubeNormalizer
import OAI.Bridge.DescentA.PrimeRows.CubePrimeBound
import OAI.Bridge.DescentA.PrimeRows.CubeSupportedWitness
import OAI.Bridge.DescentA.PrimeRows.DetectorReady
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
import OAI.Bridge.DescentA.PrimeRows.NonfloorCount
import OAI.Bridge.DescentA.PrimeRows.NonfloorExponent
import OAI.Bridge.DescentA.PrimeRows.NonfloorTransport
import OAI.Bridge.DescentA.PrimeRows.NonprincipalBoundary
import OAI.Bridge.DescentA.PrimeRows.NonprincipalContour
import OAI.Bridge.DescentA.PrimeRows.NonprincipalShift
import OAI.Bridge.DescentA.PrimeRows.NormalizedTransport
import OAI.Bridge.DescentA.PrimeRows.NormalizedTransportSaving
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

/-! Boundary copy of `OAI.NumberTheory.DirichletL.Detector.FinalAssemblyChosenData` at θ = 18001/24000 (generated by `scripts/gen_half.py`, config `descA_patches`). -/

namespace OAI

noncomputable section
open scoped Classical
open Filter

namespace SevenEighths.ProbeFinalAssembly
open HeckeFamily ProbePhysical ProbeHighRowFamily Parameters PrincipalSignalComparison

def ChosenMomentInput_descA:Prop:=
  ∀_hβ:(18001/24000:ℝ)< HeckeZeroSupremum.beta,
    ∃D:HighData_descA (HeckeZeroSupremum.beta-18001/24000),∃F:SourceData_descA D,
    ∃counts:CountParameters_descA F.modulus ⊤ D.t,
    ∃J:ℝ,0≤ J ∧ ∀η:Character,∃C:ℝ,0< C ∧
      ∀τ:ℝ,0<τ→τ≤1→∀ᶠZ:ℝ in atTop,
        SourceMomentBound_descA F counts η Z τ (C*(1+Z^(2*τ))^J) (Z^(2*τ))

def FineMomentInput_descA:Prop:=
  ∀_hβ:(18001/24000:ℝ)< HeckeZeroSupremum.beta,
    ∃mesh:ℝ→ℝ,(∀t:ℝ,0< t→0< mesh t) ∧
    ∀D:HighData_descA (HeckeZeroSupremum.beta-18001/24000),(∀j,D.ell j≤ mesh D.t/200)→
    ∀F:SourceData_descA D,∀counts:CountParameters_descA F.modulus ⊤ D.t,
    ∃J:ℝ,0≤ J ∧ ∀η:Character,∃C:ℝ,0< C ∧
      ∀τ:ℝ,0<τ→τ≤1→∀ᶠZ:ℝ in atTop,
        SourceMomentBound_descA F counts η Z τ (C*(1+Z^(2*τ))^J) (Z^(2*τ))

theorem chosen_input_of_fine_descA (h:FineMomentInput_descA):ChosenMomentInput_descA:=by
  intro hβ
  obtain ⟨mesh,hmesh,hmom⟩:=h hβ
  obtain ⟨D,hD⟩:=exists_high_data_fine_descA (HeckeZeroSupremum.beta-18001/24000) (by linarith) mesh hmesh
  obtain ⟨F⟩:=exists_source_data_descA D
  obtain ⟨counts⟩:=source_count_parameters_descA F
  exact ⟨D,F,counts,hmom D hD F counts⟩

theorem chosen_data_height_descA {Δ:ℝ}(D:HighData_descA Δ)(F:SourceData_descA D)
    (counts:CountParameters_descA F.modulus ⊤ D.t)(J:ℝ)(hJ:0≤ J)
    (hbound:∀η:Character,∃C:ℝ,0< C ∧
      ∀τ:ℝ,0<τ→τ≤1→∀ᶠZ:ℝ in atTop,
        SourceMomentBound_descA F counts η Z τ (C*(1+Z^(2*τ))^J) (Z^(2*τ))):
    ∃τ:ℝ,0<τ ∧ τ<(1/200:ℝ)/2 ∧ 4*τ<(1/200)*D.cost ∧ τ< D.t ∧
      2*τ≤ D.t ∧ τ*(2+4*D.eps)< D.t ∧
      ∀η:Character,∃C:ℝ,0< C ∧ ∀ᶠZ:ℝ in atTop,
        SourceMomentBound_descA F counts η Z τ (C*Z^D.t) (Z^(2*τ)):=by
  obtain ⟨τ,hτ,hτd,hτcost,hτt,hτJ,hτeps⟩:=D.height_choice J hJ
  have htau1:τ≤1:=by linarith
  refine ⟨τ,hτ,hτd,hτcost,hτt,by nlinarith,hτeps,?_⟩
  intro η
  obtain ⟨C,hC,hbound⟩:=hbound η
  refine ⟨C*2^J,by positivity,?_⟩
  filter_upwards [hbound τ hτ htau1,eventually_ge_atTop (1:ℝ)] with Z hb hZ
  exact hb.mono_constant (by linarith)
    (polynomial_height_absorption C Z τ J D.t hC.le hZ hτ.le hJ (by linarith))

theorem common_probe_of_chosen_moments_descA (hmom : ChosenMomentInput_descA) : HeckeCommonProbe.UniformCommonProbe_descA := by
  intro hβ
  obtain ⟨D,F,counts,J,hJ,hmom⟩:=hmom hβ
  obtain ⟨τ,hτ,hτd,hτcost,hτt,hτ2,hτeps,hsource⟩ := chosen_data_height_descA D F counts J hJ hmom
  obtain ⟨C,hC,hhigh⟩ := fixed_high_bound_descA hβ D F counts τ hτ hτd hτcost hτt hτ2 hτeps
  let loss := (HeckeZeroSupremum.beta-18001/24000)/2
  have hloss : 0< loss := by dsimp [loss];linarith
  have hlossgap : loss< HeckeZeroSupremum.beta-18001/24000 := by dsimp [loss];linarith
  refine ⟨loss,D.sigma,hloss,hlossgap,D.sigma_pos,?_⟩
  intro η hprimitive
  obtain ⟨hmask,hH,hHbound⟩ := actual_source_analytic_descA F.S F.exclusions η
  refine ⟨η.excludePrimes F.S F.exclusions.prime,sourceCorrection η F.S,F.probe η,
    hmask,hH,hHbound,F.probe_low loss hloss η,?_⟩
  obtain ⟨Ct,hCt,hhigh⟩ := hhigh η
  obtain ⟨Cm,hCm,hsource⟩ := hsource η
  apply isBigO_rpow_of_eventual_norm_bound
  refine ⟨Ct+C*Cm*(η.modulus.absNorm:ℝ)^(2*D.eps),by positivity,?_⟩
  filter_upwards [hhigh,hsource] with Z hh hs
  exact hh Cm hCm.le hs


theorem zeta_of_chosen_moments_descA (hmom : ChosenMomentInput_descA) (s : ℂ) (hs : (18001/24000:ℝ)< s.re) :
    riemannZeta s≠0 :=
  HeckeCommonProbe.zeta_of_common_probe_descA (common_probe_of_chosen_moments_descA hmom) s hs


end SevenEighths.ProbeFinalAssembly

end

end OAI
