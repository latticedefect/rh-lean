import OAI.NumberTheory.DirichletL.Detector.FinalAssemblyCertifiedBands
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

/-! Boundary copy of `OAI.NumberTheory.DirichletL.Detector.FinalAssemblyCertifiedBands` at θ = 1/2 (generated by `scripts/gen_half.py`, config `half_patches`). -/

namespace OAI

noncomputable section
open scoped Classical BigOperators SchwartzMap ComplexConjugate
open Filter

namespace SevenEighths.ProbeFinalAssemblyCertifiedBands
open HeckeFamily HeckeDyadic HeckeInverseAmplification HeckeDetectorRawFiber HeckeDetectorBatch
open ProbeFinalAssembly ProbeHighRowFamily Parameters
open CenteredMomentEnergyBands CenteredMomentEnergyState
open CenteredMomentEnergyCappedWidthInduction CenteredMomentEnergyWidthRanges
open CenteredMomentEnergyWidthSchedule CenteredMomentDetectorPlainMomentParameters
open CenteredMomentDetectorEnergyInitialState CenteredMomentNaturalFixedRaySource
open ProbeDetectorPlainMarkedFineField ProbeDetectorPlainUnmarkedField
local notation "O"=> HeckeFamily.O



def DetectorCertifiedBands_half:Prop:=
  ∀_hβ:(1/2:ℝ)< HeckeZeroSupremum.beta,
  ∀D:HighData_half (HeckeZeroSupremum.beta-1/2),
    (∀j,D.ell j≤ detectorMesh (HeckeZeroSupremum.beta-1/2) D.t/200)→
  ∀F:SourceData_half D,∀bΦ:ℝ,0< bΦ→
    CertifiedBand (α:=Fin D.N) F.modulus ⊤ le_top (fun x=> conj (F.W x))
      2 (1/4) (9/4) bΦ 0 1 (33/50) (33/50) 2 (kappaPlain_half D) (stageError_half D)
      (count 2 (stageError_half D))

theorem plain_inputs_half {Δ:ℝ}{D:HighData_half Δ}(F:SourceData_half D)
    (hcert:∀bΦ:ℝ,0< bΦ→CertifiedBand (α:=Fin D.N) F.modulus ⊤ le_top
      (fun x=> conj (F.W x)) 2 (1/4) (9/4) bΦ 0 1 (33/50) (33/50) 2
      (kappaPlain_half D) (stageError_half D) (count 2 (stageError_half D))):
    PositiveFineSourceInput_half F (detectorMesh Δ D.t) ∧
    (∃degree:ℕ,∃control:Finset (ℕ×ℕ),∀η₀:Character,∃A:ℝ,0< A ∧ ∀ᶠU:ℝ in atTop,
      ZeroAt (internalQ (sourceFixedIdeal_half F) η₀) (1/4) (9/4) radialSupportUpper
        0 1 2 (D.t/4) U degree control A):=by
  have hp:=fixed_parameters_half D
  have ht (bΦ:ℝ)(hbΦ:0< bΦ):=
    certified_terminal F.modulus ⊤ le_top (fun x=> conj (F.W x))
      2 (1/4) (9/4) bΦ 0 1 (33/50) (33/50) 2 (kappaPlain_half D) (stageError_half D)
      (by norm_num) (by norm_num) hp.2.2.2.2.2.le hp.2.2.1 (hcert bΦ hbΦ)
  have hactual (bΦ:ℝ)(hbΦ:0< bΦ):
      ∃degree:ℕ,∃control:Finset (ℕ×ℕ),∀η₀:Character,
      ∃Czero Cpositive:ℝ,0< Czero ∧ 0< Cpositive ∧ ∀ᶠU:ℝ in atTop,
      ZeroAt (internalQ (sourceFixedIdeal_half F) η₀) (1/4) (9/4) bΦ 0 1 2
        (stageError_half D) U degree control Czero ∧
      PositiveAt (α:=Fin D.N) F.modulus ⊤ le_top (fun x=> conj (F.W x))
        2 (1/4) (9/4) bΦ 0 1 (detectorMesh Δ D.t) (33/50) (33/50) 2
        (stageError_half D) (kappaPlain_half D) U η₀ (sourceFixedIdeal_half F) degree control Cpositive:=by
    obtain ⟨degree,control,hbound⟩:=ht bΦ hbΦ
    refine ⟨degree,control,?_⟩
    intro η₀
    obtain ⟨Cz,Cp,hCz,hCp,hbound⟩:=hbound η₀ (sourceFixedIdeal_half F)
      (sourceFixedIdeal_le_modulus_half F) (source_fixed_gates_half F η₀).1
      (internalQ_ne_top _ (sourceFixedIdeal_ne_top_half F) η₀) (source_fixed_gates_half F η₀).2.2.2
    exact ⟨Cz,Cp,hCz,hCp,hbound.mono (fun U h=>⟨h.2.1,h.2.2⟩)⟩
  constructor
  · intro bΦ hbΦ
    obtain ⟨degree,control,h⟩:=hactual bΦ hbΦ
    refine ⟨degree,control,?_⟩
    intro η₀
    obtain ⟨Cz,Cp,hCz,hCp,h⟩:=h η₀
    exact ⟨Cp,hCp,h.mono (fun U h=> h.2)⟩
  · obtain ⟨degree,control,h⟩:=hactual radialSupportUpper radialSupportUpper_spec.1
    refine ⟨degree,control,?_⟩
    intro η₀
    obtain ⟨Cz,Cp,hCz,hCp,h⟩:=h η₀
    exact ⟨Cz,hCz,h.mono (fun U h=> h.1)⟩

theorem source_moments_half {Δ:ℝ}{D:HighData_half Δ}(F:SourceData_half D)
    (counts:CountParameters_half F.modulus ⊤ D.t)(mesh:ℝ)(hmesh:0< mesh)
    (hfine:∀j,D.ell j≤ mesh/200)
    (hpositive:PositiveFineSourceInput_half F mesh)
    (hzero:∃degree:ℕ,∃control:Finset (ℕ×ℕ),∀η₀:Character,∃A:ℝ,0< A ∧ ∀ᶠU:ℝ in atTop,
      ZeroAt (internalQ (sourceFixedIdeal_half F) η₀) (1/4) (9/4) radialSupportUpper
        0 1 2 (D.t/4) U degree control A):
    ∃J:ℝ,0≤ J ∧ ∀η:Character,∃C:ℝ,0< C ∧
      ∀τ:ℝ,0<τ→τ≤1→∀ᶠZ:ℝ in atTop,
        SourceMomentBound_half F counts η Z τ (C*(1+Z^(2*τ))^J) (Z^(2*τ)):=by
  obtain ⟨Ji,hi⟩:=ProbeDetectorInverseFields.source_batch_inverse_fields_half F.modulus ⊤ le_top F counts
  obtain ⟨Jm,hm⟩:=source_batch_plain_marked_fine_half F mesh hmesh hfine hpositive
  obtain ⟨Ju,hu⟩:=ProbeDetectorPlainUnmarkedRestrictedField.source_batch_plain_unmarked_half D F hzero
  refine ⟨(Ji+Jm+Ju:ℕ),by positivity,?_⟩
  intro η
  obtain ⟨Ci,hCi,hi⟩:=hi η
  obtain ⟨Cm,hCm,hm⟩:=hm η
  obtain ⟨Cu,hCu,hu⟩:=hu η
  refine ⟨Ci+Cm+Cu,by positivity,?_⟩
  intro τ hτ hτ1
  filter_upwards [hi,hm,hu] with Z hi hm hu
  have hZ:0< Z:=zero_lt_one.trans hi.1
  let height:ℝ:=Z^(2*τ)
  have hh:0≤ height:=Real.rpow_nonneg hZ.le _
  have hbase:1≤1+height:=by linarith
  have hCi':Ci*(1+height)^Ji≤(Ci+Cm+Cu)*(1+height)^(Ji+Jm+Ju):=by
    apply mul_le_mul (by linarith) (pow_le_pow_right₀ hbase (by omega)) (by positivity) (by positivity)
  have hCm':Cm*(1+height)^Jm≤(Ci+Cm+Cu)*(1+height)^(Ji+Jm+Ju):=by
    apply mul_le_mul (by linarith) (pow_le_pow_right₀ hbase (by omega)) (by positivity) (by positivity)
  have hCu':Cu*(1+height)^Ju≤(Ci+Cm+Cu)*(1+height)^(Ji+Jm+Ju):=by
    apply mul_le_mul (by linarith) (pow_le_pow_right₀ hbase (by omega)) (by positivity) (by positivity)
  simp only [Real.rpow_natCast]
  intro rows d a hd hdmax ha hamax hrows i z hz hzim q B hB hdata hreverse hslots hwidth
    hprofile hupper hexternal hslotMesh hbinWidth hfamily bin label left right hne
  have hrows':∀u∈rows,Z^(1/100:ℝ)≤ rowNorm u:=fun u hu=>(hrows u hu).2.1
  have hext:∀s,(B.external s).re=17/50:=by intro s;rw [hexternal];exact hz
  have hheight:∀s,|(B.external s).im|≤ height:=by intro s;rw [hexternal];exact hzim
  have hinv:=hi.2 d hd a D.ε _ _ _ i B hdata hprofile hupper hwidth hext
    bin label left right hne height hh
  have hmarked:=hm.2 rows hrows' d hd a _ _ _ i B hB hdata hprofile hwidth
    (fun s=> by rw [hupper]) hext bin label left right hne height hh hheight
  have hunmarked:=hu.2 rows hrows' d hd a _ _ _ i B hB hdata hprofile hwidth
    bin label left right hne height hh
  have hU:0≤ Z^d:=Real.rpow_nonneg hZ.le _
  constructor
  · intro n hn σ hσ t ht
    exact ⟨rawMoment_mono_constant (hinv.1 n hn σ hσ t ht).1 hCi',
      rawMoment_mono_constant (hinv.1 n hn σ hσ t ht).2 hCi'⟩
  · intro selected hselected hfirst hsecond n hn σ hσ t ht
    exact (hinv.2 selected hselected hfirst hsecond n hn σ hσ t ht).trans
      (mul_le_mul_of_nonneg_right hCi' (Real.rpow_nonneg hU _))
  · intro selected hselected hcap j k hjk σ hσ t ht
    exact (hmarked selected hselected hcap j k hjk σ hσ t ht).trans
      (mul_le_mul_of_nonneg_right hCm' (Real.rpow_nonneg hU _))
  · intro j k hjk σ hσ t ht
    exact (hunmarked j k hjk σ hσ t ht).1.trans
      (mul_le_mul_of_nonneg_right hCu' (Real.rpow_nonneg hU _))

theorem fine_moments_of_certified_half (h:DetectorCertifiedBands_half):FineMomentInput_half:=by
  intro hβ
  let Δ:=HeckeZeroSupremum.beta-1/2
  have hΔ:0<Δ:=by dsimp [Δ];linarith
  refine ⟨detectorMesh Δ,fun t ht=> detectorMesh_pos hΔ ht,?_⟩
  intro D hfine F counts
  obtain ⟨hp,hz⟩:=plain_inputs_half F (h hβ D hfine F)
  exact source_moments_half F counts (detectorMesh Δ D.t) (detectorMesh_pos hΔ D.t_pos) hfine hp hz

theorem chosen_moments_of_certified_half (h:DetectorCertifiedBands_half):ChosenMomentInput_half:=
  chosen_input_of_fine_half (fine_moments_of_certified_half h)


theorem zeta_of_certified_half (h:DetectorCertifiedBands_half)(s:ℂ)(hs:(1/2:ℝ)< s.re):riemannZeta s≠0:=
  zeta_of_chosen_moments_half (chosen_moments_of_certified_half h) s hs

end SevenEighths.ProbeFinalAssemblyCertifiedBands

end

end OAI
