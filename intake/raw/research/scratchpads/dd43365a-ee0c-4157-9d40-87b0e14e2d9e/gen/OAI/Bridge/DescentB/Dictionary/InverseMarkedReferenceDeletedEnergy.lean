import OAI.NumberTheory.DirichletL.Dictionary.InverseMarkedReferenceDeletedEnergy
import OAI.Bridge.DescentB.Continuation
import OAI.Bridge.DescentB.Detector.CentralCubeNorm
import OAI.Bridge.DescentB.Detector.CentralExponent
import OAI.Bridge.DescentB.Detector.CentralMixedMargins
import OAI.Bridge.DescentB.Detector.CompensationActual
import OAI.Bridge.DescentB.Detector.DetectorMomentPrimeGeometry
import OAI.Bridge.DescentB.Detector.EulerRegion
import OAI.Bridge.DescentB.Detector.FinalAssemblyCountParameters
import OAI.Bridge.DescentB.Detector.FinalAssemblyData
import OAI.Bridge.DescentB.Detector.FinalAssemblySource
import OAI.Bridge.DescentB.Detector.FiniteProductBounds
import OAI.Bridge.DescentB.Detector.FiniteProductX
import OAI.Bridge.DescentB.Detector.GlobalCorrection
import OAI.Bridge.DescentB.Detector.GlobalHolomorphic
import OAI.Bridge.DescentB.Detector.GlobalRegion
import OAI.Bridge.DescentB.Detector.HighLFactorization
import OAI.Bridge.DescentB.Detector.HighRowsSelectedActual
import OAI.Bridge.DescentB.Detector.HighRowsSelectedBound
import OAI.Bridge.DescentB.Detector.HighRowsSelectedError
import OAI.Bridge.DescentB.Detector.HighRowsSelectedRamified
import OAI.Bridge.DescentB.Detector.HighRowsSelectedTerms
import OAI.Bridge.DescentB.Detector.HighRowsSelectedUnramified
import OAI.Bridge.DescentB.Detector.LowCentralTuple
import OAI.Bridge.DescentB.Detector.LowCommonBound
import OAI.Bridge.DescentB.Detector.LowGaussianCentral
import OAI.Bridge.DescentB.Detector.LowGaussianDyad
import OAI.Bridge.DescentB.Detector.LowGaussianSum
import OAI.Bridge.DescentB.Detector.LowGramScale
import OAI.Bridge.DescentB.Detector.LowNormalized
import OAI.Bridge.DescentB.Detector.LowSlotScales
import OAI.Bridge.DescentB.Detector.LowSourceScales
import OAI.Bridge.DescentB.Detector.LowWindowBound
import OAI.Bridge.DescentB.Detector.MarkedProduct
import OAI.Bridge.DescentB.Detector.PrincipalContours
import OAI.Bridge.DescentB.Detector.PrincipalInput
import OAI.Bridge.DescentB.Detector.PrincipalNormalized
import OAI.Bridge.DescentB.Detector.PrincipalPhysical
import OAI.Bridge.DescentB.Detector.PrincipalPhysicalRemainder
import OAI.Bridge.DescentB.Detector.PrincipalRemainderBounds
import OAI.Bridge.DescentB.Detector.PrincipalResidueActual
import OAI.Bridge.DescentB.Detector.PrincipalTransport
import OAI.Bridge.DescentB.Detector.RayPoolGood
import OAI.Bridge.DescentB.Detector.RayPoolThresholds
import OAI.Bridge.DescentB.Detector.SourceExclusions
import OAI.Bridge.DescentB.Detector.SpectralCompensation
import OAI.Bridge.DescentB.Detector.TuplePrincipal
import OAI.Bridge.DescentB.Dictionary.InverseMarkedReferencePrimeGates
import OAI.Bridge.DescentB.Hecke.CommonProbe
import OAI.Bridge.DescentB.Hecke.DetectorCountFromMoments
import OAI.Bridge.DescentB.Hecke.DetectorFixedAmplitudeCount
import OAI.Bridge.DescentB.Hecke.DetectorRowCountCrossing
import OAI.Bridge.DescentB.Hecke.DetectorRowCountOptimization
import OAI.Bridge.DescentB.Hecke.Dirichlet
import OAI.Bridge.DescentB.Hecke.Signal
import OAI.Bridge.DescentB.Hecke.SignalBounds
import OAI.Bridge.DescentB.Hecke.SignalIdentity
import OAI.Bridge.DescentB.Hecke.SignalShift
import OAI.Bridge.DescentB.ParametersCentralBudget
import OAI.Bridge.DescentB.ParametersFixedSource
import OAI.Bridge.DescentB.ParametersHighData
import OAI.Bridge.DescentB.PrimeRows.Agreement
import OAI.Bridge.DescentB.PrimeRows.BufferedBin
import OAI.Bridge.DescentB.PrimeRows.BufferedContour
import OAI.Bridge.DescentB.PrimeRows.BufferedGrowth
import OAI.Bridge.DescentB.PrimeRows.BufferedHeightGrowth
import OAI.Bridge.DescentB.PrimeRows.BufferedIntegral
import OAI.Bridge.DescentB.PrimeRows.BufferedJoinDecay
import OAI.Bridge.DescentB.PrimeRows.BufferedJoins
import OAI.Bridge.DescentB.PrimeRows.CanonicalCubeChoice
import OAI.Bridge.DescentB.PrimeRows.CanonicalCubeReduction
import OAI.Bridge.DescentB.PrimeRows.CanonicalRayCube
import OAI.Bridge.DescentB.PrimeRows.CanonicalReduction
import OAI.Bridge.DescentB.PrimeRows.CanonicalTails
import OAI.Bridge.DescentB.PrimeRows.CentralCube
import OAI.Bridge.DescentB.PrimeRows.CentralError
import OAI.Bridge.DescentB.PrimeRows.CentralIntegral
import OAI.Bridge.DescentB.PrimeRows.CentralRectangle
import OAI.Bridge.DescentB.PrimeRows.CentralWTail
import OAI.Bridge.DescentB.PrimeRows.CentralZTail
import OAI.Bridge.DescentB.PrimeRows.CoarseAmplitude
import OAI.Bridge.DescentB.PrimeRows.CoarsePhysical
import OAI.Bridge.DescentB.PrimeRows.CoarseUniform
import OAI.Bridge.DescentB.PrimeRows.Continuation
import OAI.Bridge.DescentB.PrimeRows.CubeBinPartition
import OAI.Bridge.DescentB.PrimeRows.CubeCalibration
import OAI.Bridge.DescentB.PrimeRows.CubeCommonProfile
import OAI.Bridge.DescentB.PrimeRows.CubeErrorSaving
import OAI.Bridge.DescentB.PrimeRows.CubeFiniteError
import OAI.Bridge.DescentB.PrimeRows.CubeFiniteIntegral
import OAI.Bridge.DescentB.PrimeRows.CubeNormalizer
import OAI.Bridge.DescentB.PrimeRows.DyadBound
import OAI.Bridge.DescentB.PrimeRows.DyadIntegral
import OAI.Bridge.DescentB.PrimeRows.FirstBoundary
import OAI.Bridge.DescentB.PrimeRows.FirstContinuation
import OAI.Bridge.DescentB.PrimeRows.FirstIntegral
import OAI.Bridge.DescentB.PrimeRows.FirstJoint
import OAI.Bridge.DescentB.PrimeRows.FirstTail
import OAI.Bridge.DescentB.PrimeRows.FirstTransport
import OAI.Bridge.DescentB.PrimeRows.FirstWGrowth
import OAI.Bridge.DescentB.PrimeRows.FirstWShift
import OAI.Bridge.DescentB.PrimeRows.FixedIntegral
import OAI.Bridge.DescentB.PrimeRows.HorizontalIntegral
import OAI.Bridge.DescentB.PrimeRows.IteratedShift
import OAI.Bridge.DescentB.PrimeRows.LargeDyad
import OAI.Bridge.DescentB.PrimeRows.LargeSaving
import OAI.Bridge.DescentB.PrimeRows.LargeTail
import OAI.Bridge.DescentB.PrimeRows.MarkedContinuation
import OAI.Bridge.DescentB.PrimeRows.MarkedExclusions
import OAI.Bridge.DescentB.PrimeRows.MarkedHolomorphic
import OAI.Bridge.DescentB.PrimeRows.Measurable
import OAI.Bridge.DescentB.PrimeRows.NonfloorCount
import OAI.Bridge.DescentB.PrimeRows.NonprincipalBoundary
import OAI.Bridge.DescentB.PrimeRows.NonprincipalContour
import OAI.Bridge.DescentB.PrimeRows.NonprincipalShift
import OAI.Bridge.DescentB.PrimeRows.PhysicalBound
import OAI.Bridge.DescentB.PrimeRows.PhysicalDyad
import OAI.Bridge.DescentB.PrimeRows.PhysicalLargeTail
import OAI.Bridge.DescentB.PrimeRows.PhysicalPartition
import OAI.Bridge.DescentB.PrimeRows.PhysicalSmallTail
import OAI.Bridge.DescentB.PrimeRows.Product
import OAI.Bridge.DescentB.PrimeRows.ScalarGrowth
import OAI.Bridge.DescentB.PrimeRows.SelectedBounds
import OAI.Bridge.DescentB.PrimeRows.SlotSums
import OAI.Bridge.DescentB.PrimeRows.SmallDyad
import OAI.Bridge.DescentB.PrimeRows.SmallTail
import OAI.Bridge.DescentB.PrimeRows.SourceTransport
import OAI.Bridge.DescentB.PrimeRows.TupleBound
import OAI.Bridge.DescentB.PrimeRows.TupleFactor
import OAI.Bridge.DescentB.PrimeRows.TupleGrowth
import OAI.Bridge.DescentB.PrimeRows.TupleSums
import OAI.Bridge.DescentB.PrimeRows.UniformError
import OAI.Bridge.DescentB.PrimeRows.UniformJoins
import OAI.Bridge.DescentB.PrimeRows.UniformSlices
import OAI.Bridge.DescentB.PrimeRows.UniformTail
import OAI.Bridge.DescentB.PrimeRows.WGrowth
import OAI.Bridge.DescentB.PrimeRows.WZTransport
import OAI.Bridge.DescentB.PrimeRows.WeightedTuple
import OAI.Bridge.DescentB.PrimeRows.XBoundary
import OAI.Bridge.DescentB.PrimeRows.XGrowth
import OAI.Bridge.DescentB.PrimeRows.XShift
import OAI.Bridge.DescentB.PrimeRows.ZBoundary
import OAI.Bridge.DescentB.PrimeRows.ZContour
import OAI.Bridge.DescentB.PrimeRows.ZGrowth
import OAI.Bridge.DescentB.PrimeRows.ZShift
import OAI.Bridge.DescentB.PrincipalSignalComparison
import OAI.Bridge.DescentB.PrincipalSlotEstimate
import OAI.Bridge.DescentB.Supremum

/-! Boundary copy of `OAI.NumberTheory.DirichletL.Dictionary.InverseMarkedReferenceDeletedEnergy` at θ = 30001/48000 (generated by `scripts/gen_half.py`, config `descB_patches`). -/

namespace OAI

noncomputable section

open scoped Classical BigOperators SchwartzMap ContDiff Topology
namespace SevenEighths.DetectorDictionaryInverseMarkedReference
open HeckeFamily HeckeInverseAmplification HeckeDyadic CanonicalQuadraticSieve
open CanonicalRowCompletion ConcretePrimeRowBridge ConcreteTraceCRT
open InverseInitialDetectorSource
open InverseMoment InverseInitialProfile InverseInitialRawDictionary InverseInitialPhysicalSlots
open InverseInitialConjugateEnergy InverseInitialEnergyCallerWindow InverseInitialExcludedPeriod
open DetectorDictionaryInverseRawInitialGates DetectorDictionaryInverseRawConjugateGates
open IdealMobiusDivisorSum Filter
local notation "O"=> HeckeFamily.O


theorem deleted_source_energy_descB {Δ:ℝ}{D:Parameters.HighData_descB Δ}
    (F:ProbeFinalAssembly.SourceData_descB D)
    (W:ℝ→ℂ)(ao bo:ℝ)(hao:0< ao)(hab:ao≤ bo)
    (hsW:Function.support W⊆Set.Icc ao bo)(hW:ContDiff ℝ ∞ W)
    (εm:ℝ)(hεm:0<εm)(K:ℕ):
    ∃degree:ℕ,∀data:RowData,∃C U₀:ℝ,0< C ∧ 1< U₀ ∧
    ∀U:ℝ,U₀≤ U →
    ∀{ι:Type}[Fintype ι],Fintype.card ι≤ K →
    ∀(M:Ideal O)[NeZero M](H:Subgroup (O⧸M)ˣ)(ell:ι→ℝ)(ζ:ι→ℂ),
      (∀i,0≤ ell i) → (∀i,(ζ i).re≤1) →
      (((Finset.univ:Finset ι):Set ι).PairwiseDisjoint
        (fun i=> livePrimes M H F.W 2 (U^(ell i)))) →
      (∀i,((deletedBase data).modulus.absNorm:ℝ)< U^(ell i)) →
    ∀r:ℝ,0≤ r → r+2*(∑i,ell i)<1 → 2*r+8*(∑i,ell i)<3 →
    ∀j∈idealDivisors (∏P∈excluded data,P),
    ∀rows:Finset O,(∀u∈rows,‖eisEmbedding u‖^2≤ U) → ∀θ:ℝ,
      (∑u∈rows,‖deletedSelectedSource data M H (childLogTest W θ) (fun _=> F.W)
        U (shiftedExponent data U r j) 0 0 bo (fun _=>2) ell ζ u‖^2)≤
        C*U^(1+εm)*((1+‖θ‖)^degree)^2 := by
  obtain ⟨eta,heta,degree,henergy⟩:=padded_source_energy W ao bo hao hab hsW hW εm hεm K
  refine ⟨degree,?_⟩
  intro data
  obtain ⟨hq,hqset,hn,hperiod⟩:=raw_conjugate_base_gates data
  obtain ⟨C,U₀,hC,hU₀,henergy⟩:=henergy (deletedPeriod (basePeriod data)) hq
  obtain ⟨Ushift,hshift⟩:=eventually_atTop.mp (marked_shift_eventually data eta heta)
  refine ⟨C,max U₀ Ushift,hC,lt_max_of_lt_left hU₀,?_⟩
  intro U hU ι inst hK M neM H ell ζ hell hζ hdis hlarge r hr hfirst hsecond j hj rows hrows θ
  have hU0:U₀≤ U:=(le_max_left _ _).trans hU
  have hUone:1< U:=hU₀.trans_le hU0
  have hUp:0< U:=zero_lt_one.trans hUone
  have hjshift: r-eta≤ shiftedExponent data U r j ∧ shiftedExponent data U r j≤ r ∧
      U^(shiftedExponent data U r j)=U^r/(j.absNorm:ℝ):=
    (hshift U ((le_max_right _ _).trans hU)).2 j hj r
  let L:ι→Finset (Ideal O):=fun i=> livePrimes M H F.W 2 (U^(ell i))
  let coeff:ι→Ideal O→ℂ:=fun i P=> star (primeProfile F.W (U^(ell i)) (ζ i) P)/
    idealCoeff (deletedBase data) P
  have hg (i:ι)(P:Ideal O)(hP:P∈L i):
      Prime P ∧ InverseInitialExcludedPool.outside (excluded data) P ∧
      idealCoeff (deletedBase data) P≠0 ∧ ‖idealCoeff (deletedBase data) P‖=1 ∧
      ‖coeff i P‖≤1:=
    deleted_source_live_prime_descB F data M H _ (Real.rpow_pos_of_pos hUp _) (ζ i) (hζ i) (hlarge i) P hP
  have hratio (i:ι)(P:Ideal O)(hP:P∈L i):((P.absNorm:ℝ)/U^(ell i))∈Set.Icc (1:ℝ) 2:=
    F.complex_support (Finset.mem_filter.mp hP).2
  have hh:=henergy U hU0 hK L ell coeff hell
    (fun i P hP=>(hg i P hP).1)
    (fun i P hP=> deletedBase_supported data P (hg i P hP).2.2.1)
    hdis hratio (fun i P hP=>(hg i P hP).2.2.2.2)
    (fun i P hP=> by rw [hqset];exact (hg i P hP).2.1)
    (fun _=> F.W) (fun _=> F.complex_support)
    (fun i P hP=>(Finset.mem_filter.mp hP).2)
    (idealCoeff (deletedBase data)).toMonoidHom (idealCoeff_norm_le_one (deletedBase data))
    hperiod (fun I hI=> raw_conjugate_zero_outside data I (by simpa [hqset] using hI))
    r (shiftedExponent data U r j) hr hjshift.1 hjshift.2.1 hfirst hsecond rows hrows θ
  simpa only [deletedSelectedSource_tuple,L,coeff] using hh

end SevenEighths.DetectorDictionaryInverseMarkedReference

end

end OAI
