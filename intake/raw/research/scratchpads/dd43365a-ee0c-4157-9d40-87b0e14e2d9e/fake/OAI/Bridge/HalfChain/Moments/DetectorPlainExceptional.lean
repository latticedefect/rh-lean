import OAI.NumberTheory.DirichletL.Moments.DetectorPlainExceptional
import OAI.Bridge.HalfChain.Continuation
import OAI.Bridge.HalfChain.Detector.CentralCubeNorm
import OAI.Bridge.HalfChain.Detector.CentralExponent
import OAI.Bridge.HalfChain.Detector.CentralMixedMargins
import OAI.Bridge.HalfChain.Detector.CompensationActual
import OAI.Bridge.HalfChain.Detector.EulerRegion
import OAI.Bridge.HalfChain.Detector.FinalAssemblyCountParameters
import OAI.Bridge.HalfChain.Detector.FinalAssemblyData
import OAI.Bridge.HalfChain.Detector.FinalAssemblySource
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
import OAI.Bridge.HalfChain.Detector.SourceExclusions
import OAI.Bridge.HalfChain.Detector.SpectralCompensation
import OAI.Bridge.HalfChain.Detector.TuplePrincipal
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
import OAI.Bridge.HalfChain.Moments.DetectorPlainSlotProfile
import OAI.Bridge.HalfChain.Moments.NaturalFixedRaySourceFixedIdeal
import OAI.Bridge.HalfChain.Moments.NaturalFixedRaySourceFreeExceptional
import OAI.Bridge.HalfChain.ParametersCentralBudget
import OAI.Bridge.HalfChain.ParametersFixedSource
import OAI.Bridge.HalfChain.ParametersHighData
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
import OAI.Bridge.HalfChain.PrimeRows.CentralCube
import OAI.Bridge.HalfChain.PrimeRows.CentralError
import OAI.Bridge.HalfChain.PrimeRows.CentralIntegral
import OAI.Bridge.HalfChain.PrimeRows.CentralRectangle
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
import OAI.Bridge.HalfChain.PrimeRows.CubeNormalizer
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
import OAI.Bridge.HalfChain.PrimeRows.NonprincipalBoundary
import OAI.Bridge.HalfChain.PrimeRows.NonprincipalContour
import OAI.Bridge.HalfChain.PrimeRows.NonprincipalShift
import OAI.Bridge.HalfChain.PrimeRows.PhysicalBound
import OAI.Bridge.HalfChain.PrimeRows.PhysicalDyad
import OAI.Bridge.HalfChain.PrimeRows.PhysicalLargeTail
import OAI.Bridge.HalfChain.PrimeRows.PhysicalPartition
import OAI.Bridge.HalfChain.PrimeRows.PhysicalSmallTail
import OAI.Bridge.HalfChain.PrimeRows.Product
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

/-! Boundary copy of `OAI.NumberTheory.DirichletL.Moments.DetectorPlainExceptional` at θ = 1/2 (generated by `scripts/gen_half.py`, config `half_patches`). -/

namespace OAI

noncomputable section
open scoped Classical BigOperators SchwartzMap Topology
open Filter

namespace SevenEighths.CenteredMomentDetectorPlainExceptional
open HeckeFamily HeckeDyadic HeckeInverseAmplification HeckeRowClosure
open CenteredMomentDetectorDictionary CenteredMomentDetectorPlainSource
open CenteredMomentDetectorPlainFiberSource CenteredMomentDetectorEnergyInitialState
open CenteredMomentRetainedEnergy CenteredMomentSourceRow CenteredMomentSourceMass
open CenteredMomentUncenteredTerminal CenteredMomentHeckeColumnWindow
open CenteredMomentSourceRectangleEnergy CenteredMomentRestrictedSource CenteredMomentRestrictedEnergy
open CenteredMomentNaturalFixedRaySource ProbeHighRowFamily HeckeDetectorRawFiber HeckeDetectorBatch
open HeckeDetectorCoefficientTransfer HeckeDetectorRowwisePolynomial HeckeDetectorDyadicProfiles
open CenteredMomentPrimeSlot CanonicalQuadraticSieve CenteredMomentRowNorm
open CenteredMomentSecondHeightFamily ConcreteTraceCRT ActualEisensteinCubic
local notation "O"=> HeckeFamily.O
variable {M:Ideal O}{H:Subgroup (O⧸M)ˣ}{Label Slot:Type*}
variable {U a ε tstar T allowance:ℝ}{i:ℕ}



variable {Δ:ℝ}{D:Parameters.HighData_half Δ}

theorem source_fibers_eventually_retained_half (S:ProbeFinalAssembly.SourceData_half D)(η:Character):
    ∀ᶠZ:ℝ in atTop,∀rows:Finset FreeRow,
      (∀u∈rows,Z^(1/100:ℝ)≤ rowNorm u)→
      ∀(d a ε tstar T allowance:ℝ)(i:ℕ)
      (B:Batch S.modulus ⊤ (Sum Bool (RayQuotient.Characters S.modulus ⊤)) (Fin D.N)
        (Z^d) a ε tstar T allowance i),B.rows⊆rows→
      ∀bin label J K,∀hne:(B.fiberRows bin label J K).Nonempty,
      let η₀:=sourceMomentBase S.modulus ⊤ le_top S.S S.exclusions.prime η label;
      (∀u∈(B.fiber bin label J K hne).rows,
        initialKeep η₀ (internalQ (sourceFixedIdeal_half S) η₀) u.val) ∧
      ((B.fiber bin label J K hne).rows.filter (sourceExceptional_half S η₀))=∅:=by
  filter_upwards [eventually_source_no_exceptional_half S η] with Z hz
  intro rows hrows d a ε tstar T allowance i B hB bin label J K hne η₀
  have hk:∀u∈(B.fiber bin label J K hne).rows,
      initialKeep η₀ (internalQ (sourceFixedIdeal_half S) η₀) u.val:=by
    intro u hu
    apply (source_keep_iff_half S η₀ u).mpr
    apply hz label u
    apply hrows u
    apply hB
    simp only [Batch.fiber,HeckeDetectorFiberPartition.toFiber,
      HeckeDetectorFiberPartition.fiber,Finset.mem_filter] at hu
    exact hu.1
  refine ⟨hk,?_⟩
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro u hu
  obtain ⟨hu,hex⟩:=Finset.mem_filter.mp hu
  exact ((source_keep_iff_half S η₀ u).mp (hk u hu)) hex


theorem source_batch_plain_retained_half (S:ProbeFinalAssembly.SourceData_half D)(η:Character):
    ∀ᶠZ:ℝ in atTop,1< Z ∧ ∀rows:Finset FreeRow,
      (∀u∈rows,Z^(1/100:ℝ)≤ rowNorm u)→
      ∀d:ℝ,d≠0→∀(a ε tstar T allowance:ℝ)(i:ℕ)
      (B:Batch S.modulus ⊤ (Sum Bool (RayQuotient.Characters S.modulus ⊤)) (Fin D.N)
        (Z^d) a ε tstar T allowance i),B.rows⊆rows→
      B.data=sourceMomentData S.modulus ⊤ le_top S.S S.exclusions.prime η→
      B.profile=(fun _ x=>(S.w x:ℂ))→B.widths=(fun s=> D.ell s/d)→
      ∀bin label J K,∀hne:(B.fiberRows bin label J K).Nonempty,
      ∀selected:Finset (Fin D.N),∀j k:ℕ,∀σ t:ℝ,
      let F:=B.fiber bin label J K hne;
      let η₀:=sourceMomentBase S.modulus ⊤ le_top S.S S.exclusions.prime η label;
      (∑u∈F.rows,‖polynomial (F.family u F.label) false ((logProfile^[j]) positiveAnnular)
        ((Z^d)^F.m) σ t*polynomial (F.family u F.label) false ((logProfile^[k]) positiveAnnular)
        ((Z^d)^F.m) σ t*F.physicalProduct selected u‖^2)≤
        retainedSourceEnergy (initialKeep η₀ (internalQ (sourceFixedIdeal_half S) η₀))
          F η₀ selected j k σ t radialMajorant:=by
  filter_upwards [source_fibers_eventually_retained_half S η,
    eventually_source_slots_coprime S.modulus ⊤ le_top S.S S.exclusions.prime η
      D.ell (fun s=>(D.slots_bounds s).1) 1 (by norm_num),eventually_gt_atTop (1:ℝ)] with Z hret hcop hZ
  refine ⟨hZ,?_⟩
  intro rows hrows d hd a ε tstar T allowance i B hB hdata hprofile hwidth
    bin label J K hne selected j k σ t F η₀
  have hU:0< Z^d:=Real.rpow_pos_of_pos (zero_lt_one.trans hZ) _
  have hdataF:F.rowData=momentData η₀:=by
    change B.data label=momentData η₀
    rw [hdata,sourceMomentData_base]
  have hMm:S.modulus≤ Ideal.span {rowMaskElement}:=source_product_le_rowMask S.S S.exclusions.bad
  have hη:∀s∈selected,∀I∈primePool S.modulus ⊤ (F.upper s) ((Z^d)^(F.widths s)),
      F.profile s ((I.absNorm:ℝ)/((Z^d)^(F.widths s)))≠0→IsCoprime I η₀.modulus:=by
    intro s hs I hI hn
    change I∈primePool S.modulus ⊤ (B.upper s) ((Z^d)^(B.widths s)) at hI
    change B.profile s ((I.absNorm:ℝ)/((Z^d)^(B.widths s)))≠0 at hn
    rw [hwidth] at hI
    rw [hwidth,hprofile] at hn
    exact hcop label s d hd (fun x=>(S.w x:ℂ)) (B.upper s)
      (by
        intro x hx
        have hn:S.w x≠0:=by simpa using hx
        exact (S.support hn).1.le) I hI hn
  rw [fiber_plain_energy_eq F η₀ hdataF hMm hU selected j k σ t hη]
  exact retained_positive_energy_le_source _ radialMajorant radialMajorant_nonneg radialMajorant_one
    F η₀ selected j k σ t hU (hret rows hrows d a ε tstar T allowance i B hB bin label J K hne).1

end SevenEighths.CenteredMomentDetectorPlainExceptional

end

end OAI
