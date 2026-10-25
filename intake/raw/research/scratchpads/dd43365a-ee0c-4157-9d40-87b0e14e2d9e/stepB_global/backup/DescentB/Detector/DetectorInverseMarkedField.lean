import OAI.NumberTheory.DirichletL.Detector.DetectorInverseMarkedField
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
import OAI.Bridge.DescentB.Dictionary.InverseMarkedReferenceDeletedEnergy
import OAI.Bridge.DescentB.Dictionary.InverseMarkedReferenceFiberEnergy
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

/-! Boundary copy of `OAI.NumberTheory.DirichletL.Detector.DetectorInverseMarkedField` at θ = 30001/48000 (generated by `scripts/gen_half.py`, config `descB_patches`). -/

namespace OAI

noncomputable section

open scoped Classical BigOperators Topology SchwartzMap ContDiff
namespace SevenEighths.ProbeDetectorInverseMarkedField
open HeckeFamily HeckeDyadic HeckeInverseAmplification InverseMoment
open HeckeDetectorRawFiber HeckeDetectorBatch HeckeDetectorCoefficientTransfer
open ProbeHighRowFamily ProbeFinalAssembly Filter
open DetectorDictionaryInverseMarkedReference DetectorDictionaryInverseClippedUniform
local notation "O"=> HeckeFamily.O

variable (M:Ideal O)[NeZero M]
local instance descBInstDetectorInverseMarkedField1 :Finite (O⧸M):=Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne M)
variable (H:Subgroup (O⧸M)ˣ)(hH:RayOrthogonality.globalUnits M≤ H)
local instance descBInstDetectorInverseMarkedField2 :Fintype (Sum Bool (RayQuotient.Characters M H)):=Fintype.ofFinite _

theorem source_batch_inverse_marked_descB {Δ:ℝ}{D:Parameters.HighData_descB Δ}
    (S:SourceData_descB D):
    ∃J:ℕ,∀η:Character,∃C:ℝ,0< C ∧ ∀ᶠZ:ℝ in atTop,
    1< Z ∧ ∀d:ℝ,(1/200:ℝ)≤ d →
    ∀(a ε tstar T allowance:ℝ)(i:ℕ)
      (B:Batch M H (Sum Bool (RayQuotient.Characters M H)) (Fin D.N)
        (Z^d) a ε tstar T allowance i),
      B.data=sourceMomentData M H hH S.S S.exclusions.prime η →
      B.profile=(fun _ x=>(S.w x:ℂ)) → B.upper=(fun _=>2) →
      B.widths=(fun s=> D.ell s/d) → (∀s,(B.external s).re=17/50) →
    ∀bin label left right,∀hne:(B.fiberRows bin label left right).Nonempty,
    ∀height:ℝ,0≤ height →
    let F:=B.fiber bin label left right hne;
    ∀selected:Finset (Fin D.N),selected⊆F.slots →
      F.r+2*(∑s∈selected,F.widths s)<1 → 2*F.r+8*(∑s∈selected,F.widths s)<3 →
    ∀n:ℕ,n≤2 → ∀s∈Set.Icc (0:ℝ) 1,∀t∈Set.Icc (-height) height,
      (∑u∈F.rows,‖polynomial (F.family u F.label) true
        ((HeckeDetectorRowwisePolynomial.logProfile^[n]) F.inverseProfile)
        ((Z^d)^F.r) s t*F.physicalProduct selected u‖^2)≤
        (C*(1+height)^J)*(Z^d)^(1+D.t) := by
  obtain ⟨Jref,hreference⟩:=fiber_reference_energy_descB S referenceWindow (1/18) (13/4)
    (by norm_num) (by norm_num)
    (fun x hx=> referenceWindow_support (subset_tsupport _ hx)) (referenceWindow.smooth ⊤)
    D.t D.t_pos D.N
  obtain ⟨J,Cfourier,hCfourier,hfourier⟩:=DetectorDictionaryInverseMarkedUniform.fiber_inverse_height_uniform Jref
  refine ⟨J,?_⟩
  intro η
  let data:=sourceMomentData M H hH S.S S.exclusions.prime η
  choose C U₀ hC hU₀ hb using fun label=> hreference (data label)
  let Csum:ℝ:=1+∑label,C label
  have hCsum:0< Csum:=by
    have hh:=Finset.sum_nonneg (fun label (_:label∈Finset.univ)=>(hC label).le)
    dsimp [Csum];linarith
  have hClabel (label):C label≤ Csum:=by
    have hh:=Finset.single_le_sum (fun label (_:label∈Finset.univ)=>(hC label).le) (Finset.mem_univ label)
    dsimp [Csum];linarith
  have hscale:∀ᶠZ:ℝ in atTop,∀label,∀d:ℝ,(1/200:ℝ)≤ d → U₀ label≤ Z^d := by
    apply Filter.eventually_all.mpr
    intro label
    exact HeckeDetectorDyadicGeometry.uniform_scale_threshold (1/200) (U₀ label) (by norm_num)
  refine ⟨Cfourier*Csum,mul_pos hCfourier hCsum,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),hscale,
    deleted_large_eventually data D.ell (fun s=>(D.slots_bounds s).1),
    sourceMoment_fiber_prime_geometry_eventually_descB M H hH S η D.t D.t_pos] with Z hZ hscale hlarge hgeom
  refine ⟨hZ,?_⟩
  intro d hd a ε tstar T allowance i B hdata hprofile0 hupper hwidths hz bin label left right hne
    height hheight F selected hselected hfirst hsecond n hn s hs t ht
  have hd0:0< d:=by linarith
  have hUone:1< Z^d:=Real.one_lt_rpow hZ hd0
  have hUp:0< Z^d:=zero_lt_one.trans hUone
  have hprofile:B.profile=(fun _=>(S.W:ℝ→ℂ)) := by
    rw [hprofile0]
    funext j x
    exact (S.complex_eq x).symm
  have hfd:F.rowData=data label:=by change B.data label=data label;rw [hdata]
  have hfp (j):F.profile j=S.W:=by change B.profile j=S.W;rw [hprofile]
  have hfu (j):F.upper j=2:=by change B.upper j=2;rw [hupper]
  have hfw (j):F.widths j=D.ell j/d:=by change B.widths j=_;rw [hwidths]
  have hfe (j):(F.external j).re≤1:=by change (B.external j).re≤1;rw [hz j];norm_num
  have hdis:((Finset.univ:Finset selected):Set selected).PairwiseDisjoint (fiberLists F selected) := by
    intro j hj k hk hjk
    exact (hgeom.2 d hd a ε tstar T allowance i B hdata hprofile0 hupper hwidths hz
      bin label left right hne).1 j k (fun he=> hjk (Subtype.ext he))
  have hlargeF:∀j∈selected,((DetectorDictionaryInverseRawInitialGates.deletedBase (data label)).modulus.absNorm:ℝ)<
      (Z^d)^(F.widths j) := by
    intro j hj
    rw [hfw]
    exact hlarge.2 d hd0 label j
  have hr:0≤ F.r:=Real.logb_nonneg hUone (one_le_pow₀ (by norm_num : (1:ℝ)≤2))
  have href (v:ℝ):
      (∑u∈F.rows,‖polynomial (F.family u F.label) true (childLogTest referenceWindow v)
        ((Z^d)^F.r) 0 0*F.physicalProduct selected u‖^2)≤
      (Csum*(Z^d)^(1+D.t))*(1+‖v‖)^(2*Jref) := by
    have hh:=hb label (Z^d) (hscale label d hd) M H F selected hfd
      (by simpa using Finset.card_le_univ selected) (fun j _=> hfp j) (fun j _=> hfu j)
      (fun j hj=>(F.widths_pos j (hselected hj)).le) (fun j _=> hfe j) hdis hlargeF hr hfirst hsecond v
    rw [(show 2*Jref=Jref*2 by omega),pow_mul]

    apply hh.trans
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact mul_le_mul_of_nonneg_right (hClabel label) (Real.rpow_nonneg hUp.le _)
  have hh:=hfourier F selected hUp (Csum*(Z^d)^(1+D.t)) (by positivity) href
    n hn s hs height t hheight ht
  convert hh using 1 ; ring

end SevenEighths.ProbeDetectorInverseMarkedField

end

end OAI
