import OAI.NumberTheory.DirichletL.Detector.DetectorInverseMarkedField
import OAI.Bridge.PhotonHigh.Continuation
import OAI.Bridge.PhotonHigh.Detector.CentralDyadicWeight
import OAI.Bridge.PhotonHigh.Detector.CentralExponent
import OAI.Bridge.PhotonHigh.Detector.CentralMixedMargins
import OAI.Bridge.PhotonHigh.Detector.DetectorMomentPrimeGeometry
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
import OAI.Bridge.PhotonHigh.Dictionary.InverseMarkedReferenceDeletedEnergy
import OAI.Bridge.PhotonHigh.Dictionary.InverseMarkedReferenceFiberEnergy
import OAI.Bridge.PhotonHigh.Dictionary.InverseMarkedReferencePrimeGates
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

/-! Photon-geometry copy of `OAI.NumberTheory.DirichletL.Detector.DetectorInverseMarkedField` (generated by `scripts/gen_photon_high.py`; see `Bridge/PhotonGeometry.lean`). -/

namespace OAI

noncomputable section

open scoped Classical BigOperators Topology SchwartzMap ContDiff
namespace SevenEighths.ProbeDetectorInverseMarkedField
open HeckeFamily HeckeDyadic HeckeInverseAmplification InverseMoment
open HeckeDetectorRawFiber HeckeDetectorBatch HeckeDetectorCoefficientTransfer
open ProbeHighRowFamily ProbeFinalAssembly Filter
open DetectorDictionaryInverseMarkedReference DetectorDictionaryInverseClippedUniform
local notation "O"=>HeckeFamily.O

variable (M:Ideal O)[NeZero M]
local instance photonInstDetectorInverseMarkedField1 :Finite (O⧸M):=Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne M)
variable (H:Subgroup (O⧸M)ˣ)(hH:RayOrthogonality.globalUnits M≤H)
local instance photonInstDetectorInverseMarkedField2 :Fintype (Sum Bool (RayQuotient.Characters M H)):=Fintype.ofFinite _

theorem source_batch_inverse_marked_photon {Δ:ℝ}{D:Parameters.HighData_photon Δ}
    (S:SourceData_photon D):
    ∃J:ℕ,∀η:Character,∃C:ℝ,0<C ∧ ∀ᶠZ:ℝ in atTop,
    1<Z ∧ ∀d:ℝ,(1/200:ℝ)≤d →
    ∀(a ε tstar T allowance:ℝ)(i:ℕ)
      (B:Batch M H (Sum Bool (RayQuotient.Characters M H)) (Fin D.N)
        (Z^d) a ε tstar T allowance i),
      B.data=sourceMomentData M H hH S.S S.exclusions.prime η →
      B.profile=(fun _ x=>(S.w x:ℂ)) → B.upper=(fun _=>2) →
      B.widths=(fun s=>D.ell s/d) → (∀s,(B.external s).re=17/50) →
    ∀bin label left right,∀hne:(B.fiberRows bin label left right).Nonempty,
    ∀height:ℝ,0≤height →
    let F:=B.fiber bin label left right hne;
    ∀selected:Finset (Fin D.N),selected⊆F.slots →
      F.r+2*(∑s∈selected,F.widths s)<1 → 2*F.r+8*(∑s∈selected,F.widths s)<3 →
    ∀n:ℕ,n≤2 → ∀s∈Set.Icc (0:ℝ) 1,∀t∈Set.Icc (-height) height,
      (∑u∈F.rows,‖polynomial (F.family u F.label) true
        ((HeckeDetectorRowwisePolynomial.logProfile^[n]) F.inverseProfile)
        ((Z^d)^F.r) s t*F.physicalProduct selected u‖^2)≤
        (C*(1+height)^J)*(Z^d)^(1+D.t) := by
  obtain ⟨Jref,hreference⟩:=fiber_reference_energy_photon S referenceWindow (1/18) (13/4)
    (by norm_num) (by norm_num)
    (fun x hx=>referenceWindow_support (subset_tsupport _ hx)) (referenceWindow.smooth ⊤)
    D.t D.t_pos D.N
  obtain ⟨J,Cfourier,hCfourier,hfourier⟩:=DetectorDictionaryInverseMarkedUniform.fiber_inverse_height_uniform Jref
  refine ⟨J,?_⟩
  intro η
  let data:=sourceMomentData M H hH S.S S.exclusions.prime η
  choose C U₀ hC hU₀ hb using fun label=>hreference (data label)
  let Csum:ℝ:=1+∑label,C label
  have hCsum:0<Csum:=by
    have hh:=Finset.sum_nonneg (fun label (_:label∈Finset.univ)=>(hC label).le)
    dsimp [Csum];linarith
  have hClabel (label):C label≤Csum:=by
    have hh:=Finset.single_le_sum (fun label (_:label∈Finset.univ)=>(hC label).le) (Finset.mem_univ label)
    dsimp [Csum];linarith
  have hscale:∀ᶠZ:ℝ in atTop,∀label,∀d:ℝ,(1/200:ℝ)≤d → U₀ label≤Z^d := by
    apply Filter.eventually_all.mpr
    intro label
    exact HeckeDetectorDyadicGeometry.uniform_scale_threshold (1/200) (U₀ label) (by norm_num)
  refine ⟨Cfourier*Csum,mul_pos hCfourier hCsum,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),hscale,
    deleted_large_eventually data D.ell (fun s=>(D.slots_bounds s).1),
    sourceMoment_fiber_prime_geometry_eventually_photon M H hH S η D.t D.t_pos] with Z hZ hscale hlarge hgeom
  refine ⟨hZ,?_⟩
  intro d hd a ε tstar T allowance i B hdata hprofile0 hupper hwidths hz bin label left right hne
    height hheight F selected hselected hfirst hsecond n hn s hs t ht
  have hd0:0<d:=by linarith
  have hUone:1<Z^d:=Real.one_lt_rpow hZ hd0
  have hUp:0<Z^d:=zero_lt_one.trans hUone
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
      bin label left right hne).1 j k (fun he=>hjk (Subtype.ext he))
  have hlargeF:∀j∈selected,((DetectorDictionaryInverseRawInitialGates.deletedBase (data label)).modulus.absNorm:ℝ)<
      (Z^d)^(F.widths j) := by
    intro j hj
    rw [hfw]
    exact hlarge.2 d hd0 label j
  have hr:0≤F.r:=Real.logb_nonneg hUone (one_le_pow₀ (by norm_num : (1:ℝ)≤2))
  have href (v:ℝ):
      (∑u∈F.rows,‖polynomial (F.family u F.label) true (childLogTest referenceWindow v)
        ((Z^d)^F.r) 0 0*F.physicalProduct selected u‖^2)≤
      (Csum*(Z^d)^(1+D.t))*(1+‖v‖)^(2*Jref) := by
    have hh:=hb label (Z^d) (hscale label d hd) M H F selected hfd
      (by simpa using Finset.card_le_univ selected) (fun j _=>hfp j) (fun j _=>hfu j)
      (fun j hj=>(F.widths_pos j (hselected hj)).le) (fun j _=>hfe j) hdis hlargeF hr hfirst hsecond v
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
