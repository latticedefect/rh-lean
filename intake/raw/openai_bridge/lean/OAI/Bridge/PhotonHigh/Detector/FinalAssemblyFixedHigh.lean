import OAI.NumberTheory.DirichletL.Detector.FinalAssemblyFixedHigh
import OAI.Bridge.PhotonHigh.Continuation
import OAI.Bridge.PhotonHigh.Detector.CentralClassArithmetic
import OAI.Bridge.PhotonHigh.Detector.CentralDyadicWeight
import OAI.Bridge.PhotonHigh.Detector.CentralExponent
import OAI.Bridge.PhotonHigh.Detector.CentralMixedMargins
import OAI.Bridge.PhotonHigh.Detector.DetectorBatch
import OAI.Bridge.PhotonHigh.Detector.EulerRegion
import OAI.Bridge.PhotonHigh.Detector.FinalAssemblyArithmetic
import OAI.Bridge.PhotonHigh.Detector.FinalAssemblyClass
import OAI.Bridge.PhotonHigh.Detector.FinalAssemblyCollected
import OAI.Bridge.PhotonHigh.Detector.FinalAssemblyData
import OAI.Bridge.PhotonHigh.Detector.FinalAssemblyHigh
import OAI.Bridge.PhotonHigh.Detector.FinalAssemblyIntegral
import OAI.Bridge.PhotonHigh.Detector.FinalAssemblyMomentInput
import OAI.Bridge.PhotonHigh.Detector.FinalAssemblyNormalized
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
import OAI.Bridge.PhotonHigh.Detector.SourceAmplitudeClasses
import OAI.Bridge.PhotonHigh.Detector.SourceBatch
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
import OAI.Bridge.PhotonHigh.PrimeRows.CubeFloorArithmetic
import OAI.Bridge.PhotonHigh.PrimeRows.CubeFloorCollected
import OAI.Bridge.PhotonHigh.PrimeRows.CubeFloorGlobal
import OAI.Bridge.PhotonHigh.PrimeRows.CubeFloorGlobalIntegral
import OAI.Bridge.PhotonHigh.PrimeRows.CubeFloorNormalized
import OAI.Bridge.PhotonHigh.PrimeRows.CubeFloorSaving
import OAI.Bridge.PhotonHigh.PrimeRows.CubeNormalizer
import OAI.Bridge.PhotonHigh.PrimeRows.CubeSlotExponent
import OAI.Bridge.PhotonHigh.PrimeRows.DyadBound
import OAI.Bridge.PhotonHigh.PrimeRows.DyadIntegral
import OAI.Bridge.PhotonHigh.PrimeRows.FixedIntegral
import OAI.Bridge.PhotonHigh.PrimeRows.GeometricTail
import OAI.Bridge.PhotonHigh.PrimeRows.LargeDyad
import OAI.Bridge.PhotonHigh.PrimeRows.LargeSaving
import OAI.Bridge.PhotonHigh.PrimeRows.LargeTail
import OAI.Bridge.PhotonHigh.PrimeRows.NonfloorExponent
import OAI.Bridge.PhotonHigh.PrimeRows.NonfloorTransport
import OAI.Bridge.PhotonHigh.PrimeRows.NonprincipalShift
import OAI.Bridge.PhotonHigh.PrimeRows.NormalizedTransport
import OAI.Bridge.PhotonHigh.PrimeRows.NormalizedTransportSaving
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

/-! Photon-geometry copy of `OAI.NumberTheory.DirichletL.Detector.FinalAssemblyFixedHigh` (generated by `scripts/gen_photon_high.py`; see `Bridge/PhotonGeometry.lean`). -/

namespace OAI

noncomputable section
open scoped Classical BigOperators ContDiff
open Filter
namespace SevenEighths.ProbeFinalAssembly
open HeckeFamily ProbePhysical ProbeHighRowFamily Parameters PrincipalSignalComparison
open HeckeInverseAmplification HeckeDetectorPhysicalSelection HeckeDetectorFiberPartition
open ProbeMellinBoundary

theorem fixed_high_bound_photon (hβ : (41500/48000:ℝ)<HeckeZeroSupremum.beta)
    (D : HighData_photon (HeckeZeroSupremum.beta-41500/48000)) (F : SourceData_photon D)
    (counts : CountParameters F.modulus ⊤ D.t) (τ : ℝ)
    (hτ : 0<τ) (hτd : τ<(1/200:ℝ)/2) (hτcost : 4*τ<(1/200:ℝ)*D.cost)
    (hτt : τ<D.t) (hτ2 : 2*τ≤D.t) (hτeps : τ*(2+4*D.eps)<D.t) :
    ∃C : ℝ,0<C ∧ ∀η : Character,∃Ct : ℝ,0<Ct ∧ ∀ᶠZ : ℝ in atTop,
      ∀C0 : ℝ,0≤C0 → SourceMomentBound_photon F counts η Z τ (C0*Z^D.t) (Z^(2*τ)) →
      ‖F.probe η Z-HeckeSignal.signal (η.excludePrimes F.S F.exclusions.prime)
        (sourceCorrection η F.S) (-52/75) Z‖≤
        (Ct+C*C0*(η.modulus.absNorm:ℝ)^(2*D.eps))*Z^(HeckeZeroSupremum.beta-52/75-D.sigma) := by
  let : NeZero (∏P∈F.S,P) := ⟨fixedPrimeProduct_ne_zero F.S F.exclusions.prime⟩
  have ht := D.t_pos
  have ht1 := D.t_small
  have hconductor : (13/16:ℝ)+D.t+2*D.t≤1147/1400 := by linarith
  obtain ⟨n,hn,C,hC,hbound⟩ := actual_high_probe_from_raw_moments_photon F.modulus ⊤ le_top D.N
    D.e D.eps 1 2 1 D.t (1/200) (1147/1400) D.rmin τ D.ε D.κ D.cost D.t D.t D.t
    D.e_pos D.e_small D.eps_pos (by norm_num) (by norm_num) (by norm_num)
    ht.le (by norm_num) (by norm_num) (by norm_num) D.rmin_pos hτ D.epsilon_pos D.kappa_pos
    D.cost_pos.le ht D.phase_budget D.epsilon_gap ht (by linarith) hτeps
    F.S F.exclusions F.first F.maximal D.ell D.slots_injective
    (fun j=>(D.slots_bounds j).2.1) (fun j=>(D.slots_bounds j).2.2)
    (fun _=>F.w) (fun _=>F.support) (fun _=>F.smooth) (fun _=>F.bounded)
    (fun _=>F.compact) (fun _=>F.nonzero) D.slots_sum
    (by norm_num) D.epsilon_small D.kappa_small hτd hτcost (by nlinarith [D.detector_budget])
    F.w F.smooth F.compact F.positive_support (fun y=>(F.bounded y).1) F.nonzero
    1 2 1 (by norm_num) (by norm_num) (by norm_num) F.support (fun y=>(F.bounded y).2)
    D.t D.t D.t (2*τ) D.t ht ht ht (by linarith)
    D.t (2*D.t) D.t ht (by linarith) (by positivity) D.count_budget (by nlinarith [D.central_budget])
    F.W F.W 1 2 1 2 (by norm_num) (by norm_num) F.complex_support F.complex_support
    F.real F.real F.nonnegative F.nonnegative F.complex_nonzero F.complex_nonzero
    (D.t/8) (by positivity) (D.t/8) (by positivity) (by norm_num) hconductor (by linarith) hβ.le
    D.sigma D.sigma_pos D.geometric_budget D.principal_budget D.window_budget D.floor_budget D.high_saving counts
  refine ⟨C,hC,?_⟩
  intro η
  obtain ⟨Ct,hCt,hb⟩ := hbound η
  refine ⟨Ct,hCt,?_⟩
  filter_upwards [hb,sourceDyad_geometry_eventually (1/200) (1147/1400) D.t (13/16+D.t)
    (by norm_num) (by norm_num) ht hconductor,
    HeckeDyadic.constant_absorbed_eventually (3*(n:ℝ)+1) τ hτ,
    eventually_gt_atTop (1:ℝ)] with Z hb hgeo hnheight hZ
  intro C0 hC0 hmom
  obtain ⟨hnorm,idx,grid,hlabels,hbins,hray,hestimate⟩ := hb
  apply hestimate C0 hC0
  intro k hk i hi j hj
  dsimp only
  intro hne t htheight
  let rows := supportedNonfloorRows F.S F.maximal (rowBand (Z^(1/100:ℝ)) (Z^((13/16:ℝ)+D.t))) grid
  let rows' := cubeBinRows (rows∩dyadicRows 1 k) idx grid i j
  have hsub : rows'⊆rows∩dyadicRows 1 k := Finset.filter_subset _ _
  have hsubr : rows'⊆rows := hsub.trans Finset.inter_subset_left
  have hrows : ∀u∈rows,u.val≠1 ∧ Z^(1/100:ℝ)≤rowNorm u ∧ rowNorm u≤Z^(13/16+D.t) := by
    intro u hu
    have hh := mem_rowBand.mp ((mem_supportedNonfloorRows F.S F.maximal _ grid u).mp hu).1
    exact ⟨hh.1,hh.2.1,hh.2.2.le⟩
  have hg := hgeo rows hrows k (hne.mono hsub)
  obtain ⟨u,hu⟩ := hne
  have huj : grid u=j := ((mem_cubeBinRows _ idx grid i j u).mp hu).2.2
  have hjne : j≠0 := huj ▸ ((mem_supportedNonfloorRows F.S F.maximal _ grid u).mp (hsubr hu)).2.2
  have ha : (51/100:ℝ)<51/100+D.e*j := by
    have hjp : (0:ℝ)<j := by exact_mod_cast Nat.pos_of_ne_zero hjne
    nlinarith [D.e_pos]
  have ha' : (51/100:ℝ)+D.e*j≤1 := by simpa only [huj] using (hbins u).2.1
  have hrow' : ∀v∈rows',v.val≠1 ∧ Z^(1/100:ℝ)≤rowNorm v ∧
      (calibrationForSet F.S F.maximal).residueMonoid v.val≠0 ∧
      rowNorm v≤Z^(sourceDyadConductor Z D.t k-D.t) := by
    intro v hv
    exact ⟨(hrows v (hsubr hv)).1,(hrows v (hsubr hv)).2.1,
      ((mem_supportedNonfloorRows F.S F.maximal _ grid v).mp (hsubr hv)).2.1,hg.2.2.2.2.2 v (hsub hv)⟩
  have hi' : (i:ℝ)≤n := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hheight : (3*i+1:ℕ)*Z^τ≤Z^(2*τ) := by
    have hZp : 0<Z := zero_lt_one.trans hZ
    calc
      _≤(3*(n:ℝ)+1)*Z^τ := by push_cast;gcongr
      _≤Z^τ*Z^τ := mul_le_mul_of_nonneg_right hnheight (by positivity)
      _=Z^(2*τ) := by rw [←Real.rpow_add hZp];congr 1;ring
  apply hmom rows' (sourceDyadConductor Z D.t k) (51/100+D.e*j) hg.2.2.1 hg.2.2.2.1 ha ha' hrow' i
    ((17/50:ℂ)+t.1.2*Complex.I)
  · simp
  · simpa using htheight.2.trans hheight

end SevenEighths.ProbeFinalAssembly

end

end OAI
