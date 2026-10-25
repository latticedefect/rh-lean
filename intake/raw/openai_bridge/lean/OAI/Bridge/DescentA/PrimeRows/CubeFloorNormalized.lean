import OAI.NumberTheory.DirichletL.PrimeRows.CubeFloorNormalized
import OAI.Bridge.DescentA.Continuation
import OAI.Bridge.DescentA.Detector.CentralCubeNorm
import OAI.Bridge.DescentA.Detector.CentralExponent
import OAI.Bridge.DescentA.Detector.CentralPrimeSum
import OAI.Bridge.DescentA.Detector.CompensationActual
import OAI.Bridge.DescentA.Detector.EulerRegion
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
import OAI.Bridge.DescentA.Detector.SourceExclusions
import OAI.Bridge.DescentA.Detector.SpectralCompensation
import OAI.Bridge.DescentA.Detector.TuplePrincipal
import OAI.Bridge.DescentA.Hecke.DetectorRowCountCrossing
import OAI.Bridge.DescentA.Hecke.DetectorRowCountOptimization
import OAI.Bridge.DescentA.Hecke.Signal
import OAI.Bridge.DescentA.Hecke.SignalBounds
import OAI.Bridge.DescentA.Hecke.SignalShift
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
import OAI.Bridge.DescentA.PrimeRows.CubeFloorGlobal
import OAI.Bridge.DescentA.PrimeRows.CubeFloorGlobalIntegral
import OAI.Bridge.DescentA.PrimeRows.CubeNormalizer
import OAI.Bridge.DescentA.PrimeRows.CubePrimeBound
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
import OAI.Bridge.DescentA.PrimeRows.NonprincipalBoundary
import OAI.Bridge.DescentA.PrimeRows.NonprincipalContour
import OAI.Bridge.DescentA.PrimeRows.NonprincipalShift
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

/-! Boundary copy of `OAI.NumberTheory.DirichletL.PrimeRows.CubeFloorNormalized` at θ = 18001/24000 (generated by `scripts/gen_half.py`, config `descA_patches`). -/

namespace OAI

noncomputable section
open scoped Classical BigOperators Topology ContDiff
open Filter Set
namespace SevenEighths.ProbeHighRowFamily
open HeckeFamily HeckeInverseAmplification ProbePhysical ProbeMellinBoundary
open ProbeRaySlots HeckeDetectorPhysicalSelection
local notation "O" => HeckeFamily.O
variable (M : Ideal O) [NeZero M]
local instance descAInstCubeFloorNormalized1 : Finite (O ⧸ M) := Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne M)
variable (H : Subgroup (O ⧸ M)ˣ) (hH : RayOrthogonality.globalUnits M≤ H)

omit [NeZero M] in
private theorem normalizedFloorPoolOutside (S : Finset (Ideal O)) (N : ℕ) (c b : ℝ) (Y : Fin N→ℝ) :
    ∀j P,P∈pool (RayQuotient.identityClass M H) S c b (Y j) → P.val∉S :=
  fun j P hP=>(mem_pool _ S c b (Y j) P).mp hP |>.2.2.2

theorem actual_normalized_floor_cube_descA (N n : ℕ) (e eps c b A R dmin dmax rmin τ ε κ cost mesh δ margin loss : ℝ)
    (he : 0< e) (he1 : e<1/1000) (heps : 0< eps) (hc : 0< c) (hcb : c≤ b) (hA : 0≤ A)
    (hR : 0≤ R) (hdmin : 0< dmin) (hdmax : 0≤ dmax) (hdRange : dmin≤ dmax) (hrmin : 0< rmin)
    (hτ : 0<τ) (hε : 0<ε) (hκ : 0<κ) (hcost : 0≤ cost) (hmesh : 0< mesh) (hδ : 0<δ)
    (hbudget : 8*e*R+κ≤ε) (hgap : ε< rmin*mesh) (hmargin : 0< margin)
    (hheight : 2*τ< dmin*cost) (hloss : τ*(2+4*eps)< loss)
    (S : Finset (Ideal O)) (hS : SourceExclusions_descA S) (hfirst : FirstTail (4*e) S)
    (hmax : ∀P∈S,P.IsMaximal)
    (ell : Fin N→ℝ) (hell : Function.Injective ell)
    (hello : ∀j,dmax*rmin≤ ell j) (hellhi : ∀j,ell j≤ dmin*R)
    (W : Fin N→ℝ→ℝ)
    (hWs : ∀j,Function.support (W j)⊆Ioo c b) (hW : ∀j,ContDiff ℝ ∞ (W j)) (hWB : ∀j t,0≤ W j t ∧ W j t≤ A)
    (hcompact : ∀j,HasCompactSupport (W j)) (hne : ∀j,W j≠0)
    (hellsum : ∑j,ell j=1/6)
    (W0 W1 : SchwartzMap ℝ ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0< a0) (ha1 : 0< a1)
    (hW0 : Function.support W0⊆Icc a0 b0) (hW1 : Function.support W1⊆Icc a1 b1)
    (hr0 : ∀y,(W0 y).im=0) (hr1 : ∀y,(W1 y).im=0)
    (hp0 : ∀y,0≤(W0 y).re) (hp1 : ∀y,0≤(W1 y).re) (hn0 : W0≠0) (hn1 : W1≠0)
    (nu : ℝ) (hnu : 0< nu) :
    letI : NeZero (∏P∈S,P) := ⟨fixedPrimeProduct_ne_zero S hS.prime⟩
    ∃C : ℝ,0< C ∧ ∀η : Character,∀ᶠ Z : ℝ in atTop,
      ∀d : ℝ,dmin≤ d → d≤ dmax → ∀(v : ℝ),0≤ v → ∀rows : Finset FreeRow,
      (∀u∈rows,u.val≠1 ∧ Z^δ≤ rowNorm u ∧
        (calibrationForSet S hmax).residueMonoid u.val≠0 ∧ rowNorm u≤ Z^(d-margin)) →
      (∀u∈rows,rowNorm u≤ Z^v) →
      ∀i : ℕ,i≤ n →
      (∀u∈rows,detectorMaximum (sourceDetectorFamily S hS.prime η u (rayCubeFamily M H hH u))
        (3*(i+1:ℕ)*Z^τ)<51/100+2*e) →
      let Yp : Fin N→ℝ := fun j=> Z^(ell j)
      let T : Fin N→Finset PrimeIdeal := fun j=> pool (RayQuotient.identityClass M H) S c b (Yp j)
      let normer := PrincipalMellinResidues.sourceResidueConstant W0 W1 (∏P∈S,P)*
        (Probe.principalScalar Finset.univ Z (1/6)
          (PrincipalSignalComparison.slotMass T (ProbePrincipalResidueActual.residueWeights W Yp)) : ℂ)
      normer≠0 ∧ ‖finiteCentralCubeRows_descA S hS hmax η rows T (normalizedFloorPoolOutside M H S N c b Yp) (fun j y=>(W j y:ℂ)) Yp
        W0 W1 (Z^(17/48:ℝ)) (Z^(5747/12000:ℝ)) Z e (fun _=>51/100) (fun _=>(3*i+1:ℕ)*Z^τ)/normer‖≤
        C*(η.modulus.absNorm:ℝ)^(2*eps)*
          Z^(ProbeCentralExponent.sourceExponent (51/100) v 1 (1/100)+
            ProbeCentralExponent.realLoss N v e eps loss mesh+nu) := by
  let : NeZero (∏P∈S,P) := ⟨fixedPrimeProduct_ne_zero S hS.prime⟩
  let WC : Fin N→ℝ→ℂ := fun j y=>(W j y:ℂ)
  have hWC (j : Fin N) : ContDiff ℝ ∞ (WC j) := Complex.ofRealCLM.contDiff.comp (hW j)
  have hWCs (j : Fin N) : Function.support (WC j)⊆Ioo c b := by
    intro y hy
    apply hWs j
    intro hh
    exact hy (by dsimp [WC];rw [hh];simp)
  have hWCB (j : Fin N) (y : ℝ) : ‖WC j y‖≤ A := by
    simpa only [WC,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hWB j y).1] using (hWB j y).2
  obtain ⟨Cg,hCg,hbound⟩ := actual_global_floor_cube_norm_descA M H hH N n e eps c b A R dmin dmax rmin τ ε κ cost mesh δ margin loss
    he he1 heps hc hcb hA hR hdmin hdmax hdRange hrmin hτ hε hκ hcost hmesh hδ hbudget hgap hmargin hheight hloss
    S hS hfirst hmax ell hell hello hellhi WC hWCs hWC hWCB hellsum
    W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
  have hellpos (j : Fin N) : 0< ell j :=
    (mul_pos (hdmin.trans_le hdRange) hrmin).trans_le (hello j)
  obtain ⟨Cn,hCn,hnormer⟩ := actual_ray_normalizer_inverse_descA M H hH S hS c b hc hcb ell hellpos hellsum
    W hW hcompact hWs (fun j y=>(hWB j y).1) hne W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
    hr0 hr1 hp0 hp1 hn0 hn1 nu hnu
  refine ⟨Cg*Cn,mul_pos hCg hCn,?_⟩
  intro η
  filter_upwards [hbound η,hnormer,eventually_gt_atTop (0:ℝ)] with Z hb hn hZ
  intro d hd hd' v hv rows hrows hnorm i hi hbin
  dsimp only at hn ⊢
  refine ⟨hn.1,?_⟩
  have hh := hb d hd hd' v hv rows hrows hnorm i hi hbin
  rw [div_eq_mul_inv,norm_mul]
  have hm := mul_le_mul hh hn.2 (norm_nonneg _) (by positivity)
  apply hm.trans_eq
  rw [Real.rpow_add hZ (ProbeCentralExponent.sourceExponent (51/100) v 1 (1/100)+
    ProbeCentralExponent.realLoss N v e eps loss mesh) nu]
  ring

end SevenEighths.ProbeHighRowFamily

end

end OAI
