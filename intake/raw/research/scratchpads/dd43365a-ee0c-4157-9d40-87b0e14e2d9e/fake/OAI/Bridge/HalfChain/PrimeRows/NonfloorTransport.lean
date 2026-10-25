import OAI.NumberTheory.DirichletL.PrimeRows.NonfloorTransport
import OAI.Bridge.HalfChain.Continuation
import OAI.Bridge.HalfChain.Detector.CentralCubeNorm
import OAI.Bridge.HalfChain.Detector.CentralExponent
import OAI.Bridge.HalfChain.Detector.CentralPrimeSum
import OAI.Bridge.HalfChain.Detector.CompensationActual
import OAI.Bridge.HalfChain.Detector.EulerRegion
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
import OAI.Bridge.HalfChain.Hecke.DetectorRowCountCrossing
import OAI.Bridge.HalfChain.Hecke.DetectorRowCountOptimization
import OAI.Bridge.HalfChain.Hecke.Signal
import OAI.Bridge.HalfChain.Hecke.SignalBounds
import OAI.Bridge.HalfChain.Hecke.SignalShift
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

/-! Boundary copy of `OAI.NumberTheory.DirichletL.PrimeRows.NonfloorTransport` at θ = 1/2 (generated by `scripts/gen_half.py`, config `half_patches`). -/

namespace OAI

noncomputable section
open scoped Classical BigOperators Topology ContDiff
open Filter Set
namespace SevenEighths.ProbeHighRowFamily
open HeckeFamily HeckeInverseAmplification ProbePhysical ProbeMellinBoundary CompletedGauss
open ProbeRaySlots PrincipalMellinResidues PrincipalSignalComparison ProbePrincipalResidueActual
local notation "O" => HeckeFamily.O
variable (M : Ideal O) [NeZero M]
local instance halfInstNonfloorTransport1 : Finite (O ⧸ M) := Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne M)
variable (H : Subgroup (O ⧸ M)ˣ) (hH : RayOrthogonality.globalUnits M≤ H)

omit [NeZero M] in
private theorem nonfloorTransportPoolOutside (S : Finset (Ideal O)) (K : ℕ) (a b : ℝ) (Y : Fin K→ℝ) :
    ∀j P,P∈pool (RayQuotient.identityClass M H) S a b (Y j) → P.val∉S :=
  fun j P hP=>(mem_pool _ S a b (Y j) P).mp hP |>.2.2.2

theorem actual_nonfloor_probe_transport_half (K : ℕ) (e δ a b B ζ saving τ ellMin nu : ℝ)
    (he : 0< e) (he' : e<1/1000) (hδ : 0<δ) (hδ' : δ≤1/2) (hζ : 0<ζ) (hζ' : ζ≤1/48) (hτ : 0<τ)
    (ha : 0< a) (hab : a≤ b) (hB : 0≤ B) (hmin : 0< ellMin) (hnu : 0< nu)
    (hβ : (1/2:ℝ)≤ HeckeZeroSupremum.beta)
    (S : Finset (Ideal O)) (hS : SourceExclusions_half S) (hmax : ∀P∈S,P.IsMaximal)
    (hfirst : FirstTail (4*e) S)
    (ell : Fin K→ℝ) (hell : ∀j,ellMin≤ ell j) (hellinj : Function.Injective ell) (hellsum : ∑j,ell j=1/6)
    (W : Fin K→ℝ→ℝ) (hW : ∀j,ContDiff ℝ ∞ (W j)) (hcompact : ∀j,HasCompactSupport (W j))
    (hsupp : ∀j,Function.support (W j)⊆Ioo a b) (hWB : ∀j y,0≤ W j y ∧ W j y≤ B) (hne : ∀j,W j≠0)
    (W0 W1 : SchwartzMap ℝ ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0< a0) (ha1 : 0< a1)
    (hW0 : Function.support W0⊆Icc a0 b0) (hW1 : Function.support W1⊆Icc a1 b1)
    (hr0 : ∀y,(W0 y).im=0) (hr1 : ∀y,(W1 y).im=0)
    (hp0 : ∀y,0≤(W0 y).re) (hp1 : ∀y,0≤(W1 y).re) (hn0 : W0≠0) (hn1 : W1≠0)
    (sigma : ℝ) (hsigma : 0< sigma)
    (hgeometric : sigma+8*e+nu≤629/8000) (hprincipal : sigma+nu≤17/48000)
    (hwindow : sigma+e≤(1/2)*ellMin) (hlarge : sigma+nu≤ saving+-3/16)
    (eps R dmin dmax rmin ε κ cost mesh margin loss : ℝ)
    (heps : 0< eps) (hR : 0≤ R) (hdmin : 0< dmin) (hdmax : 0≤ dmax) (hdRange : dmin≤ dmax)
    (hrmin : 0< rmin) (hε : 0<ε) (hκ : 0<κ) (hcost : 0≤ cost) (hmesh : 0< mesh) (hmargin : 0< margin)
    (hphasebudget : 8*e*R+κ≤ε) (hphasegap : ε< rmin*mesh)
    (hheight : 2*τ< dmin*cost) (hloss : τ*(2+4*eps)< loss)
    (hcap : 13/16+ζ≤ dmax-margin)
    (helllo : ∀j,dmax*rmin≤ ell j) (hellhi : ∀j,ell j≤ dmin*R)
    (hfloorbudget : 2*ζ+26*e+(K+8)*eps+loss+mesh/6+nu+sigma≤1137/200000) :
    let : NeZero (∏P∈S,P) := ⟨fixedPrimeProduct_ne_zero S hS.prime⟩
    ∃n : ℕ,0< n ∧ ∀η : Character,∃C : ℝ,0< C ∧ ∀ᶠ Z : ℝ in atTop,
      let Yp := fun j=> Z^(ell j)
      let T := fun j=> pool (RayQuotient.identityClass M H) S a b (Yp j)
      let hT := nonfloorTransportPoolOutside M H S K a b Yp
      let WC : Fin K→ℝ→ℂ := fun j y=>(W j y:ℂ)
      let normer := sourceResidueConstant W0 W1 (∏P∈S,P)*
        (Probe.principalScalar Finset.univ Z (1/6) (slotMass T (residueWeights W Yp)) : ℂ)
      normer≠0 ∧ ∃idx grid : FreeRow→ℕ,
      (∀u,1 ≤ idx u ∧ idx u ≤ n ∧ grid u ≤ ⌊(49/100:ℝ)/e⌋₊ ∧
        ((3*idx u+1:ℕ):ℝ)*Z^τ+Z^τ/2≤(3*idx u+2:ℕ)*Z^τ) ∧
      (∀u, let a : ℝ := 51/100+e*grid u
        (51/100:ℝ)≤ a ∧ a≤1 ∧
        a≤ detectorMaximum (sourceDetectorFamily S hS.prime η u (rayCubeFamily M H hH u)) (3*idx u*Z^τ) ∧
        detectorMaximum (sourceDetectorFamily S hS.prime η u (rayCubeFamily M H hH u)) (3*idx u*Z^τ)< a+e ∧
        detectorMaximum (sourceDetectorFamily S hS.prime η u (rayCubeFamily M H hH u)) (3*(idx u+1:ℕ)*Z^τ)< a+2*e ∧
        (51/100< a → ∃j s,LFunction (sourceDetectorFamily S hS.prime η u (rayCubeFamily M H hH u) j) s=0 ∧
          ¬((sourceDetectorFamily S hS.prime η u (rayCubeFamily M H hH u) j).residue=1 ∧ s=1) ∧
          a≤ s.re ∧ s.re< a+e ∧ |s.im|≤3*idx u*Z^τ)) ∧
      (∀u∈rowBand (Z^(1/100:ℝ)) (Z^((13/16:ℝ)+ζ)),
        (calibrationForSet S hmax).residueMonoid u.val≠0 →
        (∀θ,(rayCubeFamily M H hH u θ).residue≠1) ∧
        (∀θ,(rayCubeFamily M H hH u θ).modulus.absNorm≤
          conductorConstant*M.absNorm*(Ideal.span {u.val}:Ideal O).absNorm) ∧
        ∀hnp : ∀θ,(rayCubeFamily M H hH u θ).residue≠1,
        HeckeDetectorZeros.zeroMaximum (rayCubeFamily M H hH u) hnp
          (3*(idx u+1:ℕ)*Z^τ)<(51/100:ℝ)+e*grid u+2*e) ∧
      let alpha : FreeRow→ℝ := fun u=>51/100+e*grid u
      let height : FreeRow→ℝ := fun u=>(3*idx u+1:ℕ)*Z^τ
      ‖compensatedPhysicalProbe η (calibrationForSet S hmax) W0 W1
          (fun j=> canonicalSlotSupport (T j)) WC Yp (Z^(17/48:ℝ)) (Z^(5747/12000:ℝ)) Z/normer-
        HeckeSignal.signal (η.excludePrimes S hS.prime) (sourceCorrection η S) (-11/16) Z-
        finiteCentralCubeRows_half S hS hmax η
          (supportedNonfloorRows S hmax (rowBand (Z^(1/100:ℝ)) (Z^((13/16:ℝ)+ζ))) grid) T hT WC Yp
          W0 W1 (Z^(17/48:ℝ)) (Z^(5747/12000:ℝ)) Z e alpha height/normer‖≤
        C*Z^(HeckeZeroSupremum.beta-11/16-sigma) := by
  let : NeZero (∏P∈S,P) := ⟨fixedPrimeProduct_ne_zero S hS.prime⟩
  obtain ⟨n,hn,htransport⟩ := actual_normalized_probe_transport_saving_half M H hH K e δ a b B ζ saving τ ellMin nu
    he he' hδ hδ' hζ hζ' hτ ha hab hB hmin hnu hβ S hS hmax hfirst ell hell hellinj hellsum
    W hW hcompact hsupp hWB hne W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 hr0 hr1 hp0 hp1 hn0 hn1
    sigma hsigma hgeometric hprincipal hwindow hlarge
  obtain ⟨Cf,hCf,hfloor⟩ := actual_floor_rows_saving_half M H hH K n e eps a b B R dmin dmax rmin τ ε κ cost mesh
    (1/100) margin loss he he' heps ha hab hB hR hdmin hdmax hdRange hrmin hτ hε hκ hcost hmesh
    (by norm_num) hphasebudget hphasegap hmargin hheight hloss S hS hfirst hmax ell hellinj helllo hellhi
    W hsupp hW hWB hcompact hne hellsum W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 hr0 hr1 hp0 hp1 hn0 hn1
    nu hnu ζ sigma hζ.le (by linarith) hsigma hfloorbudget
  refine ⟨n,hn,?_⟩
  intro η
  obtain ⟨Ct,hCt,htransport⟩ := htransport η
  let C := Ct+Cf*(η.modulus.absNorm:ℝ)^(2*eps)
  have hC : 0< C := by dsimp [C];positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [htransport,hfloor η,eventually_ge_atTop (1:ℝ)] with Z ht hf hZ
  dsimp only at ht ⊢
  obtain ⟨hnorm,idx,grid,hlabels,hbins,hray,herror⟩ := ht
  refine ⟨hnorm,idx,grid,hlabels,hbins,hray,?_⟩
  let Yp : Fin K→ℝ := fun j=> Z^(ell j)
  let T : Fin K→Finset PrimeIdeal := fun j=> pool (RayQuotient.identityClass M H) S a b (Yp j)
  let hT := nonfloorTransportPoolOutside M H S K a b Yp
  let WC : Fin K→ℝ→ℂ := fun j y=>(W j y:ℂ)
  let rows := rowBand (Z^(1/100:ℝ)) (Z^((13/16:ℝ)+ζ))
  let floors := supportedFloorRows S hmax rows grid
  have hrows : ∀u∈floors,u.val≠1 ∧ Z^(1/100:ℝ)≤ rowNorm u ∧
      (calibrationForSet S hmax).residueMonoid u.val≠0 ∧ rowNorm u≤ Z^(dmax-margin) := by
    intro u hu
    rcases (mem_supportedFloorRows S hmax rows grid u).mp hu with ⟨hur,hcal,hg⟩
    have hm := mem_rowBand.mp hur
    exact ⟨hm.1,hm.2.1,hcal,hm.2.2.le.trans (Real.rpow_le_rpow_of_exponent_le hZ hcap)⟩
  have hnorms : ∀u∈floors,rowNorm u≤ Z^((13/16:ℝ)+ζ) := by
    intro u hu
    exact (mem_rowBand.mp ((mem_supportedFloorRows S hmax rows grid u).mp hu).1).2.2.le
  have hfloorbin : ∀u∈floors,detectorMaximum (sourceDetectorFamily S hS.prime η u (rayCubeFamily M H hH u))
      (3*(idx u+1:ℕ)*Z^τ)<51/100+2*e := by
    intro u hu
    have hg := ((mem_supportedFloorRows S hmax rows grid u).mp hu).2.2
    have hh := (hbins u).2.2.2.2.1
    simpa only [hg,Nat.cast_zero,mul_zero,add_zero] using hh
  have hb := (hf dmax hdRange le_rfl (13/16+ζ) (by linarith) le_rfl floors hrows hnorms idx
    (fun u hu=>(hlabels u).2.1) hfloorbin).2
  have hsplit := finiteCentralCubeRows_supported_split_half S hS hmax η rows T hT WC Yp W0 W1
    (Z^(17/48:ℝ)) (Z^(5747/12000:ℝ)) Z e grid (fun u=>(3*idx u+1:ℕ)*Z^τ)
  change _≤ Ct*Z^(HeckeZeroSupremum.beta-11/16-sigma) at herror
  rw [hsplit] at herror
  have hh := normalized_nonfloor_error _ _ _ _ _ _ _ herror hb
  apply hh.trans
  have hp : Z^(-3/16-sigma)≤ Z^(HeckeZeroSupremum.beta-11/16-sigma) :=
    Real.rpow_le_rpow_of_exponent_le hZ (by linarith)
  calc
    _ ≤ Ct*Z^(HeckeZeroSupremum.beta-11/16-sigma)+
      (Cf*(η.modulus.absNorm:ℝ)^(2*eps))*Z^(HeckeZeroSupremum.beta-11/16-sigma) := by gcongr
    _ = _ := by dsimp [C];ring

end SevenEighths.ProbeHighRowFamily

end

end OAI
