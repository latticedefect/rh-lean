import OAI.NumberTheory.DirichletL.PrimeRows.CubeFloorGlobal
import OAI.Bridge.DescentB.Continuation
import OAI.Bridge.DescentB.Detector.CentralCubeNorm
import OAI.Bridge.DescentB.Detector.CentralPrimeSum
import OAI.Bridge.DescentB.Detector.CompensationActual
import OAI.Bridge.DescentB.Detector.EulerRegion
import OAI.Bridge.DescentB.Detector.FiniteProductBounds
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
import OAI.Bridge.DescentB.Detector.MarkedProduct
import OAI.Bridge.DescentB.Detector.PrincipalResidueActual
import OAI.Bridge.DescentB.Detector.RayPoolGood
import OAI.Bridge.DescentB.Detector.SourceExclusions
import OAI.Bridge.DescentB.Detector.SpectralCompensation
import OAI.Bridge.DescentB.Detector.TuplePrincipal
import OAI.Bridge.DescentB.Hecke.DetectorRowCountCrossing
import OAI.Bridge.DescentB.Hecke.Signal
import OAI.Bridge.DescentB.Hecke.SignalBounds
import OAI.Bridge.DescentB.Hecke.SignalShift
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
import OAI.Bridge.DescentB.PrimeRows.CentralCosts
import OAI.Bridge.DescentB.PrimeRows.CentralCube
import OAI.Bridge.DescentB.PrimeRows.CentralError
import OAI.Bridge.DescentB.PrimeRows.CentralIntegral
import OAI.Bridge.DescentB.PrimeRows.CentralProduct
import OAI.Bridge.DescentB.PrimeRows.CentralRectangle
import OAI.Bridge.DescentB.PrimeRows.CentralTargetCost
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
import OAI.Bridge.DescentB.PrimeRows.CubeFixedPrimes
import OAI.Bridge.DescentB.PrimeRows.CubeFloorArithmetic
import OAI.Bridge.DescentB.PrimeRows.CubePrimeBound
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
import OAI.Bridge.DescentB.PrimeRows.NonprincipalBoundary
import OAI.Bridge.DescentB.PrimeRows.NonprincipalContour
import OAI.Bridge.DescentB.PrimeRows.NonprincipalShift
import OAI.Bridge.DescentB.PrimeRows.PhysicalBound
import OAI.Bridge.DescentB.PrimeRows.PhysicalDyad
import OAI.Bridge.DescentB.PrimeRows.PhysicalLargeTail
import OAI.Bridge.DescentB.PrimeRows.PhysicalPartition
import OAI.Bridge.DescentB.PrimeRows.PhysicalSmallTail
import OAI.Bridge.DescentB.PrimeRows.Product
import OAI.Bridge.DescentB.PrimeRows.RestoreCorrection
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

/-! Boundary copy of `OAI.NumberTheory.DirichletL.PrimeRows.CubeFloorGlobal` at θ = 30001/48000 (generated by `scripts/gen_half.py`, config `descB_patches`). -/

namespace OAI

noncomputable section
open scoped Classical BigOperators Topology ContDiff
open Filter Set
namespace SevenEighths.ProbeHighRowFamily
open HeckeFamily HeckeInverseAmplification ProbePhysical ProbeMellinBoundary
open ProbeRaySlots HeckeDetectorPhysicalSelection
local notation "O" => HeckeFamily.O
variable (M : Ideal O) [NeZero M]
local instance descBInstCubeFloorGlobal1 : Finite (O ⧸ M) := Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne M)
variable (H : Subgroup (O ⧸ M)ˣ) (hH : RayOrthogonality.globalUnits M≤ H)

omit [NeZero M] in
private theorem globalFloorPoolOutside (S : Finset (Ideal O)) (N : ℕ) (c b : ℝ) (Y : Fin N→ℝ) :
    ∀j P,P∈pool (RayQuotient.identityClass M H) S c b (Y j) → P.val∉S :=
  fun j P hP=>(mem_pool _ S c b (Y j) P).mp hP |>.2.2.2

theorem actual_global_floor_cube_arithmetic_descB (N n : ℕ) (e eps c b A R dmin dmax rmin τ ε κ cost mesh δ margin loss : ℝ)
    (he : 0< e) (he1 : e<1/1000) (heps : 0< eps) (hc : 0< c) (hcb : c≤ b) (hA : 0≤ A)
    (hR : 0≤ R) (hdmin : 0< dmin) (hdmax : 0≤ dmax) (hdRange : dmin≤ dmax) (hrmin : 0< rmin)
    (hτ : 0<τ) (hε : 0<ε) (hκ : 0<κ) (hcost : 0≤ cost) (hmesh : 0< mesh) (hδ : 0<δ)
    (hbudget : 8*e*R+κ≤ε) (hgap : ε< rmin*mesh) (hmargin : 0< margin)
    (hheight : 2*τ< dmin*cost) (hloss : τ*(2+4*eps)< loss)
    (S : Finset (Ideal O)) (hS : SourceExclusions_descB S) (hfirst : FirstTail (4*e) S)
    (hmax : ∀P∈S,P.IsMaximal)
    (ell : Fin N→ℝ) (hell : Function.Injective ell)
    (hello : ∀j,dmax*rmin≤ ell j) (hellhi : ∀j,ell j≤ dmin*R)
    (W : Fin N→ℝ→ℂ)
    (hWs : ∀j,Function.support (W j)⊆Ioo c b) (hW : ∀j,ContDiff ℝ ∞ (W j)) (hWB : ∀j t,‖W j t‖≤ A)
    (hellsum : ∑j,ell j=1/6) :
    ∃C : ℝ,0< C ∧ ∀η : Character,∀ᶠ Z : ℝ in atTop,
      ∀d : ℝ,dmin≤ d → d≤ dmax → ∀(v : ℝ),0≤ v → ∀rows : Finset FreeRow,
      (∀u∈rows,u.val≠1 ∧ Z^δ≤ rowNorm u ∧
        (calibrationForSet S hmax).residueMonoid u.val≠0 ∧ rowNorm u≤ Z^(d-margin)) →
      (∀u∈rows,rowNorm u≤ Z^v) →
      ∀i : ℕ,i≤ n →
      (∀u∈rows,detectorMaximum (sourceDetectorFamily S hS.prime η u (rayCubeFamily M H hH u))
        (3*(i+1:ℕ)*Z^τ)<51/100+2*e) →
      let Y : Fin N→ℝ := fun j=> Z^(ell j)
      let T : Fin N→Finset ProbePhysical.PrimeIdeal := fun j=> pool (RayQuotient.identityClass M H) S c b (Y j)
      ∀t : HeightSpace,((|t.1.1|≤(3*i+1:ℕ)*Z^τ ∧ |t.2|≤(3*i+1:ℕ)*Z^τ) ∧ |t.1.2|≤(3*i+1:ℕ)*Z^τ) →
      ‖cubeArithmeticSum_descB S hS hmax η rows T (globalFloorPoolOutside M H S N c b Y) W Y (51/100) e t‖≤
        C*(η.modulus.absNorm:ℝ)^(2*eps)*
          Z^(v*(67/100+12*e+eps*(N+8))+loss-1/40+mesh/6) := by
  obtain ⟨C,hC,hbound⟩ := actual_floor_cube_arithmetic_descB M H hH N n e eps c b A R dmin dmax rmin τ ε κ cost mesh δ margin loss
    he he1 heps hc hcb hA hR hdmin hdmax hdRange hrmin hτ hε hκ hcost hmesh hδ hbudget hgap hmargin hheight hloss
    S hS hfirst hmax ell hell hello hellhi W hWs hW hWB hellsum
  let θ : ℝ := 67/100+12*e+eps*(N+8)
  have hθ : 0<θ := by dsimp [θ];positivity
  obtain ⟨Cg,hCg,hgeom⟩ := bounded_dyadic_power_sum θ hθ
  refine ⟨C*Cg,mul_pos hC hCg,?_⟩
  intro η
  filter_upwards [hbound η,eventually_gt_atTop (1:ℝ)] with Z hb hZ
  intro d hd hd' v hv rows hrows hnorm i hi hbin
  dsimp only
  intro t ht
  have hZp : 0< Z := zero_lt_one.trans hZ
  let Y : Fin N→ℝ := fun j=> Z^(ell j)
  let T : Fin N→Finset ProbePhysical.PrimeIdeal := fun j=> pool (RayQuotient.identityClass M H) S c b (Y j)
  let Rn : ℕ→Finset FreeRow := fun k=> rows∩dyadicRows 1 k
  let term : FreeRow→ℂ := fun u=> frequencyWeight ((17/50:ℂ)+t.1.2*Complex.I) ⟨u.val,u.property.1⟩*
    ∑P:(∀j,T j),calibratedTupleValue_descB S hS hmax η u (fun j=>(P j).val)
      (fun j=> globalFloorPoolOutside M H S N c b Y j _ (P j).property) W Y
      (((51/100+16*e:ℝ):ℂ)+t.1.1*Complex.I) (((1-51/100-6*e:ℝ):ℂ)+t.2*Complex.I)
      ((17/50:ℂ)+t.1.2*Complex.I)
  let D : ℝ := C*(η.modulus.absNorm:ℝ)^(2*eps)*Z^(loss-1/40+mesh/6)
  have hD : 0≤ D := by dsimp [D];positivity
  have hdyad (k : ℕ) : ‖∑u∈Rn k,term u‖≤ D*((2:ℝ)^k)^θ := by
    let vk := Real.logb Z ((2:ℝ)^k)
    have hvk : 0≤ vk := Real.logb_nonneg hZ (one_le_pow₀ (by norm_num))
    have heq : Z^vk=(2:ℝ)^k := Real.rpow_logb hZp hZ.ne' (by positivity)
    have hsub : Rn k⊆rows := Finset.inter_subset_left
    have hn : ∀u∈Rn k,Z^vk≤ rowNorm u ∧ rowNorm u≤2*Z^vk := by
      intro u hu
      have h := (mem_dyadicRows.mp (Finset.mem_inter.mp hu).2).2
      simpa only [heq,one_mul] using And.intro h.1 h.2.le
    have hh := hb d hd hd' vk hvk (Rn k) (fun u hu=> hrows u (hsub hu)) hn i hi
      (fun u hu=> hbin u (hsub hu)) t ht
    change ‖∑u∈Rn k,term u‖≤_ at hh
    apply hh.trans_eq
    have hp : Z^(vk*θ+loss-1/40+mesh/6)=Z^(loss-1/40+mesh/6)*((2:ℝ)^k)^θ := by
      rw [show vk*θ+loss-1/40+mesh/6=(loss-1/40+mesh/6)+vk*θ by ring,Real.rpow_add hZp,
        Real.rpow_mul hZp.le,heq]
    change C*(η.modulus.absNorm:ℝ)^(2*eps)*Z^(vk*θ+loss-1/40+mesh/6)=_
    rw [hp]
    dsimp [D]
    ring
  have hpart := retained_dyadic_sum rows (Z^v) (fun u hu=>⟨(hrows u hu).1,hnorm u hu⟩) term
  change ‖∑u∈rows,term u‖≤_
  rw [hpart]
  calc
    _ ≤ ∑k∈smallDyadicIndices (Z^v),‖∑u∈Rn k,term u‖ := norm_sum_le _ _
    _ ≤ ∑k∈smallDyadicIndices (Z^v),D*((2:ℝ)^k)^θ := Finset.sum_le_sum (fun k _=> hdyad k)
    _ = D*∑k∈smallDyadicIndices (Z^v),((2:ℝ)^k)^θ := (Finset.mul_sum _ _ _).symm
    _ ≤ D*(Cg*(Z^v)^θ) := mul_le_mul_of_nonneg_left
      (hgeom (Z^v) (by positivity) (smallDyadicIndices (Z^v)) (fun k hk=> mem_smallDyadicIndices.mp hk)) hD
    _ = _ := by
      have hp : Z^(loss-1/40+mesh/6)*(Z^v)^θ=Z^(v*θ+loss-1/40+mesh/6) := by
        rw [←Real.rpow_mul hZp.le,←Real.rpow_add hZp]
        congr 1
        ring
      dsimp [D]
      calc
        _ = (C*Cg)*(η.modulus.absNorm:ℝ)^(2*eps)*(Z^(loss-1/40+mesh/6)*(Z^v)^θ) := by ring
        _ = _ := by rw [hp]

end SevenEighths.ProbeHighRowFamily

end

end OAI
