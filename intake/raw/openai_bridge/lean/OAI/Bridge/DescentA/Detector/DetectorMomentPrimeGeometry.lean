import OAI.NumberTheory.DirichletL.Detector.DetectorMomentPrimeGeometry
import OAI.Bridge.DescentA.Continuation
import OAI.Bridge.DescentA.Detector.CentralCubeNorm
import OAI.Bridge.DescentA.Detector.CentralExponent
import OAI.Bridge.DescentA.Detector.CentralMixedMargins
import OAI.Bridge.DescentA.Detector.CompensationActual
import OAI.Bridge.DescentA.Detector.EulerRegion
import OAI.Bridge.DescentA.Detector.FinalAssemblyCountParameters
import OAI.Bridge.DescentA.Detector.FinalAssemblyData
import OAI.Bridge.DescentA.Detector.FinalAssemblySource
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
import OAI.Bridge.DescentA.PrimeRows.CentralCube
import OAI.Bridge.DescentA.PrimeRows.CentralError
import OAI.Bridge.DescentA.PrimeRows.CentralIntegral
import OAI.Bridge.DescentA.PrimeRows.CentralRectangle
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
import OAI.Bridge.DescentA.PrimeRows.CubeNormalizer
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
import OAI.Bridge.DescentA.PrimeRows.NonprincipalBoundary
import OAI.Bridge.DescentA.PrimeRows.NonprincipalContour
import OAI.Bridge.DescentA.PrimeRows.NonprincipalShift
import OAI.Bridge.DescentA.PrimeRows.PhysicalBound
import OAI.Bridge.DescentA.PrimeRows.PhysicalDyad
import OAI.Bridge.DescentA.PrimeRows.PhysicalLargeTail
import OAI.Bridge.DescentA.PrimeRows.PhysicalPartition
import OAI.Bridge.DescentA.PrimeRows.PhysicalSmallTail
import OAI.Bridge.DescentA.PrimeRows.Product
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

/-! Boundary copy of `OAI.NumberTheory.DirichletL.Detector.DetectorMomentPrimeGeometry` at θ = 18001/24000 (generated by `scripts/gen_half.py`, config `descA_patches`). -/

namespace OAI

noncomputable section

open scoped Classical BigOperators Topology
open Filter
namespace SevenEighths.ProbeHighRowFamily
open HeckeFamily HeckeInverseAmplification InverseInitialDetectorSource
open InverseInitialRawDictionary InverseInitialPhysicalSlots
open HeckeDetectorBatch HeckeDetectorRawFiber HeckeDetectorFiberPartition
local notation "O" => HeckeFamily.O




theorem sourceMoment_primeProfile_norm_descA {Δ : ℝ} {D : Parameters.HighData_descA Δ}
    (F : ProbeFinalAssembly.SourceData_descA D) (X : ℝ) (ζ : ℂ) (hz : ζ.re≤1)
    (P : Ideal O) : ‖primeProfile F.W X ζ P‖≤1 := by
  by_cases hw : F.W ((P.absNorm:ℝ)/X)=0
  · simp [primeProfile,hw]
  have hx := F.complex_support hw
  have hp : 0<(P.absNorm:ℝ)/X := lt_of_lt_of_le (by norm_num) hx.1
  have hnorm : ‖F.W ((P.absNorm:ℝ)/X)‖≤1 := by
    rw [F.complex_eq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (F.bounded _).1]
    exact (F.bounded _).2
  rw [primeProfile,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hp]
  have hr : ((P.absNorm:ℝ)/X)^((ζ-1).re)≤1 :=
    (Real.rpow_le_rpow_of_exponent_le hx.1
      (show (ζ-1).re≤0 by simp only [Complex.sub_re,Complex.one_re];linarith)).trans_eq
        (Real.rpow_zero _)
  simpa only [one_mul] using mul_le_mul hnorm hr (Real.rpow_nonneg hp.le _) (by norm_num : (0:ℝ)≤1)


section Live
variable (M : Ideal O) (H : Subgroup (O ⧸ M)ˣ)

theorem sourceMoment_live_disjoint_descA {Δ : ℝ} {D : Parameters.HighData_descA Δ}
    (F : ProbeFinalAssembly.SourceData_descA D) {ι : Type*} (ell : ι→ℝ)
    (U : ℝ) (hU : 0< U) (s t : ι)
    (hsep : 2*U^(ell s)<1*U^(ell t) ∨ 2*U^(ell t)<1*U^(ell s)) :
    Disjoint (livePrimes M H F.W 2 (U^(ell s))) (livePrimes M H F.W 2 (U^(ell t))) := by
  apply Finset.disjoint_left.mpr
  intro P hs ht
  have hs' := livePrime_data M H F.W 1 2 (U^(ell s))
    (Real.rpow_pos_of_pos hU _) F.complex_support P hs
  have ht' := livePrime_data M H F.W 1 2 (U^(ell t))
    (Real.rpow_pos_of_pos hU _) F.complex_support P ht
  rcases hsep with hsep|hsep <;> linarith [hs'.2.2.1,hs'.2.2.2,ht'.2.2.1,ht'.2.2.2]

theorem sourceMoment_live_denominator_descA {Δ : ℝ} {D : Parameters.HighData_descA Δ}
    (F : ProbeFinalAssembly.SourceData_descA D) {ι : Type*} [Fintype ι]
    (data : RowData) (U : ℝ) (ell : ι→ℝ) (hU : 0< U)
    (hlarge : ∀s,((baseCharacter data).modulus.absNorm:ℝ)<1*U^(ell s))
    (p : ι→Ideal O) (hp : p∈Fintype.piFinset (fun s=> livePrimes M H F.W 2 (U^(ell s)))) :
    ‖fixedBase data.η data.m data.f (∏s,p s)‖=1 := by
  rw [map_prod,norm_prod]
  apply Finset.prod_eq_one
  intro s _
  have hs := livePrime_data M H F.W 1 2 (U^(ell s))
    (Real.rpow_pos_of_pos hU _) F.complex_support (p s) (Fintype.mem_piFinset.mp hp s)
  exact sourceMoment_fixedBase_norm_one data (p s) hs.1 ((hlarge s).trans_le hs.2.2.1)

theorem sourceMoment_live_quotient_norm_descA {Δ : ℝ} {D : Parameters.HighData_descA Δ}
    (F : ProbeFinalAssembly.SourceData_descA D) {ι : Type*} [Fintype ι]
    (data : RowData) (U : ℝ) (ell : ι→ℝ) (ζ : ι→ℂ) (hU : 0< U)
    (hz : ∀s,(ζ s).re=17/50)
    (hlarge : ∀s,((baseCharacter data).modulus.absNorm:ℝ)<1*U^(ell s))
    (p : ι→Ideal O) (hp : p∈Fintype.piFinset (fun s=> livePrimes M H F.W 2 (U^(ell s)))) :
    ‖star (∏s,primeProfile F.W (U^(ell s)) (ζ s) (p s))/
      fixedBase data.η data.m data.f (∏s,p s)‖≤1 := by
  rw [norm_div,norm_star,sourceMoment_live_denominator_descA M H F data U ell hU hlarge p hp,
    div_one,norm_prod]
  exact Finset.prod_le_one₀ (fun s _=> norm_nonneg _)
    (fun s _=> sourceMoment_primeProfile_norm_descA F _ _ (by rw [hz s];norm_num) _)
end Live


section Source
variable (M : Ideal O) [NeZero M]
local instance descAInstDetectorMomentPrimeGeometry1 : Finite (O⧸M) := Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne M)
variable (H : Subgroup (O⧸M)ˣ) (hH : RayOrthogonality.globalUnits M≤ H)

theorem sourceMoment_fiber_prime_geometry_eventually_descA
    {Δ : ℝ} {D : Parameters.HighData_descA Δ} (F : ProbeFinalAssembly.SourceData_descA D)
    (η : Character) (εg : ℝ) (hεg : 0<εg) :
    ∀ᶠ Z : ℝ in atTop,1≤ Z ∧ ∀d : ℝ,1/200≤ d→
      ∀(a ε tstar T allowance : ℝ)(i : ℕ)
      (B : Batch M H (Sum Bool (RayQuotient.Characters M H)) (Fin D.N)
        (Z^d) a ε tstar T allowance i),
      B.data=sourceMomentData M H hH F.S F.exclusions.prime η→
      B.profile=(fun _ x=>(F.w x:ℂ))→B.upper=(fun _=>2)→
      B.widths=(fun s=> D.ell s/d)→(∀s,(B.external s).re=17/50)→
      ∀bin j J K,∀hne : (B.fiberRows bin j J K).Nonempty,
      let f:=B.fiber bin j J K hne
      (∀s t,s≠t→Disjoint
        (livePrimes M H (f.profile s) (f.upper s) ((Z^d)^(f.widths s)))
        (livePrimes M H (f.profile t) (f.upper t) ((Z^d)^(f.widths t)))) ∧
      ∀selected : Finset (Fin D.N),
        (∀s:selected,1≤2*(Z^d)^(f.widths s)) ∧
        (∏s:selected,2*(Z^d)^(f.widths s))≤
          (Z^d)^((∑s:selected,f.widths s)+εg) ∧
        ∀p : selected→Ideal O,
        p∈Fintype.piFinset (fun s:selected=>
          livePrimes M H (f.profile s) (f.upper s) ((Z^d)^(f.widths s)))→
        Function.Injective p ∧ CanonicalQuadraticSieve.Admissible (∏s:selected,p s) ∧
        (∀s:selected,((p s).absNorm:ℝ)≤2*(Z^d)^(f.widths s)) ∧
        ‖fixedBase f.rowData.η f.rowData.m f.rowData.f (∏s:selected,p s)‖=1 ∧
        ‖star (∏s:selected,primeProfile (f.profile s) ((Z^d)^(f.widths s)) (f.external s) (p s))/
          fixedBase f.rowData.η f.rowData.m f.rowData.f (∏s:selected,p s)‖≤1 := by
  filter_upwards [sourceMoment_separation_eventually D.ell D.slots_injective,
    sourceMoment_capacity_eventually D.ell (fun s=>(D.slots_bounds s).1.le) εg hεg,
    sourceMoment_fiber_large_eventually M H hH F.S F.exclusions.prime η
      D.ell (fun s=>(D.slots_bounds s).1)] with Z hsep hcap hlarge
  refine ⟨hsep.1,?_⟩
  intro d hd a ε tstar T allowance i B hdata hprofile0 hupper hwidths hz bin j J K hne
  have hprofile : B.profile=(fun _=>(F.W:ℝ→ℂ)) := by
    rw [hprofile0]
    funext s x
    exact (F.complex_eq x).symm
  have hd0 : 0< d := by linarith
  have hu : 0< Z^d := Real.rpow_pos_of_pos (zero_lt_one.trans_le hsep.1) _
  have hs := hsep.2 d hd0
  have hc := hcap.2 d hd
  have hl := hlarge.2 d hd0 a ε tstar T allowance i B hdata hwidths bin j J K hne
  dsimp only
  change (∀s t,s≠t→Disjoint
      (livePrimes M H (B.profile s) (B.upper s) ((Z^d)^(B.widths s)))
      (livePrimes M H (B.profile t) (B.upper t) ((Z^d)^(B.widths t)))) ∧ _
  refine ⟨?_,?_⟩
  · intro s t hst
    rw [hprofile,hupper,hwidths]
    exact sourceMoment_live_disjoint_descA M H F (fun s=> D.ell s/d) (Z^d) hu s t (hs s t hst)
  · intro selected
    change (∀s:selected,1≤2*(Z^d)^(B.widths s)) ∧
      (∏s:selected,2*(Z^d)^(B.widths s))≤(Z^d)^((∑s:selected,B.widths s)+εg) ∧ _
    refine ⟨?_,?_,?_⟩
    · rw [hwidths]
      exact fun s=> hc.1 s
    · rw [hwidths]
      exact hc.2 selected
    · intro p hp
      have hp' : p∈Fintype.piFinset (fun s:selected=> livePrimes M H F.W 2 ((Z^d)^(D.ell s/d))) := by
        change p∈Fintype.piFinset (fun s:selected=> livePrimes M H (B.profile s) (B.upper s) ((Z^d)^(B.widths s))) at hp
        simpa only [hprofile,hupper,hwidths] using hp
      have hl' : ∀s:selected,((baseCharacter (B.data j)).modulus.absNorm:ℝ)<1*(Z^d)^(D.ell s/d) := by
        intro s
        have hh:=hl s
        change ((baseCharacter (B.data j)).modulus.absNorm:ℝ)<1*(Z^d)^(B.widths s) at hh
        simpa only [hwidths] using hh
      have hs' : ∀s t:selected,s≠t→2*(Z^d)^(D.ell s/d)<1*(Z^d)^(D.ell t/d) ∨
          2*(Z^d)^(D.ell t/d)<1*(Z^d)^(D.ell s/d) := by
        intro s t hst
        exact hs s t (fun he=> hst (Subtype.ext he))
      refine ⟨?_,?_,?_,?_,?_⟩
      · exact live_tuple_injective M H (fun _=> F.W) (fun _=>1) (fun _=>2)
          (fun s:selected=> D.ell s/d) (Z^d) hu (fun _=> F.complex_support) hs' p (by simpa only [Fintype.mem_piFinset] using hp')
      · exact live_tuple_admissible M H (B.data j) (fun _=> F.W) (fun _=>1) (fun _=>2)
          (fun s:selected=> D.ell s/d) (Z^d) hu (fun _=> F.complex_support) hl' hs' p (by simpa only [Fintype.mem_piFinset] using hp')
      · intro s
        change ((p s).absNorm:ℝ)≤2*(Z^d)^(B.widths s)
        rw [hwidths]
        exact (livePrime_data M H F.W 1 2 ((Z^d)^(D.ell s/d))
          (Real.rpow_pos_of_pos hu _) F.complex_support (p s) (Fintype.mem_piFinset.mp (by simpa only [Fintype.mem_piFinset] using hp') s)).2.2.2
      · exact sourceMoment_live_denominator_descA M H F (B.data j) (Z^d)
          (fun s:selected=> D.ell s/d) hu hl' p (by simpa only [Fintype.mem_piFinset] using hp')
      · change ‖star (∏s:selected,primeProfile (B.profile s) ((Z^d)^(B.widths s)) (B.external s) (p s))/
          fixedBase (B.data j).η (B.data j).m (B.data j).f (∏s:selected,p s)‖≤1
        rw [hprofile,hwidths]
        exact sourceMoment_live_quotient_norm_descA M H F (B.data j) (Z^d)
          (fun s:selected=> D.ell s/d) (fun s:selected=> B.external s) hu (fun s=> hz s) hl' p (by simpa only [Fintype.mem_piFinset] using hp')

end Source
end SevenEighths.ProbeHighRowFamily

end

end OAI
