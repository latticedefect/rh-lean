import OAI.NumberTheory.DirichletL.Detector.DetectorInverseRawField
import OAI.Bridge.HalfChain.Continuation
import OAI.Bridge.HalfChain.Detector.CentralCubeNorm
import OAI.Bridge.HalfChain.Detector.CentralExponent
import OAI.Bridge.HalfChain.Detector.CentralMixedMargins
import OAI.Bridge.HalfChain.Detector.CompensationActual
import OAI.Bridge.HalfChain.Detector.EulerRegion
import OAI.Bridge.HalfChain.Detector.FinalAssemblyCountParameters
import OAI.Bridge.HalfChain.Detector.FiniteProductBounds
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
import OAI.Bridge.HalfChain.Detector.PrincipalResidueActual
import OAI.Bridge.HalfChain.Detector.RayPoolGood
import OAI.Bridge.HalfChain.Detector.SourceExclusions
import OAI.Bridge.HalfChain.Detector.SpectralCompensation
import OAI.Bridge.HalfChain.Detector.TuplePrincipal
import OAI.Bridge.HalfChain.Hecke.DetectorCountFromMoments
import OAI.Bridge.HalfChain.Hecke.DetectorFixedAmplitudeCount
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

/-! Boundary copy of `OAI.NumberTheory.DirichletL.Detector.DetectorInverseRawField` at θ = 1/2 (generated by `scripts/gen_half.py`, config `half_patches`). -/

namespace OAI

noncomputable section

open scoped Classical BigOperators
namespace SevenEighths.ProbeDetectorInverseRawField
open HeckeFamily HeckeDyadic HeckeInverseAmplification InverseMoment
open HeckeDetectorRawFiber HeckeDetectorBatch HeckeDetectorCoefficientTransfer
open HeckeDetectorInverseFiberCount DetectorDictionaryInverseClippedUniform
open ProbeHighRowFamily ProbeFinalAssembly

private theorem raw_mono (data:RowData)(W:ℝ→ℂ)(c κ A B:ℝ)
    (hAB:A≤ B)(h:RawMoment data W c κ A):RawMoment data W c κ B:=by
  intro H D hH hD hcap rows hrows
  apply (h H D hH hD hcap rows hrows).trans
  gcongr


variable (M:Ideal O)[NeZero M]
local instance halfInstDetectorInverseRawField1 :Finite (O⧸M):=Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne M)
variable (H:Subgroup (O⧸M)ˣ)(hH:RayOrthogonality.globalUnits M≤ H)
local instance halfInstDetectorInverseRawField2 :Fintype (Sum Bool (RayQuotient.Characters M H)):=Fintype.ofFinite _

theorem source_batch_inverse_raw_half
    (S:Finset (Ideal O))(hS:∀P∈S,Prime P)(εm:ℝ)(counts:CountParameters_half M H εm):
    ∃J:ℕ,∀η:Character,∃C:ℝ,0< C ∧
    ∀{Slot:Type*}{U a ε tstar T allowance:ℝ}{i:ℕ},0< U→
    ∀(B:Batch M H (Sum Bool (RayQuotient.Characters M H)) Slot U a ε tstar T allowance i),
      B.data=sourceMomentData M H hH S hS η→
    ∀bin label left right,∀hne:(B.fiberRows bin label left right).Nonempty,
    ∀height:ℝ,0≤ height→∀n:ℕ,n≤2→∀s∈Set.Icc (0:ℝ) 1,∀t∈Set.Icc (-height) height,
      let F:=B.fiber bin label left right hne;
      let W:=twistProfile (logTest (orientedProfile F.reverse F.inverseProfile) n) s t;
      RawMoment F.rowData W (if 2*a-1≤5/6 then counts.cB else counts.cH)
        (if 2*a-1≤5/6 then counts.kB else counts.kH) (C*(1+height)^J) ∧
      RawMoment F.rowData (scaleProfile W) (if 2*a-1≤5/6 then counts.cB else counts.cH)
        (if 2*a-1≤5/6 then counts.kB else counts.kH) (C*(1+height)^J):=by
  obtain ⟨JB,hB⟩:=fixed_raw_profiles counts.cB counts.kB counts.cB_pos counts.kB_pos
  obtain ⟨JH,hHraw⟩:=fixed_raw_profiles counts.cH counts.kH counts.cH_pos counts.kH_pos
  refine ⟨JB+JH,?_⟩
  intro η
  let data:=sourceMomentData M H hH S hS η
  choose CB hCB hb using (fun label=> hB (data label))
  choose CH hCH hh using (fun label=> hHraw (data label))
  let C:ℝ:=1+(∑label,CB label)+(∑label,CH label)
  have hsumB:0≤∑label,CB label:=Finset.sum_nonneg (fun j _=>(hCB j).le)
  have hsumH:0≤∑label,CH label:=Finset.sum_nonneg (fun j _=>(hCH j).le)
  have hC:0< C:=by dsimp [C];linarith
  have hCBound (label):CB label≤ C:=by
    have he:=Finset.single_le_sum (fun j (_:j∈Finset.univ)=>(hCB j).le) (Finset.mem_univ label)
    dsimp [C];linarith
  have hCHound (label):CH label≤ C:=by
    have he:=Finset.single_le_sum (fun j (_:j∈Finset.univ)=>(hCH j).le) (Finset.mem_univ label)
    dsimp [C];linarith
  refine ⟨C,hC,?_⟩
  intro Slot U a ε tstar T allowance i hU B hdata bin label left right hne height hheight n hn s hs t ht F W
  have hd:F.rowData=data label:=by
    change B.data label=data label
    rw [hdata]
  have hbase:1≤1+height:=by linarith
  by_cases hbranch:2*a-1≤5/6
  · simp only [hbranch,ite_true]
    have hpair:=hb label F.reverse n hn U hU tstar F.r s hs height t hheight ht
    have hconstant:CB label*(1+height)^JB≤ C*(1+height)^(JB+JH):=
      mul_le_mul (hCBound label) (pow_le_pow_right₀ hbase (Nat.le_add_right _ _))
        (by positivity) hC.le
    rw [hd]
    exact ⟨raw_mono _ _ _ _ _ _ hconstant hpair.1,raw_mono _ _ _ _ _ _ hconstant hpair.2⟩
  · simp only [hbranch,ite_false]
    have hpair:=hh label F.reverse n hn U hU tstar F.r s hs height t hheight ht
    have hconstant:CH label*(1+height)^JH≤ C*(1+height)^(JB+JH):=
      mul_le_mul (hCHound label) (pow_le_pow_right₀ hbase (Nat.le_add_left _ _))
        (by positivity) hC.le
    rw [hd]
    exact ⟨raw_mono _ _ _ _ _ _ hconstant hpair.1,raw_mono _ _ _ _ _ _ hconstant hpair.2⟩

end SevenEighths.ProbeDetectorInverseRawField

end

end OAI
