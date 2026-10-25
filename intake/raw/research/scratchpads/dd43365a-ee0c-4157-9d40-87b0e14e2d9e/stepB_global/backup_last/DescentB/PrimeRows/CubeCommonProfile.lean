import OAI.NumberTheory.DirichletL.PrimeRows.CubeCommonProfile
import OAI.Bridge.DescentB.Continuation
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
import OAI.Bridge.DescentB.Detector.SourceExclusions
import OAI.Bridge.DescentB.Detector.SpectralCompensation
import OAI.Bridge.DescentB.Detector.TuplePrincipal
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
import OAI.Bridge.DescentB.PrimeRows.CubeErrorSaving
import OAI.Bridge.DescentB.PrimeRows.CubeFiniteError
import OAI.Bridge.DescentB.PrimeRows.CubeFiniteIntegral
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

/-! Boundary copy of `OAI.NumberTheory.DirichletL.PrimeRows.CubeCommonProfile` at θ = 30001/48000 (generated by `scripts/gen_half.py`, config `descB_patches`). -/

namespace OAI

noncomputable section
open scoped Classical BigOperators
open MeasureTheory Set
namespace SevenEighths.ProbeHighRowFamily
open HeckeFamily HeckeInverseAmplification ProbePhysical ProbeMellinBoundary
local notation "O" => HeckeFamily.O

def cubeArithmeticSum_descB {K : ℕ} (S : Finset (Ideal O)) (hS : SourceExclusions_descB S)
    (hmax : ∀P∈S,P.IsMaximal) (η : Character) (R : Finset FreeRow)
    (T : Fin K→Finset ProbePhysical.PrimeIdeal) (hT : ∀i P,P∈T i→P.val∉S)
    (W : Fin K→ℝ→ℂ) (Yp : Fin K→ℝ) (a e : ℝ) (t : HeightSpace) : ℂ :=
  ∑u∈R,frequencyWeight ((17/50:ℂ)+t.1.2*Complex.I) ⟨u.val,u.property.1⟩*
    ∑P:(∀i,T i),calibratedTupleValue_descB S hS hmax η u (fun i=>(P i).val)
      (fun i=> hT i _ (P i).property) W Yp
      (((a+16*e:ℝ):ℂ)+t.1.1*Complex.I) (((1-a-6*e:ℝ):ℂ)+t.2*Complex.I)
      ((17/50:ℂ)+t.1.2*Complex.I)

theorem cube_sum_eq_common_profile_descB {K : ℕ}
    (S : Finset (Ideal O)) (hS : SourceExclusions_descB S) (hmax : ∀P∈S,P.IsMaximal)
    (η : Character) (R : Finset FreeRow) (T : Fin K→Finset ProbePhysical.PrimeIdeal)
    (hT : ∀i P,P∈T i→P.val∉S) (W : Fin K→ℝ→ℂ) (Yp : Fin K→ℝ)
    (W0 W1 : SchwartzMap ℝ ℂ) (X Y Z a e H : ℝ) (t : HeightSpace) :
    (∑u∈R,∑P:(∀i,T i),cubeWeightedRow_descB S hS hmax (fun i=>(P i).val)
      (fun i=> hT i _ (P i).property) η u W Yp W0 W1 X Y Z a e H t)=
    {v : HeightSpace | (|v.1.1|≤ H ∧ |v.2|≤ H) ∧ |v.1.2|≤ H}.indicator
      (fun v=> sourceMellinWeight W0 W1 X Y Z
        (((a+16*e:ℝ):ℂ)+v.1.1*Complex.I) (((1-a-6*e:ℝ):ℂ)+v.2*Complex.I)
        ((17/50:ℂ)+v.1.2*Complex.I)*cubeArithmeticSum_descB S hS hmax η R T hT W Yp a e v) t := by
  by_cases ht : (|t.1.1|≤ H ∧ |t.2|≤ H) ∧ |t.1.2|≤ H
  · simp [cubeWeightedRow_descB,ht,weightedRowOnLines_descB,cubeArithmeticSum_descB,
      Finset.mul_sum,mul_assoc]
  · simp [cubeWeightedRow_descB,ht]

theorem cube_common_profile_integral_descB {K : ℕ} {ι : Type*} [Fintype ι]
    (e a B H : ℝ) (i : ℕ) (he : 0< e) (he' : e<1/1000)
    (ha : (51/100:ℝ)≤ a) (ha1 : a≤1) (hB : 2< B) (hH : H≤(3*i+2:ℕ)*B)
    (S : Finset (Ideal O)) (hS : SourceExclusions_descB S) (hmax : ∀P∈S,P.IsMaximal)
    (hfirst : FirstTail (4*e) S) (η : Character) (R : Finset FreeRow) (hR : ∀u∈R,u.val≠1)
    (T : Fin K→Finset ProbePhysical.PrimeIdeal) (hT : ∀j P,P∈T j→P.val∉S) (ψ : FreeRow→ι→Character)
    (hbin : ∀u∈R,detectorMaximum (sourceDetectorFamily S hS.prime η u (ψ u)) (3*(i+1:ℕ)*B)< a+2*e)
    (W : Fin K→ℝ→ℂ) (Yp : Fin K→ℝ) (W0 W1 : SchwartzMap ℝ ℂ)
    (a0 b0 a1 b1 : ℝ) (ha0 : 0< a0) (ha1' : 0< a1)
    (hW0 : Function.support W0⊆Icc a0 b0) (hW1 : Function.support W1⊆Icc a1 b1)
    (X Y Z : ℝ) (hX : 0< X) (hY : 0< Y) (hZ : 0< Z) :
    let F := {t : HeightSpace | (|t.1.1|≤ H ∧ |t.2|≤ H) ∧ |t.1.2|≤ H}.indicator
      (fun t=> sourceMellinWeight W0 W1 X Y Z
        (((a+16*e:ℝ):ℂ)+t.1.1*Complex.I) (((1-a-6*e:ℝ):ℂ)+t.2*Complex.I)
        ((17/50:ℂ)+t.1.2*Complex.I)*cubeArithmeticSum_descB S hS hmax η R T hT W Yp a e t)
    Integrable F heightMeasure ∧
      finiteCentralCubeRows_descB S hS hmax η R T hT W Yp W0 W1 X Y Z e (fun _=> a) (fun _=> H)=
        ((1/(2*Real.pi):ℝ):ℂ)^3*(∫t,F t ∂heightMeasure) := by
  have hh := finiteCentralCubeRows_eq_integral_descB e he he' S hS hmax hfirst η R hR T hT
    (fun _=> a) (fun _=> B) (fun _=> H) (fun _=> i) ψ
    (fun u hu=>⟨ha,ha1,hB,hH,hbin u hu⟩) W Yp W0 W1 a0 b0 a1 b1 ha0 ha1' hW0 hW1 X Y Z hX hY hZ
  dsimp only at hh ⊢
  simpa only [cube_sum_eq_common_profile_descB] using hh

end SevenEighths.ProbeHighRowFamily

end

end OAI
