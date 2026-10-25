import OAI.NumberTheory.DirichletL.PrimeRows.NonfloorExponent
import OAI.Bridge.DescentB.Continuation
import OAI.Bridge.DescentB.Detector.CentralCubeNorm
import OAI.Bridge.DescentB.Detector.CentralExponent
import OAI.Bridge.DescentB.Detector.CentralMixedMargins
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
import OAI.Bridge.DescentB.Hecke.DetectorCountFromMoments
import OAI.Bridge.DescentB.Hecke.DetectorFixedAmplitudeCount
import OAI.Bridge.DescentB.Hecke.DetectorRowCountCrossing
import OAI.Bridge.DescentB.Hecke.DetectorRowCountOptimization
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
import OAI.Bridge.DescentB.PrimeRows.CubeCommonProfile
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

/-! Boundary copy of `OAI.NumberTheory.DirichletL.PrimeRows.NonfloorExponent` at θ = 30001/48000 (generated by `scripts/gen_half.py`, config `descB_patches`). -/

namespace OAI

noncomputable section
namespace SevenEighths.ProbeHighRowFamily

lemma adaptive_mixed_saving_descB (N : ℕ) (a q Δ ε εm slotMesh ν ζ μ v d e eps loss mesh overhead saving : ℝ)
    (ha : 1/2< a) (ha' : a≤1) (hq : 0≤ q) (hq' : q≤(2*a-1)/2)
    (hΔ : 0≤Δ) (hΔ' : Δ≤6001/48000) (hε : 0≤ε) (hεm : 0≤εm)
    (hslot : 0≤ slotMesh) (hν : 0≤ν)
    (hcount : 159*ε+εm+slotMesh+7*ν≤1/32)
    (hζ : 0≤ζ) (hζ' : ζ≤3/16) (hv : v≤13/16+ζ)
    (hμ : 0≤μ) (hdv : d-v≤μ) (he : 0≤ e) (heps : 0≤ eps)
    (hbudget : (13/16)*(159*ε+εm+slotMesh+7*ν)+2*ζ+(3/2)*μ+
      (26*e+(N+8)*eps+loss+mesh/6)+overhead+saving≤1/40000) :
    mixedSourceExponent a v d (adaptiveRowExponent (2*a-1) q Δ ε εm slotMesh ν) q+
      ProbeCentralExponent.realLoss N v e eps loss mesh+overhead≤-2999/48000+Δ-saving := by
  have hδ : 0<2*a-1 := by linarith
  have hx : 0≤ q/(2*a-1) := div_nonneg hq hδ.le
  have hx' : q/(2*a-1)≤1/2 := (div_le_iff₀ hδ).mpr (by linarith)
  have hl : 0≤159*ε+εm+slotMesh+7*ν := by positivity
  have haeq : (1+(2*a-1))/2=a := by ring
  have hqeq : (2*a-1)*(q/(2*a-1))=q := mul_div_cancel₀ q hδ.ne'
  have hr := ProbeCentralExponent.realLoss_bound N v e eps loss mesh (by linarith) he heps
  by_cases hd : 2*a-1≤5/6
  · have hb := balanced_mixed_saving_descB (2*a-1) (q/(2*a-1)) Δ (159*ε+εm+slotMesh+7*ν)
      ζ μ v d (ProbeCentralExponent.realLoss N v e eps loss mesh+overhead) saving
      hδ.le hd hx hx' hΔ hΔ' hl hcount hζ hv hμ hdv (by linarith)
    rw [haeq,hqeq] at hb
    simpa only [adaptiveRowExponent,ite_eq_left hd,add_assoc] using hb
  · have hhl : 0≤78*ε+εm := by positivity
    have hh := high_mixed_margin_descB (2*a-1) q Δ (78*ε+εm) ζ μ v d
      (le_of_lt (lt_of_not_ge hd)) (by linarith) hq' hhl (by linarith)
      hζ hv hμ hdv
    rw [haeq] at hh
    simp only [adaptiveRowExponent,ite_eq_right hd]
    simp only [add_assoc] at hh ⊢
    linarith


end SevenEighths.ProbeHighRowFamily

end

end OAI
