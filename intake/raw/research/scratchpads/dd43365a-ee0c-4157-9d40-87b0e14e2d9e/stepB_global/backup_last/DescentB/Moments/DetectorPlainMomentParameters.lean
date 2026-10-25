import OAI.NumberTheory.DirichletL.Moments.DetectorPlainMomentParameters
import OAI.Bridge.DescentB.Continuation
import OAI.Bridge.DescentB.Detector.CentralCubeNorm
import OAI.Bridge.DescentB.Detector.CentralExponent
import OAI.Bridge.DescentB.Detector.CentralMixedMargins
import OAI.Bridge.DescentB.Detector.CompensationActual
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
import OAI.Bridge.DescentB.Moments.DetectorEnergyInitialState
import OAI.Bridge.DescentB.Moments.DetectorPlainCapacity
import OAI.Bridge.DescentB.Moments.DetectorPlainExceptional
import OAI.Bridge.DescentB.Moments.DetectorPlainMarkedState
import OAI.Bridge.DescentB.Moments.DetectorPlainSlotProfile
import OAI.Bridge.DescentB.Moments.NaturalFixedRaySourceFixedIdeal
import OAI.Bridge.DescentB.Moments.NaturalFixedRaySourceFreeExceptional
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

/-! Boundary copy of `OAI.NumberTheory.DirichletL.Moments.DetectorPlainMomentParameters` at θ = 30001/48000 (generated by `scripts/gen_half.py`, config `descB_patches`). -/

namespace OAI

noncomputable section
open scoped Classical BigOperators SchwartzMap
open Filter

namespace SevenEighths.CenteredMomentDetectorPlainMomentParameters
open HeckeFamily HeckeDetectorRawFiber HeckeDetectorBatch ProbeHighRowFamily
open CenteredMomentDetectorDictionary
open CenteredMomentEnergyState CenteredMomentEnergyBands
open CenteredMomentDetectorEnergyInitialState CenteredMomentDetectorPlainMarkedState
open CenteredMomentDetectorPlainUnmarkedState CenteredMomentNaturalFixedRaySource
local notation "O" => HeckeFamily.O

variable {Δ:ℝ}

def delta_descB (D:Parameters.HighData_descB Δ):ℝ := D.t/4
def stageError_descB (D:Parameters.HighData_descB Δ):ℝ := D.t/4
def kappaPlain_descB (_D:Parameters.HighData_descB Δ):ℝ := 3/4+2*Δ

theorem fixed_parameters_descB (D:Parameters.HighData_descB Δ):
    0< delta_descB D ∧ delta_descB D≤1/4 ∧ 0< stageError_descB D ∧
    delta_descB D+stageError_descB D≤ D.t ∧ 3/4< kappaPlain_descB D ∧ 0< kappaPlain_descB D := by
  have hΔ:0<Δ:=by linarith [D.t_pos,D.t_delta]
  dsimp [delta_descB,stageError_descB,kappaPlain_descB]
  constructor
  · exact div_pos D.t_pos (by norm_num)
  constructor
  · linarith [D.t_small]
  constructor
  · exact div_pos D.t_pos (by norm_num)
  constructor
  · linarith [D.t_pos]
  constructor <;> linarith

lemma source_base_gt_one_descB (_D:Parameters.HighData_descB Δ)(Z d:ℝ)
    (hZ:1< Z)(hd:(1/200:ℝ)≤ d):1< Z^d :=
  Real.one_lt_rpow hZ (by linarith)

lemma witness_length_cap_descB (D:Parameters.HighData_descB Δ):
    1/2+75*D.ε≤(23/40:ℝ) := by linarith [D.epsilon_small]


variable {M:Ideal O}[NeZero M]{H:Subgroup (O⧸M)ˣ}{Label:Type*}
variable {U a tstar T heightAllowance:ℝ}{i:ℕ}

theorem actual_fiber_lengths_descB (D:Parameters.HighData_descB Δ)
    (F:Fiber M H Label (Fin D.N) U a D.ε tstar T heightAllowance i)(hU:1< U):
    0≤ F.m ∧ F.m≤1/2+75*D.ε ∧ F.m≤23/40 ∧
    1≤ U^F.m ∧ U^F.m≤ U ∧ length U (U^F.m)=F.m := by
  have hm:=F.lengths hU
  have hcap:=hm.2.2.1.trans (witness_length_cap_descB D)
  refine ⟨hm.2.2.2.2,hm.2.2.1,hcap,Real.one_le_rpow hU.le hm.2.2.2.2,?_,?_⟩
  · simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hU.le (show F.m≤1 by linarith)
  · exact plain_length_eq F hU


lemma width_bands_descB (D:Parameters.HighData_descB Δ)(m:ℝ)(hm:m≤23/40):
    1≤1+delta_descB D ∧ 1+delta_descB D≤2 ∧
    1≤ max 1 (2*m)+delta_descB D ∧ max 1 (2*m)+delta_descB D≤2 := by
  have hδ:0< delta_descB D:=(fixed_parameters_descB D).1
  have hd:delta_descB D≤1/4:=(fixed_parameters_descB D).2.1
  have hmax:max 1 (2*m)≤23/20:=max_le (by norm_num) (by linarith)
  have hlo:=le_max_left (1:ℝ) (2*m)
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith


theorem unmarked_state_admission_descB (D:Parameters.HighData_descB Δ)
    (F:Fiber M H Label (Fin D.N) U a D.ε tstar T heightAllowance i)
    (η:Character)(Q:Ideal O)(Φ:𝓢(ℝ,ℂ))(bΦ:ℝ)(hU:1< U)
    (hs:Function.support (Φ:ℝ→ℂ)⊆Set.Iic bΦ)(hp:∀x,0≤(Φ x).re)
    (hη:(η.modulus.absNorm:ℝ)≤ U^(delta_descB D)):
    let s:=state F η Q Φ bΦ (delta_descB D) hU.le (fixed_parameters_descB D).1.le hs hp hη;
    s.character=η ∧ s.fixedModulus=Q ∧ s.puncture=1 ∧
    s.radial.profile=Φ ∧ s.radial.scale=U ∧ s.radial.keep=initialKeep η Q ∧
    s.width=max 1 (2*F.m)+delta_descB D ∧ 1≤ s.width ∧ s.width≤2 ∧
    1≤ U^F.m ∧ U^F.m≤ U ∧ 2*length U (U^F.m)≤ s.width := by
  dsimp only
  have hf:=actual_fiber_lengths_descB D F hU
  have hw:=width_bands_descB D F.m hf.2.2.1
  have he:(state F η Q Φ bΦ (delta_descB D) hU.le (fixed_parameters_descB D).1.le hs hp hη).width=
      max 1 (2*F.m)+delta_descB D:=padded_width _ _
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,he,?_,?_,hf.2.2.2.1,hf.2.2.2.2.1,?_⟩
  · rw [he];exact hw.2.2.1
  · rw [he];exact hw.2.2.2
  · rw [he,hf.2.2.2.2.2]
    exact (le_max_right 1 (2*F.m)).trans (le_add_of_nonneg_right (fixed_parameters_descB D).1.le)

theorem source_label_fixed_allowance_descB (D:Parameters.HighData_descB Δ)
    (S:ProbeFinalAssembly.SourceData_descB D)(η:Character):
    ∀ᶠZ:ℝ in atTop,1< Z ∧
      ∀label:Sum Bool (RayQuotient.Characters S.modulus ⊤),∀d:ℝ,(1/200:ℝ)≤ d→
      ((sourceMomentBase S.modulus ⊤ le_top S.S S.exclusions.prime η label).modulus.absNorm:ℝ)
        ≤(Z^d)^(delta_descB D) :=
  source_label_modulus_eventually_descB S η (delta_descB D) (fixed_parameters_descB D).1

lemma final_exponent_budget_descB (D:Parameters.HighData_descB Δ)(base:ℝ):
    base+delta_descB D+stageError_descB D≤ base+D.t := by
  linarith [(fixed_parameters_descB D).2.2.2.1]

end SevenEighths.CenteredMomentDetectorPlainMomentParameters

end

end OAI
