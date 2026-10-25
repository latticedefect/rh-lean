import OAI.NumberTheory.DirichletL.Moments.DetectorPlainMomentParameters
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
import OAI.Bridge.DescentA.Moments.DetectorEnergyInitialState
import OAI.Bridge.DescentA.Moments.DetectorPlainCapacity
import OAI.Bridge.DescentA.Moments.DetectorPlainExceptional
import OAI.Bridge.DescentA.Moments.DetectorPlainMarkedState
import OAI.Bridge.DescentA.Moments.DetectorPlainSlotProfile
import OAI.Bridge.DescentA.Moments.NaturalFixedRaySourceFixedIdeal
import OAI.Bridge.DescentA.Moments.NaturalFixedRaySourceFreeExceptional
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

/-! Boundary copy of `OAI.NumberTheory.DirichletL.Moments.DetectorPlainMomentParameters` at θ = 18001/24000 (generated by `scripts/gen_half.py`, config `descA_patches`). -/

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

def delta_descA (D:Parameters.HighData_descA Δ):ℝ := D.t/4
def stageError_descA (D:Parameters.HighData_descA Δ):ℝ := D.t/4
def kappaPlain_descA (_D:Parameters.HighData_descA Δ):ℝ := 3/4+2*Δ

theorem fixed_parameters_descA (D:Parameters.HighData_descA Δ):
    0< delta_descA D ∧ delta_descA D≤1/4 ∧ 0< stageError_descA D ∧
    delta_descA D+stageError_descA D≤ D.t ∧ 3/4< kappaPlain_descA D ∧ 0< kappaPlain_descA D := by
  have hΔ:0<Δ:=by linarith [D.t_pos,D.t_delta]
  dsimp [delta_descA,stageError_descA,kappaPlain_descA]
  constructor
  · exact div_pos D.t_pos (by norm_num)
  constructor
  · linarith [D.t_small]
  constructor
  · exact div_pos D.t_pos (by norm_num)
  constructor
  · linarith [D.t_pos]
  constructor <;> linarith

lemma source_base_gt_one_descA (_D:Parameters.HighData_descA Δ)(Z d:ℝ)
    (hZ:1< Z)(hd:(1/200:ℝ)≤ d):1< Z^d :=
  Real.one_lt_rpow hZ (by linarith)

lemma witness_length_cap_descA (D:Parameters.HighData_descA Δ):
    1/2+75*D.ε≤(23/40:ℝ) := by linarith [D.epsilon_small]


variable {M:Ideal O}[NeZero M]{H:Subgroup (O⧸M)ˣ}{Label:Type*}
variable {U a tstar T heightAllowance:ℝ}{i:ℕ}

theorem actual_fiber_lengths_descA (D:Parameters.HighData_descA Δ)
    (F:Fiber M H Label (Fin D.N) U a D.ε tstar T heightAllowance i)(hU:1< U):
    0≤ F.m ∧ F.m≤1/2+75*D.ε ∧ F.m≤23/40 ∧
    1≤ U^F.m ∧ U^F.m≤ U ∧ length U (U^F.m)=F.m := by
  have hm:=F.lengths hU
  have hcap:=hm.2.2.1.trans (witness_length_cap_descA D)
  refine ⟨hm.2.2.2.2,hm.2.2.1,hcap,Real.one_le_rpow hU.le hm.2.2.2.2,?_,?_⟩
  · simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hU.le (show F.m≤1 by linarith)
  · exact plain_length_eq F hU


lemma width_bands_descA (D:Parameters.HighData_descA Δ)(m:ℝ)(hm:m≤23/40):
    1≤1+delta_descA D ∧ 1+delta_descA D≤2 ∧
    1≤ max 1 (2*m)+delta_descA D ∧ max 1 (2*m)+delta_descA D≤2 := by
  have hδ:0< delta_descA D:=(fixed_parameters_descA D).1
  have hd:delta_descA D≤1/4:=(fixed_parameters_descA D).2.1
  have hmax:max 1 (2*m)≤23/20:=max_le (by norm_num) (by linarith)
  have hlo:=le_max_left (1:ℝ) (2*m)
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith


theorem unmarked_state_admission_descA (D:Parameters.HighData_descA Δ)
    (F:Fiber M H Label (Fin D.N) U a D.ε tstar T heightAllowance i)
    (η:Character)(Q:Ideal O)(Φ:𝓢(ℝ,ℂ))(bΦ:ℝ)(hU:1< U)
    (hs:Function.support (Φ:ℝ→ℂ)⊆Set.Iic bΦ)(hp:∀x,0≤(Φ x).re)
    (hη:(η.modulus.absNorm:ℝ)≤ U^(delta_descA D)):
    let s:=state F η Q Φ bΦ (delta_descA D) hU.le (fixed_parameters_descA D).1.le hs hp hη;
    s.character=η ∧ s.fixedModulus=Q ∧ s.puncture=1 ∧
    s.radial.profile=Φ ∧ s.radial.scale=U ∧ s.radial.keep=initialKeep η Q ∧
    s.width=max 1 (2*F.m)+delta_descA D ∧ 1≤ s.width ∧ s.width≤2 ∧
    1≤ U^F.m ∧ U^F.m≤ U ∧ 2*length U (U^F.m)≤ s.width := by
  dsimp only
  have hf:=actual_fiber_lengths_descA D F hU
  have hw:=width_bands_descA D F.m hf.2.2.1
  have he:(state F η Q Φ bΦ (delta_descA D) hU.le (fixed_parameters_descA D).1.le hs hp hη).width=
      max 1 (2*F.m)+delta_descA D:=padded_width _ _
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,he,?_,?_,hf.2.2.2.1,hf.2.2.2.2.1,?_⟩
  · rw [he];exact hw.2.2.1
  · rw [he];exact hw.2.2.2
  · rw [he,hf.2.2.2.2.2]
    exact (le_max_right 1 (2*F.m)).trans (le_add_of_nonneg_right (fixed_parameters_descA D).1.le)

theorem source_label_fixed_allowance_descA (D:Parameters.HighData_descA Δ)
    (S:ProbeFinalAssembly.SourceData_descA D)(η:Character):
    ∀ᶠZ:ℝ in atTop,1< Z ∧
      ∀label:Sum Bool (RayQuotient.Characters S.modulus ⊤),∀d:ℝ,(1/200:ℝ)≤ d→
      ((sourceMomentBase S.modulus ⊤ le_top S.S S.exclusions.prime η label).modulus.absNorm:ℝ)
        ≤(Z^d)^(delta_descA D) :=
  source_label_modulus_eventually_descA S η (delta_descA D) (fixed_parameters_descA D).1

lemma final_exponent_budget_descA (D:Parameters.HighData_descA Δ)(base:ℝ):
    base+delta_descA D+stageError_descA D≤ base+D.t := by
  linarith [(fixed_parameters_descA D).2.2.2.1]

end SevenEighths.CenteredMomentDetectorPlainMomentParameters

end

end OAI
