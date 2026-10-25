import OAI.NumberTheory.DirichletL.Detector.FinalAssemblyData
import OAI.Bridge.PhotonHigh.Continuation
import OAI.Bridge.PhotonHigh.Detector.CentralDyadicWeight
import OAI.Bridge.PhotonHigh.Detector.CentralExponent
import OAI.Bridge.PhotonHigh.Detector.CentralMixedMargins
import OAI.Bridge.PhotonHigh.Detector.EulerRegion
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
import OAI.Bridge.PhotonHigh.PrimeRows.CubeNormalizer
import OAI.Bridge.PhotonHigh.PrimeRows.DyadBound
import OAI.Bridge.PhotonHigh.PrimeRows.DyadIntegral
import OAI.Bridge.PhotonHigh.PrimeRows.FixedIntegral
import OAI.Bridge.PhotonHigh.PrimeRows.GeometricTail
import OAI.Bridge.PhotonHigh.PrimeRows.LargeDyad
import OAI.Bridge.PhotonHigh.PrimeRows.LargeSaving
import OAI.Bridge.PhotonHigh.PrimeRows.LargeTail
import OAI.Bridge.PhotonHigh.PrimeRows.NonprincipalShift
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

/-! Photon-geometry copy of `OAI.NumberTheory.DirichletL.Detector.FinalAssemblyData` (generated by `scripts/gen_photon_high.py`; see `Bridge/PhotonGeometry.lean`). -/

namespace OAI

noncomputable section
open scoped Classical BigOperators ContDiff
open Filter
namespace SevenEighths.ProbeFinalAssembly
open HeckeFamily ProbePhysical ProbeHighRowFamily Parameters
local notation "O" => HeckeFamily.O

structure SourceData_photon {Δ : ℝ} (D : HighData_photon Δ) where
  S : Finset (Ideal O)
  exclusions : SourceExclusions S
  maximal : ∀P∈S,P.IsMaximal
  first : FirstTail (4*D.e) S
  w : ℝ→ℝ
  W : SchwartzMap ℝ ℂ
  smooth : ContDiff ℝ ∞ w
  compact : HasCompactSupport w
  support : Function.support w⊆Set.Ioo 1 2
  positive_support : tsupport w⊆Set.Ioi 0
  bounded : ∀x,0≤w x ∧ w x≤1
  nonzero : w≠0
  complex_eq : ∀x,W x=(w x:ℂ)
  complex_nonzero : W≠0
  complex_support : Function.support W⊆Set.Icc 1 2
  real : ∀x,(W x).im=0
  nonnegative : ∀x,0≤(W x).re

theorem exists_source_data_photon {Δ : ℝ} (D : HighData_photon Δ) : Nonempty (SourceData_photon D) := by
  obtain ⟨S,_,hS,hfirst,hmax⟩ := exists_fixed_source D.e D.e_pos ∅ (by simp)
  obtain ⟨w,W,hw,hc,hs,hp,hb,hn,he,hWn,hWs,hr,hWpos⟩ := exists_fixed_probe_window
  exact ⟨⟨S,hS,hmax,hfirst,w,W,hw,hc,hs,hp,hb,hn,he,hWn,hWs,hr,hWpos⟩⟩

def SourceData_photon.modulus {Δ : ℝ} {D : HighData_photon Δ} (F : SourceData_photon D) : Ideal O := ∏P∈F.S,P

instance {Δ : ℝ} {D : HighData_photon Δ} (F : SourceData_photon D) : NeZero F.modulus :=
  ⟨fixedPrimeProduct_ne_zero F.S F.exclusions.prime⟩

instance {Δ : ℝ} {D : HighData_photon Δ} (F : SourceData_photon D) : Finite (O ⧸ F.modulus) :=
  Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne F.modulus)

theorem source_count_parameters_photon {Δ : ℝ} {D : HighData_photon Δ} (F : SourceData_photon D) :
    Nonempty (CountParameters F.modulus ⊤ D.t) := by
  exact exists_count_parameters F.modulus ⊤ le_top F.S F.w F.smooth F.compact
    F.positive_support (fun x=>(F.bounded x).1) F.nonzero 1 2 1 (by norm_num) (by norm_num)
    (by norm_num) F.support (fun x=>(F.bounded x).2) D.t D.t_pos

def SourceData_photon.probe {Δ : ℝ} {D : HighData_photon Δ} (F : SourceData_photon D) (η : Character) : ℝ→ℂ :=
  letI : NeZero (∏P∈F.S,P) := ⟨fixedPrimeProduct_ne_zero F.S F.exclusions.prime⟩
  normalizedProbe_photon F.modulus ⊤ F.S F.maximal D.ell 1 2 (fun _=>F.w) F.W F.W η


end SevenEighths.ProbeFinalAssembly

end

end OAI
