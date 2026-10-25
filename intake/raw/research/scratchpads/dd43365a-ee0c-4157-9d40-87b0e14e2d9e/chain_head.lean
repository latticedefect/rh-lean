import OAI.Bridge.LowPhotonTime
import OAI.NumberTheory.DirichletL.Detector.FinalAssemblyData

/-!
# OpenAI's low chain with the photon split woven in (2026-10-23)

OpenAI's low side ends at `SourceData.probe_low`: `F.probe η = O(Z^{8999/48000 + loss})`. The `8999/48000` is
`17/96 + b/12`. The `b/12` is the `P^{1/6}` in `lowGramFactor`, which comes from the exceptional Gram block. This file is
OpenAI's chain from `compensation_tuple_actual_gram` up to `SourceData.probe_low`. The proofs are OpenAI's (generated
from the trunk files named at each theorem). Two things change:

* the base: `lowSeparatedIntegral_actual_gram` is replaced by `LowPhotonTime.lowSeparatedIntegral_photon` (the photon
  split after the time integral), and `lowGramFactor` by `photonGramFactor = √((Q/Y)(1 + P²/Y)Y^δ)`, which has no
  `P^{1/6}`;
* the exponent: `8999/48000 → 8500/48000 = 17/96`.

**`probe_low_photon`**: `F.probe η = O(Z^{8500/48000 + loss})`, OpenAI's low clause improved by `b/12`. Its only open
input is `LowPhotonTime.photon_time_split` (named sorry). In the contract this is the low bound at
`θ = 11/16 + 8500/48000 = 41500/48000`.
-/

namespace OAI

noncomputable section
open scoped Classical ContDiff SchwartzMap BigOperators
open MeasureTheory Filter Asymptotics

namespace Bridge.LowPhotonChain
open SevenEighths SevenEighths.ProbePhysical SevenEighths.ProbeFinalAssembly
open CanonicalQuadraticSieve CompletedGauss RayFourExpansion
open ProbeRaySlots PrincipalSignalComparison PrincipalMellinResidues ProbePrincipalResidueActual
open HeckeFamily ProbeHighRowFamily Parameters
open Bridge.LowPhotonTime
local notation "O" => ActualEisensteinCubic.O
local notation "Id" => Ideal O

/-! ## The photon Gram factor: OpenAI's `lowGramFactor` without `P^{1/6}` -/

def photonGramFactor (C : CalibrationData) (X Y δ : ℝ) : ℝ :=
  Real.sqrt ((lowPhysicalScale C X Y / Y) * (1 + (Y ^ 2 / lowPhysicalScale C X Y) ^ 2 / Y) * Y ^ δ)

lemma photon_gram_scale_bound (q X Y L δ : ℝ)
    (hq : 0<q) (hX : 0<X) (hY : 0<Y) (hL : 1≤L) (hδ : 0≤δ)
    (hP : q*X≤Y) (htail : L*Y≤q^2*X^2) :
    (q*(X/L)*(Y/L)/(Y/L))*
      (1+((Y/L)^2/(q*(X/L)*(Y/L)))^2/(Y/L))*(Y/L)^δ ≤
      3*(q*X/L)*Y^δ := by
  have hl : 0<L := lt_of_lt_of_le zero_lt_one hL
  have ht : (Y/(q*X))^2/(Y/L)≤1 := by
    have he : (Y/(q*X))^2/(Y/L)=L*Y/(q^2*X^2) := by field_simp
    rw [he]
    exact (div_le_one (by positivity)).mpr htail
  have hys : (Y/L)^δ≤Y^δ := Real.rpow_le_rpow (by positivity) ((div_le_self hY.le hL)) hδ
  rw [compensated_gram_ratio q X Y L hq hX hY hl]
  have he : q*(X/L)*(Y/L)/(Y/L)=q*X/L := by field_simp
  rw [he]
  calc
    _≤(q*X/L)*3*Y^δ :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hys (by positivity) (by positivity)
    _=_ := by ring

lemma photon_source_gram_scale (q Z L δ : ℝ) (hq : 1≤q) (hZ : 1≤Z)
    (hL : 1≤L) (hql : q≤Z^(499/4000:ℝ)) (hLl : L≤Z^(11/48:ℝ)) (hδ : 0≤δ) :
    (q*(Z^(17/48:ℝ)/L)*(Z^(5747/12000:ℝ)/L)/(Z^(5747/12000:ℝ)/L))*
      (1+((Z^(5747/12000:ℝ)/L)^2/(q*(Z^(17/48:ℝ)/L)*(Z^(5747/12000:ℝ)/L)))^2/(Z^(5747/12000:ℝ)/L))*
      (Z^(5747/12000:ℝ)/L)^δ ≤
        (3*q/L)*Z^(8500/24000+(5747/12000)*δ:ℝ) := by
  have hz : 0<Z := lt_of_lt_of_le zero_lt_one hZ
  have hq0 : 0<q := lt_of_lt_of_le zero_lt_one hq
  obtain ⟨_,hqp,ht⟩ := source_compensated_scale_admissible q Z L hq hZ hL hql hLl
  have hb := photon_gram_scale_bound q (Z^(17/48:ℝ)) (Z^(5747/12000:ℝ)) L δ hq0
    (by positivity) (by positivity) hL hδ hqp ht
  apply hb.trans (le_of_eq _)
  have hp : Z^(17/48:ℝ)*(Z^(5747/12000:ℝ))^δ=Z^(8500/24000+(5747/12000)*δ:ℝ) := by
    rw [←Real.rpow_mul hz.le,←Real.rpow_add hz]
    congr 1
    ring
  rw [←hp]
  ring

lemma photonGramFactor_source_bound (C : CalibrationData) (Z L δ : ℝ) (hZ : 1≤Z)
    (hL : 1≤L) (hql : elementNorm C.generator≤Z^(499/4000:ℝ))
    (hLl : L≤Z^(11/48:ℝ)) (hδ : 0≤δ) :
    photonGramFactor C (Z^(17/48:ℝ)/L) (Z^(5747/12000:ℝ)/L) δ≤
      Real.sqrt (3*elementNorm C.generator/L)*Z^(8500/48000+(5747/24000)*δ:ℝ) := by
  have hz : 0<Z := lt_of_lt_of_le zero_lt_one hZ
  apply (Real.sqrt_le_sqrt (photon_source_gram_scale _ Z L δ (calibration_elementNorm_ge_one C) hZ hL hql hLl
    hδ)).trans_eq
  rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (Z^(8500/24000+(5747/12000)*δ:ℝ)),
    ←Real.rpow_mul hz.le]
  congr 2
  ring

/-! ## The compensated tuple through the photon (OpenAI's `compensation_tuple_actual_gram`, `LowTupleGram`) -/

theorem compensation_tuple_photon (δ : ℝ) (hδ : 0<δ) (hδ1 : δ<1)
    (W0 W1 : ℝ→ℂ) (a0 b0 a1 b1 M : ℝ) (ha0 : 0<a0) (ha1 : 0<a1)
    (hab1 : a1<b1) (hM : 0≤M)
    (hW0 : Function.support W0⊆Set.Icc a0 b0) (hW1 : Function.support W1⊆Set.Icc a1 b1)
    (hW0s : ContDiff ℝ ∞ W0) (hW1s : ContDiff ℝ ∞ W1) (hWM : ∀x,‖W1 x‖≤M) :
    ∀(S : Finset Id)(hS : ∀p∈S,p.IsMaximal),fixedBadPrimes⊆S→
    ∃C : ℝ,0<C ∧ ∀(K : ℕ)(η : HeckeFamily.Character)(slots : Fin K→Finset O)
      (hslots : ∀i x,x∈slots i→x≠0)(J : Finset (Fin K))(W : Fin K→ℝ→ℂ)(P : Fin K→ℝ)
      (X Y T t : ℝ)(hX : 0<X)(hY : 0<Y)(_hT : 0<T),
      (∀a : LowUnselectedTuple slots J,1≤Y/elementNorm (∏i : J,(a i).val))→
      (∀a : LowUnselectedTuple slots J,
        1≤(Y/elementNorm (∏i : J,(a i).val))^2/
          lowPhysicalScale (calibrationForSet S hS) (X/elementNorm (∏i : J,(a i).val))
            (Y/elementNorm (∏i : J,(a i).val)))→
      ‖∑p : (∀i,↥(slots i)),compensationSubsetWeight η W P (fun i=>(p i).val) J*
        compensationRowTest η (calibrationForSet S hS) W0 W1 (fun i=>(p i).val) J X Y T t*
          selectedSlotFactor W P (fun i=>(p i).val) J t‖≤
      C*∑a : LowUnselectedTuple slots J,
        ‖lowUnselectedWeight slots J W P a‖*
        ((Real.sqrt (lowPhysicalScale (calibrationForSet S hS)
          (X/elementNorm (∏i : J,(a i).val)) (Y/elementNorm (∏i : J,(a i).val))))⁻¹/(2*Real.pi))*
        photonGramFactor (calibrationForSet S hS)
          (X/elementNorm (∏i : J,(a i).val)) (Y/elementNorm (∏i : J,(a i).val)) δ*
        lowInverseMass (calibrationForSet S hS) (a0*a1) (max 1 (b0*b1))
          (mul_pos ha0 ha1) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
          (X/elementNorm (∏i : J,(a i).val)) (Y/elementNorm (∏i : J,(a i).val))
          (div_pos hX (lowUnselectedProduct_norm_pos slots hslots J a))
          (div_pos hY (lowUnselectedProduct_norm_pos slots hslots J a))
          (lowSelectedInverseRow Finset.univ (lowSelectedWeight η slots J W P t)
            η S hS (lowSelectedIdeal slots J) T t) := by
  have hW1c : HasCompactSupport W1 := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hW1
  intro S hS hbad
  obtain ⟨C,hC,hgram⟩ := lowSeparatedIntegral_photon δ hδ hδ1 a1 b1 M ha1 hab1 hM
    W1 hW1c hW1 hW1s hWM (a0*a1) (max 1 (b0*b1)) (mul_pos ha0 ha1)
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) W0 a0 b0 ha0 hW0 hW0s S hS hbad
  refine ⟨C,hC,?_⟩
  intro K η slots hslots J W P X Y T t hX hY hT hYs hPs
  rw [compensation_tuple_low_polynomial η S hS hbad W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 hW0s
    slots hslots J W P X Y T t hX hY hT]
  apply (norm_sum_le _ _).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  have hL := lowUnselectedProduct_norm_pos slots hslots J a
  have hh := hgram (X/elementNorm (∏i : J,(a i).val)) (Y/elementNorm (∏i : J,(a i).val))
    (div_pos hX hL) (hYs a)
    (lowSelectedInverseRow Finset.univ (lowSelectedWeight η slots J W P t)
      η S hS (lowSelectedIdeal slots J) T t) ⟨K, η, slots, J, W, P, T, t, rfl⟩ (hPs a)
  rw [norm_mul,norm_mul,low_mellin_normalizer_norm _ (lowPhysicalScale_pos _ _ _ (div_pos hX hL) (div_pos hY hL))]
  calc
    _≤‖lowUnselectedWeight slots J W P a‖*
      ((Real.sqrt (lowPhysicalScale (calibrationForSet S hS)
        (X/elementNorm (∏i : J,(a i).val)) (Y/elementNorm (∏i : J,(a i).val))))⁻¹/(2*Real.pi))*
      (C*photonGramFactor (calibrationForSet S hS)
        (X/elementNorm (∏i : J,(a i).val)) (Y/elementNorm (∏i : J,(a i).val)) δ*
      lowInverseMass (calibrationForSet S hS) (a0*a1) (max 1 (b0*b1))
        (mul_pos ha0 ha1) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
        (X/elementNorm (∏i : J,(a i).val)) (Y/elementNorm (∏i : J,(a i).val))
        (div_pos hX hL) (div_pos hY hL) _) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _=_ := by ring

/-! ## OpenAI's low chain, generated from the trunk with the photon factor and `8500/48000` -/

