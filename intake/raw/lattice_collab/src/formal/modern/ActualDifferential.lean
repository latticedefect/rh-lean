import BranchIncidence
import IncidenceDerivative
import TangentRank

namespace DesertOctavian.V167
open V133

private theorem incidenceAction_zero (F : VecR →ₗ[ℝ] VecR) (x : VecR) :
    incidenceAction F 0 x = 0 := by
  change fieldBilinear 0 (F x) = 0
  rw [map_zero]
  rfl

private theorem incidenceFactorDefect_zero_multiplier (F : VecR →ₗ[ℝ] VecR)
    (u x : VecR) : incidenceFactorDefect F 0 u x = 0 := by
  rw [incidenceFactorDefect, incidenceAction_zero, incidenceAction_zero]
  have hz : star (0 : VecR) x = 0 := by
    change starBilinear 0 x = 0
    rw [map_zero]
    rfl
  rw [hz, sub_self]

/-- The detector is fixed by the outer and labels before any pair is chosen. -/
noncomputable def actualIncidenceResidual (b : VecR) (e d k : Bool) :
    V164.PairR → IncidenceSpace :=
  incidenceResidual b (V160.inverseOuterGalois b e d k) (actualAdmissionDetector b e d k)

noncomputable def actualIncidenceDerivative (b : VecR) (e d k : Bool)
    (p : V164.PairR) : V164.PairR →L[ℝ] IncidenceSpace :=
  incidenceDerivative b (V160.inverseOuterGalois b e d k) (actualAdmissionDetector b e d k) p

theorem actual_incidence_hasStrictFDerivAt (b : VecR) (e d k : Bool)
    (p : V164.PairR) :
    HasStrictFDerivAt (actualIncidenceResidual b e d k)
      (actualIncidenceDerivative b e d k p) p :=
  incidence_hasStrictFDerivAt b _ _ p

/-- Every point of the exact branch satisfies these finite original-pair equations. -/
theorem actual_incidence_zero_on_branch (b : VecR) (hb : b ≠ 0) (e d k : Bool)
    (p : V164.PairR) (hp : p ∈ V164.branchEnvelope b e d k) :
    actualIncidenceResidual b e d k p = 0 :=
  branch_incidenceResidual_zero b hb e d k p hp

/-- Universal differential-kernel bound at every exact branch point, without
regular-stratum assumptions or a change of the original pair coordinates. -/
theorem actual_incidence_kernel_finrank_le_four (b : VecR) (hb : b ≠ 0)
    (e d k : Bool)
    (houter : ¬ ∀ x : VecR,
      fieldNormPoly (V151.normalizedOuterLinear b x) = fieldNormPoly x)
    (p : V164.PairR) (hp : p ∈ V164.branchEnvelope b e d k) :
    Module.finrank ℝ (LinearMap.ker (actualIncidenceDerivative b e d k p).toLinearMap) ≤ 4 := by
  let F := V160.inverseOuterGalois b e d k
  let R := actualAdmissionDetector b e d k
  let K := V160.admissionSubmodule F
  let a := V164.forcedMultiplier b p
  let T := LinearMap.ker (actualIncidenceDerivative b e d k p).toLinearMap
  let A := (multiplierVariationLinear b p).toLinearMap
  let L : VecR →ₗ[ℝ] VecR :=
    ((fieldBilinear a).comp (F.toContinuousLinearMap.comp octConjLinear)).toLinearMap
  have hzero (h : V164.PairR) (hh : h ∈ T) : incidenceVariation b F R p h = 0 := by
    have hz := LinearMap.mem_ker.mp hh
    change incidenceDerivative b F R p h = 0 at hz
    rw [incidenceDerivative_apply] at hz
    exact hz
  apply linearized_pair_finrank_le_four K T a p.1 p.2 A L
    (branch_multiplier_mem b hb e d k p hp)
    (branch_multiplier_norm b e d k p hp) hp.1
    (V166.actual_admission_finrank_le_four b hb e d k houter)
  · intro h hh
    have hz := congrArg Prod.fst (hzero h hh)
    change R (multiplierVariation b p h) = 0 at hz
    apply (actualAdmissionDetector_eq_zero_iff b e d k _).mp
    exact hz
  · intro h hh
    have hz := congrArg (fun z : IncidenceSpace => z.2.1) (hzero h hh)
    change 2 * weightedInner a (multiplierVariation b p h) = 0 at hz
    change weightedInner a (multiplierVariation b p h) = 0
    linarith
  · intro h hh
    have hz := congrArg (fun z : IncidenceSpace => z.2.2.1) (hzero h hh)
    change 2 * weightedInner p.1 h.1 = 0 at hz
    linarith
  · intro h hh hA
    have hda : multiplierVariation b p h = 0 := hA
    apply branch_zero_variation_plane b hb e d k houter p hp h.1
    intro r
    have hz := congrFun (congrArg (fun z : IncidenceSpace => z.2.2.2.2) (hzero h hh)) r
    change incidenceFactorDefect F (multiplierVariation b p h) p.1 (coordinateBasis r) +
      incidenceFactorDefect F a h.1 (coordinateBasis r) = 0 at hz
    simpa only [hda, incidenceFactorDefect_zero_multiplier, zero_add] using hz
  · intro h hh hA
    have hda : multiplierVariation b p h = 0 := hA
    have hz := congrArg (fun z : IncidenceSpace => z.2.2.2.1) (hzero h hh)
    change h.2 - incidenceAction F (multiplierVariation b p h) (octConj p.1) -
      incidenceAction F a (octConj h.1) = 0 at hz
    rw [hda, incidenceAction_zero, sub_zero] at hz
    exact sub_eq_zero.mp hz

/-- In the original sixteen-dimensional pair space, at least twelve independent
linearized constraints are present at every actual branch point. -/
theorem actual_incidence_range_finrank_ge_twelve (b : VecR) (hb : b ≠ 0)
    (e d k : Bool)
    (houter : ¬ ∀ x : VecR,
      fieldNormPoly (V151.normalizedOuterLinear b x) = fieldNormPoly x)
    (p : V164.PairR) (hp : p ∈ V164.branchEnvelope b e d k) :
    12 ≤ Module.finrank ℝ (LinearMap.range
      (actualIncidenceDerivative b e d k p).toLinearMap) := by
  have hdim := LinearMap.finrank_range_add_finrank_ker
    (actualIncidenceDerivative b e d k p).toLinearMap
  have hk := actual_incidence_kernel_finrank_le_four b hb e d k houter p hp
  have hpair : Module.finrank ℝ V164.PairR = 16 := by
    simp [V164.PairR, VecR, Module.finrank_prod]
  rw [hpair] at hdim
  omega

end DesertOctavian.V167
