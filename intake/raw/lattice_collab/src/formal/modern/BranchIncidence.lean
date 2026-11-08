import IncidenceCore
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace DesertOctavian.V167
open V133

/-- A fixed finite-dimensional detector for an arbitrary real subspace. -/
noncomputable def submoduleDetector (K : Submodule ℝ VecR) : VecR →ₗ[ℝ] VecR :=
  (Classical.choose K.exists_isCompl).subtype.comp
    (Submodule.linearProjOfIsCompl (Classical.choose K.exists_isCompl) K
      (Classical.choose_spec K.exists_isCompl).symm)

theorem submoduleDetector_eq_zero_iff (K : Submodule ℝ VecR) (x : VecR) :
    submoduleDetector K x = 0 ↔ x ∈ K := by
  let L := Classical.choose K.exists_isCompl
  let h : IsCompl L K := (Classical.choose_spec K.exists_isCompl).symm
  change ((Submodule.linearProjOfIsCompl L K h x : L) : VecR) = 0 ↔ x ∈ K
  constructor
  · intro hz
    apply (Submodule.linearProjOfIsCompl_apply_eq_zero_iff h).mp
    exact Subtype.ext hz
  · intro hx
    have hz := (Submodule.linearProjOfIsCompl_apply_eq_zero_iff h).mpr hx
    exact congrArg Subtype.val hz

noncomputable def actualAdmissionDetector (b : VecR) (e d k : Bool) : VecR →ₗ[ℝ] VecR :=
  submoduleDetector (V160.admissionSubmodule (V160.inverseOuterGalois b e d k))

theorem actualAdmissionDetector_eq_zero_iff (b : VecR) (e d k : Bool) (a : VecR) :
    actualAdmissionDetector b e d k a = 0 ↔
      a ∈ V160.admissionSubmodule (V160.inverseOuterGalois b e d k) :=
  submoduleDetector_eq_zero_iff _ a

/-- Removing the outer from the exact branch equation recovers the literal pair. -/
theorem branch_incidence_action (b : VecR) (hb : b ≠ 0) (e d k : Bool)
    (p : V164.PairR) (hp : p ∈ V164.branchEnvelope b e d k) (x : VecR) :
    incidenceAction (V160.inverseOuterGalois b e d k) (V164.forcedMultiplier b p) x =
      star p.2 (star p.1 x) := by
  have h := (V164.linear_basis_iff (V164.pairCollisionLinear b p)
    (V164.fieldGaloisLinear (V164.forcedMultiplier b p) e d k)).mp hp.2.2.2.1
    (-(V151.normalizedOuterLinear b x))
  have hi := LinearMap.congr_fun
    (V151.normalizedOuterLinear_inverse_right b (ne_of_gt (normSq_pos b hb))) x
  change V151.normalizedOuterLinear b (-(V151.normalizedOuterLinear b x)) = x at hi
  rw [V164.pairCollisionLinear_apply, hi, V164.fieldGaloisLinear_apply] at h
  exact h.symm

theorem branch_multiplier_norm (b : VecR) (e d k : Bool)
    (p : V164.PairR) (hp : p ∈ V164.branchEnvelope b e d k) :
    normSq (V164.forcedMultiplier b p) = 1 :=
  ((V154.fieldUnit_iff_modulus _).mp hp.2.2.1).1

theorem branch_multiplier_mem (b : VecR) (hb : b ≠ 0) (e d k : Bool)
    (p : V164.PairR) (hp : p ∈ V164.branchEnvelope b e d k) :
    V164.forcedMultiplier b p ∈ V160.admissionSubmodule (V160.inverseOuterGalois b e d k) := by
  apply (V160.mem_admissionSubmodule_iff _ _).mpr
  have heq : (fun x => fieldMul (V164.forcedMultiplier b p)
      (V160.inverseOuterGalois b e d k x)) = fun x => star p.2 (star p.1 x) := by
    funext x
    exact branch_incidence_action b hb e d k p hp x
  rw [heq]
  simpa only [one_smul] using V151.scaled_pair_scalarSymmetric (1 : ℝ) p.1 p.2

private theorem star_basis_zero (a : VecR) : star a (coordinateBasis 0) = a := by
  funext i
  fin_cases i <;> simp [star, coordinateBasis]

private theorem unit_pair_forced_output (u v : VecR) (hu : normSq u = 1) :
    star v (star u (octConj u)) = v := by
  have h := star_octConj_right u (coordinateBasis 0)
  rw [star_basis_zero, hu, one_smul] at h
  rw [h, star_basis_zero]

theorem branch_forced_output (b : VecR) (hb : b ≠ 0) (e d k : Bool)
    (p : V164.PairR) (hp : p ∈ V164.branchEnvelope b e d k) :
    incidenceAction (V160.inverseOuterGalois b e d k) (V164.forcedMultiplier b p)
      (octConj p.1) = p.2 := by
  rw [branch_incidence_action b hb e d k p hp]
  exact unit_pair_forced_output p.1 p.2 hp.1

theorem branch_factorDefect_zero (b : VecR) (hb : b ≠ 0) (e d k : Bool)
    (p : V164.PairR) (hp : p ∈ V164.branchEnvelope b e d k) (x : VecR) :
    incidenceFactorDefect (V160.inverseOuterGalois b e d k)
      (V164.forcedMultiplier b p) p.1 x = 0 := by
  unfold incidenceFactorDefect
  rw [branch_forced_output b hb e d k p hp,
    branch_incidence_action b hb e d k p hp, star_octConj_right, hp.1, one_smul]
  exact sub_self _

/-- These finite residual equations vanish at every exact original branch point. -/
theorem branch_incidenceResidual_zero (b : VecR) (hb : b ≠ 0) (e d k : Bool)
    (p : V164.PairR) (hp : p ∈ V164.branchEnvelope b e d k) :
    incidenceResidual b (V160.inverseOuterGalois b e d k)
      (actualAdmissionDetector b e d k) p = 0 := by
  have hR := (actualAdmissionDetector_eq_zero_iff b e d k _).mpr
    (branch_multiplier_mem b hb e d k p hp)
  simp [incidenceResidual, hR, branch_multiplier_norm b e d k p hp, hp.1,
    branch_forced_output b hb e d k p hp, branch_factorDefect_zero b hb e d k p hp]
  rfl

private def starLeftLinear (a : VecR) : VecR →ₗ[ℝ] VecR where
  toFun := star a
  map_add' := star_add_right a
  map_smul' := by intro r x; exact star_smul_right r a x

/-- All eight original columns retain the entire factorization equation. -/
theorem factorDefect_zero_of_basis (F : VecR →ₗ[ℝ] VecR) (a u : VecR)
    (h : ∀ r : Fin 8, incidenceFactorDefect F a u (coordinateBasis r) = 0)
    (x : VecR) : incidenceFactorDefect F a u x = 0 := by
  let B := (V165.fieldMulLinear a).comp F
  let H : VecR →ₗ[ℝ] VecR := B.comp (starLeftLinear (octConj u)) -
    starLeftLinear (B (octConj u))
  exact (V164.linear_basis_iff H 0).mp h x

/-- The homogeneous factorization defect forces the actual varying plane. -/
theorem branch_zero_variation_plane (b : VecR) (hb : b ≠ 0) (e d k : Bool)
    (houter : ¬ ∀ x : VecR,
      fieldNormPoly (V151.normalizedOuterLinear b x) = fieldNormPoly x)
    (p : V164.PairR) (hp : p ∈ V164.branchEnvelope b e d k) (xi : VecR)
    (h : ∀ r : Fin 8, incidenceFactorDefect (V160.inverseOuterGalois b e d k)
      (V164.forcedMultiplier b p) xi (coordinateBasis r) = 0) :
    ∃ r s : ℝ, xi = r • octConj p.2 + s • p.1 := by
  have hg := V164.collisionEnvelope_gram_pos b houter p
    ((V164.mem_collisionEnvelope_iff b p).mpr ⟨e, d, k, hp⟩)
  have he (x : VecR) :
      star p.2 (star (octConj (octConj p.1)) (star (octConj xi) x)) =
        star (star p.2 (star (octConj (octConj p.1)) (octConj xi))) x := by
    have hx := factorDefect_zero_of_basis _ _ _ h x
    unfold incidenceFactorDefect at hx
    rw [branch_incidence_action b hb e d k p hp,
      branch_incidence_action b hb e d k p hp] at hx
    simpa only [octConj_involutive, sub_eq_zero] using hx
  obtain ⟨r, s, hc⟩ := (factorization_iff_plane p.2 (octConj p.1) (octConj xi) hg).mp he
  refine ⟨r, s, ?_⟩
  have hc' := congrArg octConj hc
  simpa only [octConj_involutive, V134.octConj_combination] using hc'

end DesertOctavian.V167
