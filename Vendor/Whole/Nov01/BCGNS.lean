-- VENDORED from intake/raw/plans_2026-11-01/bostconnes/BCGNS.lean@19e73a2e (whole file, sealed as it is; source sha256 220acd8a9e1ddaaf13ab64840455b0a47d8ede96763a4e43ad4fff67fa2a7211): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.InnerProductSpace.Completion

/-!
# What GNS needs (2026-11-01): the positivity is the whole content

Two statements, both pure Mathlib.

* `gns_sq_norm` : Mathlib's GNS (`PositiveLinearMap.GNS`) turns any positive linear functional `f` on a C*-algebra into a Hilbert
  space `f.GNS` and a linear map `U` with `‖U a‖² = f(a*a)`.  The positivity of `f` (`f.map_nonneg`, a FIELD of `PositiveLinearMap`)
  is consumed to define the inner product (`preGNSpreInnerProdSpace`, `re_inner_nonneg`).  So a term `f : A →ₚ[ℂ] ℂ` carrying the
  Weil functional would already contain Weil positivity.
* `exists_sqNorm_iff_nonneg` : for the real, algebra-free version actually needed for `SpecZCohomology` (a quadratic form `Q`
  from a symmetric bilinear form `B` on windows), `∃ H U, ∀ w, ‖U w‖² = B w w` holds IFF `B w w ≥ 0` for all `w`.  GNS needs
  exactly `B w w ≥ 0`, nothing more and nothing less.
-/

open scoped ComplexOrder InnerProductSpace

namespace RH.BostConnes

section Complex

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (f : A →ₚ[ℂ] ℂ)

/-- Mathlib's GNS gives the `U` of `SpecZCohomology` once a positive functional is in hand. -/
theorem gns_sq_norm (a : A) :
    ‖((f.toPreGNS a : f.PreGNS) : f.GNS)‖ ^ 2 = (f (star a * a)).re := by
  rw [UniformSpace.Completion.norm_coe]
  have h := congrArg Complex.re (PositiveLinearMap.preGNS_norm_sq f (f.toPreGNS a))
  rw [← Complex.ofReal_pow, Complex.ofReal_re] at h
  simpa [PositiveLinearMap.ofPreGNS_toPreGNS] using h

end Complex

section Real

/-- type synonym carrying the semi-inner product `B` -/
def Pre {W : Type} [AddCommGroup W] [Module ℝ W] (_B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) : Type := W

instance {W : Type} [AddCommGroup W] [Module ℝ W] (B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) : AddCommGroup (Pre B) :=
  inferInstanceAs (AddCommGroup W)
instance {W : Type} [AddCommGroup W] [Module ℝ W] (B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) : Module ℝ (Pre B) :=
  inferInstanceAs (Module ℝ W)

def mkPre {W : Type} [AddCommGroup W] [Module ℝ W] (B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) : W ≃ₗ[ℝ] Pre B :=
  LinearEquiv.refl ℝ W

@[instance_reducible] def preCore {W : Type} [AddCommGroup W] [Module ℝ W] (B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (hs : ∀ u v, B u v = B v u) (hp : ∀ v, 0 ≤ B v v) : PreInnerProductSpace.Core ℝ (Pre B) where
  inner u v := B ((mkPre B).symm u) ((mkPre B).symm v)
  conj_inner_symm u v := by simpa using (hs ((mkPre B).symm v) ((mkPre B).symm u))
  re_inner_nonneg v := by simpa using hp ((mkPre B).symm v)
  add_left u v w := by simp
  smul_left u v r := by simp

/-- **GNS needs exactly nonnegativity on the diagonal.** -/
theorem exists_sqNorm_iff_nonneg {W : Type} [AddCommGroup W] [Module ℝ W] (B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (hs : ∀ u v, B u v = B v u) :
    (∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (U : W →ₗ[ℝ] H),
      ∀ w, ‖U w‖ ^ 2 = B w w) ↔ ∀ w, 0 ≤ B w w := by
  constructor
  · rintro ⟨H, _, _, U, hU⟩ w
    rw [← hU w]; positivity
  · intro hp
    let _ : SeminormedAddCommGroup (Pre B) :=
      InnerProductSpace.Core.toSeminormedAddCommGroup (c := preCore B hs hp)
    let _ : InnerProductSpace ℝ (Pre B) := InnerProductSpace.ofCore (preCore B hs hp)
    refine ⟨SeparationQuotient (Pre B), inferInstance, inferInstance,
      (SeparationQuotient.mkCLM ℝ (Pre B)).toLinearMap ∘ₗ (mkPre B).toLinearMap, fun w => ?_⟩
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, SeparationQuotient.mkCLM_apply]
    rw [SeparationQuotient.norm_mk, ← real_inner_self_eq_norm_sq]
    rfl

end Real

end RH.BostConnes
