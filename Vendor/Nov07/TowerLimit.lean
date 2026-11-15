-- VENDORED from intake/raw/plans_2026-11-07/natural_hodge/TowerLimit.lean@20af1c27 (whole file; commit 20af1c27, plans 2026-11-07/natural hodge: TowerLimit): the module laid out at Gate A as Plans.Nov07.TowerLimit, minus the
-- declarations frozen in ['Def_U63_TowerLimit'], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit63. Do not edit; regenerate.
import Mathlib
import Definitions.Def_RH_WeilCS
import Theorems.Thm_RH_NaturalHodgeWiring_brandtLevel_hodgeHyp
import Theorems.Thm_RH_NaturalHodgeWiring_brandtForm_unit_pos
import Theorems.Thm_RH_NaturalHodgeWiring_brandtForm_symm
import Theorems.Thm_RH_NaturalHodgeWiring_FibreMap_brandtForm_ι
import Theorems.Thm_RH_NaturalHodgeWiring_FibreMap_ι_unitPhoton
import Definitions.Def_U63_TowerLimit

/-!
# The limit of the Brandt levels, and at most one negative square

A real bilinear form with the Hodge hypothesis for a vector `P` (no vector orthogonal to `P` has positive square) gives
Gram matrices `[-Φ(vᵢ, vⱼ)]` with at most one negative eigenvalue, for every finite family `v`, in any real vector
space, finite or not.
-/

open Matrix

namespace RH.TowerLimit

section KreinLanger

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The quadratic form of the Gram matrix `[-Φ(vᵢ, vⱼ)]` at `c` is `-Φ(Σ cₖ vₖ, Σ cₖ vₖ)`. -/
lemma gram_quad_vendored {m : ℕ} (Φ : LinearMap.BilinForm ℝ V) (v : Fin m → V) (c : Fin m → ℝ) :
    c ⬝ᵥ ((Matrix.of fun i j => -Φ (v i) (v j)) *ᵥ c) = -Φ (∑ k, c k • v k) (∑ k, c k • v k) := by
  simp only [dotProduct, mulVec, Matrix.of_apply, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The linear functional `c ↦ Φ(Σ cₖ vₖ, P)` is additive and homogeneous in `c`. -/
lemma pair_comb_vendored {m : ℕ} (Φ : LinearMap.BilinForm ℝ V) (v : Fin m → V) (P : V) (a b : ℝ) (x y : Fin m → ℝ) :
    Φ (∑ k, (a • x + b • y) k • v k) P = a * Φ (∑ k, x k • v k) P + b * Φ (∑ k, y k • v k) P := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul, Finset.sum_add_distrib,
    ← Finset.smul_sum, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]

/-- **At most one negative square.** If `Φ` is symmetric and has the Hodge hypothesis for `P`, then for every finite family
`v` the Gram matrix `[-Φ(vᵢ, vⱼ)]` is Hermitian with at most one negative eigenvalue. -/
theorem card_negEigen_le_one_of_hodgeHyp_vendored (Φ : LinearMap.BilinForm ℝ V) (hsymm : ∀ x y, Φ x y = Φ y x) (P : V)
    (hH : RH.WeilCS.HodgeHyp Φ P) {m : ℕ} (v : Fin m → V) :
    ∃ hM : (Matrix.of fun i j => -Φ (v i) (v j)).IsHermitian,
      (Finset.univ.filter fun i => hM.eigenvalues i < 0).card ≤ 1 := by
  have hM : (Matrix.of fun i j => -Φ (v i) (v j)).IsHermitian := by
    ext i j
    simp [Matrix.conjTranspose_apply, hsymm]
  refine ⟨hM, ?_⟩
  by_contra hcon
  push_neg at hcon
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 hcon
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  set M := Matrix.of fun i j => -Φ (v i) (v j) with hMdef
  set ei : Fin m → ℝ := (hM.eigenvectorBasis i).ofLp
  set ej : Fin m → ℝ := (hM.eigenvectorBasis j).ofLp
  have hon := (hM.eigenvectorBasis).orthonormal
  have dot_ii : ei ⬝ᵥ ei = 1 := by
    have := hon.1 i
    have h1 : inner ℝ (hM.eigenvectorBasis i) (hM.eigenvectorBasis i) = 1 := by
      rw [real_inner_self_eq_norm_sq, this, one_pow]
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
    simpa [ei] using h1
  have dot_jj : ej ⬝ᵥ ej = 1 := by
    have := hon.1 j
    have h1 : inner ℝ (hM.eigenvectorBasis j) (hM.eigenvectorBasis j) = 1 := by
      rw [real_inner_self_eq_norm_sq, this, one_pow]
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
    simpa [ej] using h1
  have dot_ij : ei ⬝ᵥ ej = 0 := by
    have h1 : inner ℝ (hM.eigenvectorBasis j) (hM.eigenvectorBasis i) = 0 := hon.2 (Ne.symm hij)
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
    simpa [ei, ej] using h1
  have hMi : M *ᵥ ei = hM.eigenvalues i • ei := hM.mulVec_eigenvectorBasis i
  have hMj : M *ᵥ ej = hM.eigenvalues j • ej := hM.mulVec_eigenvectorBasis j
  -- the quadratic form on the plane spanned by the two eigenvectors
  have quad : ∀ a b : ℝ, (a • ei + b • ej) ⬝ᵥ (M *ᵥ (a • ei + b • ej)) =
      a ^ 2 * hM.eigenvalues i + b ^ 2 * hM.eigenvalues j := by
    intro a b
    rw [mulVec_add, mulVec_smul, mulVec_smul, hMi, hMj]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, dot_ii, dot_jj,
      dot_ij, dotProduct_comm ej ei]
    ring
  set ℓi := Φ (∑ k, ei k • v k) P
  set ℓj := Φ (∑ k, ej k • v k) P
  -- a nonzero point of the plane orthogonal to `P`
  obtain ⟨a, b, hab, hℓ⟩ : ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a * ℓi + b * ℓj = 0 := by
    by_cases h0 : ℓj = 0
    · exact ⟨0, 1, Or.inr one_ne_zero, by simp [h0]⟩
    · exact ⟨ℓj, -ℓi, Or.inl h0, by ring⟩
  set c := a • ei + b • ej
  have hperp : Φ (∑ k, c k • v k) P = 0 := by
    rw [pair_comb_vendored]; exact hℓ
  have hnonpos := hH _ hperp
  have hq := gram_quad_vendored Φ v c
  rw [← hMdef, quad] at hq
  have hneg : a ^ 2 * hM.eigenvalues i + b ^ 2 * hM.eigenvalues j < 0 := by
    rcases hab with ha | hb
    · have : 0 < a ^ 2 := by positivity
      nlinarith [sq_nonneg b]
    · have : 0 < b ^ 2 := by positivity
      nlinarith [sq_nonneg a]
  linarith

end KreinLanger

section Limit

open RH.NaturalHodgeWiring RH.BrandtTower













namespace BrandtSystem

variable {p : ℕ} {ι : Type} [Preorder ι] (S : BrandtSystem p ι)







variable [DecidableEq ι]




variable [IsDirectedOrder ι]




























/-- The form of the limit on two vectors of two levels is the Brandt form at any common level. -/
lemma limForm_of_vendored (i k j : ι) (hij : i ≤ j) (hkj : k ≤ j) (a : S.G i) (b : S.G k) :
    S.limForm (Module.DirectLimit.of ℝ ι S.G S.f i a) (Module.DirectLimit.of ℝ ι S.G S.f k b) =
      brandtForm (S.B j) (S.f i j hij a) (S.f k j hkj b) := by
  simp only [limForm, Module.DirectLimit.lift_of]
  change S.pairLim i a (Module.DirectLimit.of ℝ ι S.G S.f k b) = _
  rw [pairLim_of]
  exact S.pairAt_eq i a k j hij hkj b

/-- **Each level sits isometrically in the limit.** -/
theorem limForm_of_level_vendored (i : ι) (a b : S.G i) :
    S.limForm (Module.DirectLimit.of ℝ ι S.G S.f i a) (Module.DirectLimit.of ℝ ι S.G S.f i b) = brandtForm (S.B i) a b := by
  rw [S.limForm_of_vendored i i i le_rfl le_rfl]
  exact (S.F i i le_rfl).brandtForm_ι (S.hH i) a b

variable [Nonempty ι]

/-- The form of the limit is symmetric. -/
theorem limForm_symm_vendored (x y : S.Lim) : S.limForm x y = S.limForm y x := by
  obtain ⟨i, a, rfl⟩ := Module.DirectLimit.exists_of x
  obtain ⟨k, b, rfl⟩ := Module.DirectLimit.exists_of y
  rw [S.limForm_of_vendored i k (ub i k) (le_ub_left i k) (le_ub_right i k),
    S.limForm_of_vendored k i (ub i k) (le_ub_right i k) (le_ub_left i k), brandtForm_symm]




/-- Every level's unit photon is the photon of the limit. -/
theorem of_unitPhoton_vendored (i : ι) :
    Module.DirectLimit.of ℝ ι S.G S.f i (unitPhoton (S.B i)) = S.photonLim := by
  set i₀ := Classical.arbitrary ι
  obtain ⟨m, him, hi₀m⟩ := exists_ge_ge i i₀
  have e1 : Module.DirectLimit.of ℝ ι S.G S.f i (unitPhoton (S.B i)) =
      Module.DirectLimit.of ℝ ι S.G S.f m (unitPhoton (S.B m)) := by
    rw [← (S.F i m him).ι_unitPhoton (S.hH i)]
    exact (Module.DirectLimit.of_f (hij := him)).symm
  have e2 : S.photonLim = Module.DirectLimit.of ℝ ι S.G S.f m (unitPhoton (S.B m)) := by
    rw [photonLim, ← (S.F i₀ m hi₀m).ι_unitPhoton (S.hH i₀)]
    exact (Module.DirectLimit.of_f (hij := hi₀m)).symm
  rw [e1, e2]

/-- **The photon has positive square in the limit.** -/
theorem photonLim_pos_vendored : 0 < S.limForm S.photonLim S.photonLim := by
  rw [photonLim, limForm_of_level_vendored]
  exact brandtForm_unit_pos _ (S.hH _)

/-- **The limit has the Hodge hypothesis for its photon**: no vector of the limit orthogonal to the photon has positive
square. With `photonLim_pos`, the limit has exactly one positive direction. -/
theorem limit_hodgeHyp_vendored : RH.WeilCS.HodgeHyp S.limForm S.photonLim := by
  intro D hD
  obtain ⟨i, a, rfl⟩ := Module.DirectLimit.exists_of D
  rw [← S.of_unitPhoton_vendored i, limForm_of_level_vendored] at hD
  rw [limForm_of_level_vendored]
  exact brandtLevel_hodgeHyp _ (S.hH i) a hD

/-- **At most one negative square in the limit.** For every finite family of vectors of the limit, the Gram matrix of
`-limForm` has at most one negative eigenvalue. -/
theorem limit_card_negEigen_le_one_vendored {m : ℕ} (v : Fin m → S.Lim) :
    ∃ hM : (Matrix.of fun i j => -S.limForm (v i) (v j)).IsHermitian,
      (Finset.univ.filter fun i => hM.eigenvalues i < 0).card ≤ 1 :=
  card_negEigen_le_one_of_hodgeHyp_vendored S.limForm S.limForm_symm_vendored S.photonLim S.limit_hodgeHyp_vendored v

end BrandtSystem

end Limit

end RH.TowerLimit
