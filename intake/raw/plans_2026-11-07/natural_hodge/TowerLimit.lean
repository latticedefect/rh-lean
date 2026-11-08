import Mathlib
import Definitions.Def_RH_WeilCS
import Theorems.Thm_RH_NaturalHodgeWiring_brandtLevel_hodgeHyp
import Theorems.Thm_RH_NaturalHodgeWiring_brandtForm_unit_pos
import Theorems.Thm_RH_NaturalHodgeWiring_brandtForm_symm
import Theorems.Thm_RH_NaturalHodgeWiring_FibreMap_brandtForm_ι
import Theorems.Thm_RH_NaturalHodgeWiring_FibreMap_ι_unitPhoton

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
lemma gram_quad {m : ℕ} (Φ : LinearMap.BilinForm ℝ V) (v : Fin m → V) (c : Fin m → ℝ) :
    c ⬝ᵥ ((Matrix.of fun i j => -Φ (v i) (v j)) *ᵥ c) = -Φ (∑ k, c k • v k) (∑ k, c k • v k) := by
  simp only [dotProduct, mulVec, Matrix.of_apply, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The linear functional `c ↦ Φ(Σ cₖ vₖ, P)` is additive and homogeneous in `c`. -/
lemma pair_comb {m : ℕ} (Φ : LinearMap.BilinForm ℝ V) (v : Fin m → V) (P : V) (a b : ℝ) (x y : Fin m → ℝ) :
    Φ (∑ k, (a • x + b • y) k • v k) P = a * Φ (∑ k, x k • v k) P + b * Φ (∑ k, y k • v k) P := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul, Finset.sum_add_distrib,
    ← Finset.smul_sum, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]

/-- **At most one negative square.** If `Φ` is symmetric and has the Hodge hypothesis for `P`, then for every finite family
`v` the Gram matrix `[-Φ(vᵢ, vⱼ)]` is Hermitian with at most one negative eigenvalue. -/
theorem card_negEigen_le_one_of_hodgeHyp (Φ : LinearMap.BilinForm ℝ V) (hsymm : ∀ x y, Φ x y = Φ y x) (P : V)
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
    rw [pair_comb]; exact hℓ
  have hnonpos := hH _ hperp
  have hq := gram_quad Φ v c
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

/-- A choice of upper bound of two indices of a directed order. -/
noncomputable def ub {ι : Type} [Preorder ι] [IsDirectedOrder ι] (i k : ι) : ι := (exists_ge_ge i k).choose

lemma le_ub_left {ι : Type} [Preorder ι] [IsDirectedOrder ι] (i k : ι) : i ≤ ub i k := (exists_ge_ge i k).choose_spec.1

lemma le_ub_right {ι : Type} [Preorder ι] [IsDirectedOrder ι] (i k : ι) : k ≤ ub i k :=
  (exists_ge_ge i k).choose_spec.2

/-- A directed system of Brandt levels of one prime level `p`, joined by functorial fibre maps: level `i` sits inside
level `j ≥ i` through the scaling map `ι` of the fibre map from `j` to `i`. -/
structure BrandtSystem (p : ℕ) (ι : Type) [Preorder ι] where
  B : ι → BrandtTower p
  hH : ∀ i, 0 < (B i).H
  F : ∀ i j, i ≤ j → FibreMap (B j) (B i)
  map_map : ∀ i j k (hij : i ≤ j) (hjk : j ≤ k) (x : Fin (B i).H → ℂ),
    (F j k hjk).ι ((F i j hij).ι x) = (F i k (hij.trans hjk)).ι x

namespace BrandtSystem

variable {p : ℕ} {ι : Type} [Preorder ι] (S : BrandtSystem p ι)

/-- The Brandt module of level `i`. -/
abbrev G (i : ι) : Type := Fin (S.B i).H → ℂ

/-- The scaling map from level `i` to level `j ≥ i`. -/
noncomputable def f (i j : ι) (h : i ≤ j) : S.G i →ₗ[ℝ] S.G j := (S.F i j h).ι

variable [DecidableEq ι]

/-- The limit of the Brandt levels: the direct limit of the Brandt modules along the scaling maps. -/
abbrev Lim : Type := Module.DirectLimit S.G S.f

variable [IsDirectedOrder ι]

/-- The value of the Brandt form on two vectors of two levels does not depend on the common level they are compared at. -/
lemma form_indep {i k j j' : ι} (hij : i ≤ j) (hkj : k ≤ j) (hij' : i ≤ j') (hkj' : k ≤ j') (a : S.G i) (b : S.G k) :
    brandtForm (S.B j) (S.f i j hij a) (S.f k j hkj b) = brandtForm (S.B j') (S.f i j' hij' a) (S.f k j' hkj' b) := by
  obtain ⟨m, hjm, hj'm⟩ := exists_ge_ge j j'
  rw [← (S.F j m hjm).brandtForm_ι (S.hH j) (S.f i j hij a) (S.f k j hkj b),
    ← (S.F j' m hj'm).brandtForm_ι (S.hH j') (S.f i j' hij' a) (S.f k j' hkj' b)]
  simp only [f, S.map_map]

/-- Pairing a vector of level `i` with the vectors of level `k`, at the chosen common level. -/
noncomputable def pairAt (i : ι) (a : S.G i) (k : ι) : S.G k →ₗ[ℝ] ℝ :=
  (brandtForm (S.B (ub i k)) (S.f i (ub i k) (le_ub_left i k) a)).comp (S.f k (ub i k) (le_ub_right i k))

lemma pairAt_eq (i : ι) (a : S.G i) (k j : ι) (hij : i ≤ j) (hkj : k ≤ j) (b : S.G k) :
    S.pairAt i a k b = brandtForm (S.B j) (S.f i j hij a) (S.f k j hkj b) :=
  S.form_indep _ _ _ _ a b

lemma pairAt_compat (i : ι) (a : S.G i) (k k' : ι) (h : k ≤ k') (b : S.G k) :
    S.pairAt i a k' (S.f k k' h b) = S.pairAt i a k b := by
  rw [S.pairAt_eq i a k' (ub i k') (le_ub_left i k') (le_ub_right i k'),
    S.pairAt_eq i a k (ub i k') (le_ub_left i k') (h.trans (le_ub_right i k'))]
  simp only [f, S.map_map]

/-- Pairing a vector of level `i` with the limit. -/
noncomputable def pairLim (i : ι) (a : S.G i) : S.Lim →ₗ[ℝ] ℝ :=
  Module.DirectLimit.lift ℝ ι S.G S.f (S.pairAt i a) (fun k k' h b => S.pairAt_compat i a k k' h b)

lemma pairLim_of (i : ι) (a : S.G i) (k : ι) (b : S.G k) :
    S.pairLim i a (Module.DirectLimit.of ℝ ι S.G S.f k b) = S.pairAt i a k b := by
  simp [pairLim, Module.DirectLimit.lift_of]

/-- `pairLim i` is linear in its vector. -/
noncomputable def pairLimLin (i : ι) : S.G i →ₗ[ℝ] (S.Lim →ₗ[ℝ] ℝ) where
  toFun := S.pairLim i
  map_add' a a' := by
    refine Module.DirectLimit.hom_ext fun k => LinearMap.ext fun b => ?_
    simp only [LinearMap.comp_apply, LinearMap.add_apply, pairLim_of, pairAt, map_add, LinearMap.add_apply]
  map_smul' c a := by
    refine Module.DirectLimit.hom_ext fun k => LinearMap.ext fun b => ?_
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, pairLim_of, pairAt, map_smul, LinearMap.smul_apply,
      RingHom.id_apply]

lemma pairLimLin_compat (i i' : ι) (h : i ≤ i') (a : S.G i) :
    S.pairLimLin i' (S.f i i' h a) = S.pairLimLin i a := by
  refine Module.DirectLimit.hom_ext fun k => LinearMap.ext fun b => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  change S.pairLim i' (S.f i i' h a) (Module.DirectLimit.of ℝ ι S.G S.f k b) =
    S.pairLim i a (Module.DirectLimit.of ℝ ι S.G S.f k b)
  rw [pairLim_of, pairLim_of, S.pairAt_eq i' _ k (ub i' k) (le_ub_left i' k) (le_ub_right i' k),
    S.pairAt_eq i a k (ub i' k) (h.trans (le_ub_left i' k)) (le_ub_right i' k)]
  simp only [f, S.map_map]

/-- **The form of the limit.** The Brandt forms of the levels, glued along the isometric scaling maps. -/
noncomputable def limForm : LinearMap.BilinForm ℝ S.Lim :=
  Module.DirectLimit.lift ℝ ι S.G S.f S.pairLimLin (fun i i' h a => S.pairLimLin_compat i i' h a)

/-- The form of the limit on two vectors of two levels is the Brandt form at any common level. -/
lemma limForm_of (i k j : ι) (hij : i ≤ j) (hkj : k ≤ j) (a : S.G i) (b : S.G k) :
    S.limForm (Module.DirectLimit.of ℝ ι S.G S.f i a) (Module.DirectLimit.of ℝ ι S.G S.f k b) =
      brandtForm (S.B j) (S.f i j hij a) (S.f k j hkj b) := by
  simp only [limForm, Module.DirectLimit.lift_of]
  change S.pairLim i a (Module.DirectLimit.of ℝ ι S.G S.f k b) = _
  rw [pairLim_of]
  exact S.pairAt_eq i a k j hij hkj b

/-- **Each level sits isometrically in the limit.** -/
theorem limForm_of_level (i : ι) (a b : S.G i) :
    S.limForm (Module.DirectLimit.of ℝ ι S.G S.f i a) (Module.DirectLimit.of ℝ ι S.G S.f i b) = brandtForm (S.B i) a b := by
  rw [S.limForm_of i i i le_rfl le_rfl]
  exact (S.F i i le_rfl).brandtForm_ι (S.hH i) a b

variable [Nonempty ι]

/-- The form of the limit is symmetric. -/
theorem limForm_symm (x y : S.Lim) : S.limForm x y = S.limForm y x := by
  obtain ⟨i, a, rfl⟩ := Module.DirectLimit.exists_of x
  obtain ⟨k, b, rfl⟩ := Module.DirectLimit.exists_of y
  rw [S.limForm_of i k (ub i k) (le_ub_left i k) (le_ub_right i k),
    S.limForm_of k i (ub i k) (le_ub_right i k) (le_ub_left i k), brandtForm_symm]

/-- **The photon of the limit**: the unit photon of any level. -/
noncomputable def photonLim : S.Lim :=
  Module.DirectLimit.of ℝ ι S.G S.f (Classical.arbitrary ι) (unitPhoton (S.B (Classical.arbitrary ι)))

/-- Every level's unit photon is the photon of the limit. -/
theorem of_unitPhoton (i : ι) :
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
theorem photonLim_pos : 0 < S.limForm S.photonLim S.photonLim := by
  rw [photonLim, limForm_of_level]
  exact brandtForm_unit_pos _ (S.hH _)

/-- **The limit has the Hodge hypothesis for its photon**: no vector of the limit orthogonal to the photon has positive
square. With `photonLim_pos`, the limit has exactly one positive direction. -/
theorem limit_hodgeHyp : RH.WeilCS.HodgeHyp S.limForm S.photonLim := by
  intro D hD
  obtain ⟨i, a, rfl⟩ := Module.DirectLimit.exists_of D
  rw [← S.of_unitPhoton i, limForm_of_level] at hD
  rw [limForm_of_level]
  exact brandtLevel_hodgeHyp _ (S.hH i) a hD

/-- **At most one negative square in the limit.** For every finite family of vectors of the limit, the Gram matrix of
`-limForm` has at most one negative eigenvalue. -/
theorem limit_card_negEigen_le_one {m : ℕ} (v : Fin m → S.Lim) :
    ∃ hM : (Matrix.of fun i j => -S.limForm (v i) (v j)).IsHermitian,
      (Finset.univ.filter fun i => hM.eigenvalues i < 0).card ≤ 1 :=
  card_negEigen_le_one_of_hodgeHyp S.limForm S.limForm_symm S.photonLim S.limit_hodgeHyp v

end BrandtSystem

end Limit

end RH.TowerLimit
