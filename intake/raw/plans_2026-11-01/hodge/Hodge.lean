import Mathlib
import Theorems.Thm_RH_Thesis_PhotonSplit_photon_split
import Theorems.Thm_RH_ConnectWeil_pfSpan_iff_index_le_one
import Theorems.Thm_RH_ConnectWeil_pfSpan_iff_pfMat

/-!
# Hodge index (2026-11-01): the abstract signature theorem, the surface theorem from the Seshadri facts,
# and the dictionary with the sealed photon split

Tom: "should you try a hodge index, didn't openAI or anthropic have some new stuff on hodge", "so mine it".

Source mined (read-only, Lean v4.34.1): `new-physics/openai-math/lean/OAI/AlgebraicGeometry/Seshadri/`
(OpenAI's maximal-Seshadri-constants development: 421 modules, no sorries, no axioms). It has the intersection
pairing `mixedEuler` on line bundles of a smooth projective complex surface, its bilinearity, Riemann–Roch-type Euler
quadratics, positive-square effectivity and effective/ample degree positivity, but no Hodge index (no hit for
Hodge / Castelnuovo / Severi / Néron / signature). See `HODGE_NOTES.md` beside this file.

* §1 abstract Hodge index: a real bilinear form `B` with `B H H > 0` and no `D ⟂ H` of positive square is negative
  semidefinite on `H⊥`, satisfies the Hodge inequality `B(D,D) B(H,H) ≤ B(D,H)²`, and has exactly one positive direction
  (every positive-definite subspace has dimension `≤ 1`; `span {H}` is one). Fully proved, Mathlib only.
* §2 the dictionary: for a symmetric `A₀`, `A₀ x₀ = c`, `R = ⟨c, x₀⟩ < 0`, the Hodge hypothesis for `B = −A₀`,
  `H = x₀` is photon-free positivity, and Hodge's "one positive direction of `B`" is the sealed "`A₀` has at most one
  negative direction" (`pfSpan_iff_index_le_one`). The converse direction runs through the sealed `photon_split`.
  Wired to the sealed `PFMat` / `PFSpan` of `RH.ConnectWeil`.
* §3 the surface theorem: the Seshadri theorems enter as named hypotheses (statements transcribed with the line
  bundle / section types abstracted), plus one fact Seshadri does not have: duals of line bundles. From them: Hodge
  index on Pic, the Hodge inequality, the two-class index form, and negative definiteness modulo numerical
  equivalence. All proved; no sorries in this file.
-/

namespace RH.Hodge

open Matrix

/-! ## §1  Abstract Hodge index -/

section Abstract

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The Hodge hypothesis for `(B, H)`: no class orthogonal to `H` has positive square. -/
def HodgeHyp (B : LinearMap.BilinForm ℝ V) (H : V) : Prop :=
  ∀ D : V, B D H = 0 → B D D ≤ 0

theorem hodgeHyp_iff_not_exists (B : LinearMap.BilinForm ℝ V) (H : V) :
    HodgeHyp B H ↔ ¬ ∃ D : V, B D H = 0 ∧ 0 < B D D := by
  constructor
  · rintro h ⟨D, h1, h2⟩
    exact absurd (h D h1) (not_le.mpr h2)
  · intro h D hD
    by_contra hc
    exact h ⟨D, hD, lt_of_not_ge hc⟩

/-- **Hodge inequality.** Under the Hodge hypothesis, `B(D,D) B(H,H) ≤ B(D,H)²` for every `D`. -/
theorem hodge_inequality {B : LinearMap.BilinForm ℝ V} {H : V} (hsym : ∀ x y, B x y = B y x)
    (hH : 0 < B H H) (h : HodgeHyp B H) (D : V) : B D D * B H H ≤ B D H ^ 2 := by
  have h1 : B (B H H • D - B D H • H) H = 0 := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]; ring
  have h2 := h _ h1
  have hHD := hsym H D
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h2
  rw [hHD] at h2
  have h3 : B H H * (B D D * B H H - B D H ^ 2) ≤ 0 := by linarith
  by_contra hc
  push Not at hc
  have : 0 < B H H * (B D D * B H H - B D H ^ 2) := mul_pos hH (by linarith)
  linarith

/-- The Hodge inequality gives back the Hodge hypothesis. -/
theorem hodgeHyp_of_inequality {B : LinearMap.BilinForm ℝ V} {H : V} (hH : 0 < B H H)
    (h : ∀ D, B D D * B H H ≤ B D H ^ 2) : HodgeHyp B H := by
  intro D hD
  have := h D
  rw [hD] at this
  by_contra hc
  push Not at hc
  have : 0 < B D D * B H H := mul_pos hc hH
  linarith

/-- **One positive direction, two-vector form** (the sign-flipped shape of the sealed `pfSpan_iff_index_le_one`):
in every plane spanned by `u, w` there is a nonzero `a u + b w` with `B ≤ 0`. -/
theorem hodge_two_vectors {B : LinearMap.BilinForm ℝ V} {H : V} (h : HodgeHyp B H) (u w : V) :
    ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ B (a • u + b • w) (a • u + b • w) ≤ 0 := by
  by_cases hw : B w H = 0
  · refine ⟨0, 1, Or.inr one_ne_zero, ?_⟩
    simpa using h w hw
  · refine ⟨B w H, -B u H, Or.inl hw, h _ ?_⟩
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]; ring

/-- Converse: with `B H H > 0`, the two-vector form gives back the Hodge hypothesis. -/
theorem hodgeHyp_of_two_vectors {B : LinearMap.BilinForm ℝ V} {H : V} (hsym : ∀ x y, B x y = B y x)
    (hH : 0 < B H H)
    (h : ∀ u w : V, ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ B (a • u + b • w) (a • u + b • w) ≤ 0) :
    HodgeHyp B H := by
  intro D hD
  by_contra hc
  push Not at hc
  obtain ⟨a, b, hab, hle⟩ := h H D
  have hDH : B H D = 0 := by rw [hsym]; exact hD
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hD, hDH] at hle
  have e : a * (a * B H H + b * 0) + b * (a * 0 + b * B D D) = a ^ 2 * B H H + b ^ 2 * B D D := by ring
  rw [e] at hle
  have hA : 0 ≤ a ^ 2 * B H H := mul_nonneg (sq_nonneg a) hH.le
  have hB : 0 ≤ b ^ 2 * B D D := mul_nonneg (sq_nonneg b) hc.le
  rcases hab with ha | hb
  · have : 0 < a ^ 2 * B H H := mul_pos (pow_pos (abs_pos.mpr ha) 2 |>.trans_eq (by rw [sq_abs])) hH
    linarith
  · have : 0 < b ^ 2 * B D D := mul_pos (pow_pos (abs_pos.mpr hb) 2 |>.trans_eq (by rw [sq_abs])) hc
    linarith

/-- **One positive direction, subspace form.** Every subspace on which `B` is positive definite has dimension `≤ 1`. -/
theorem posDef_finrank_le_one [FiniteDimensional ℝ V] {B : LinearMap.BilinForm ℝ V} {H : V}
    (h : HodgeHyp B H) (W : Submodule ℝ V) (hW : ∀ w ∈ W, w ≠ 0 → 0 < B w w) :
    Module.finrank ℝ W ≤ 1 := by
  let f : W →ₗ[ℝ] ℝ := (B.flip H).comp W.subtype
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  have hr : Module.finrank ℝ (LinearMap.range f) ≤ 1 := by
    simpa using Submodule.finrank_le (LinearMap.range f)
  have hk : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    by_contra hne
    have hx0 : (x : V) ≠ 0 := fun h0 => hne (Subtype.ext h0)
    have hpos := hW x x.2 hx0
    have h0 : B x H = 0 := hx
    exact absurd (h x h0) (not_le.mpr hpos)
  rw [hk, finrank_bot] at hrn
  omega

/-- `span {H}` is a positive-definite line. -/
theorem span_posDef {B : LinearMap.BilinForm ℝ V} {H : V} (hH : 0 < B H H) :
    (∀ w ∈ Submodule.span ℝ {H}, w ≠ 0 → 0 < B w w) ∧ Module.finrank ℝ (Submodule.span ℝ {H}) = 1 := by
  have hH0 : H ≠ 0 := by rintro rfl; simp at hH
  refine ⟨fun w hw hne => ?_, finrank_span_singleton hH0⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
  have ha : a ≠ 0 := by rintro rfl; simp at hne
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  have : 0 < a * a := mul_self_pos.mpr ha
  have : 0 < a * a * B H H := mul_pos this hH
  linarith [show a * (a * B H H) = a * a * B H H by ring]

/-- **Abstract Hodge index theorem.** `B H H > 0` and no positive class in `H⊥` ⟹ `B` is negative semidefinite on
`H⊥`, the Hodge inequality holds, and the maximal dimension of a positive-definite subspace is exactly `1`. -/
theorem hodge_index_abstract [FiniteDimensional ℝ V] {B : LinearMap.BilinForm ℝ V} {H : V}
    (hsym : ∀ x y, B x y = B y x) (hH : 0 < B H H) (h : ¬ ∃ D : V, B D H = 0 ∧ 0 < B D D) :
    (∀ D, B D H = 0 → B D D ≤ 0) ∧ (∀ D, B D D * B H H ≤ B D H ^ 2) ∧
      (∀ W : Submodule ℝ V, (∀ w ∈ W, w ≠ 0 → 0 < B w w) → Module.finrank ℝ W ≤ 1) ∧
      (∃ W : Submodule ℝ V, (∀ w ∈ W, w ≠ 0 → 0 < B w w) ∧ Module.finrank ℝ W = 1) := by
  have hh := (hodgeHyp_iff_not_exists B H).mpr h
  exact ⟨hh, hodge_inequality hsym hH hh, fun W hW => posDef_finrank_le_one hh W hW,
    ⟨_, span_posDef hH⟩⟩

end Abstract

/-! ## §2  The dictionary with the sealed photon split

`B = −A₀`, `H = x₀ = A₀⁻¹ c` (the photon / pole direction), `B(H,H) = −R > 0`, `H⊥_B = c⊥` (pole-moment-free classes).
Hodge hypothesis = photon-free positivity; "one positive direction of `B`" = "`A₀` has at most one negative
direction" = the right side of the sealed `RH.ConnectWeil.pfSpan_iff_index_le_one`. -/

section Dictionary

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The sign-flipped form `B(u, v) = −⟨u, A₀ v⟩`. -/
noncomputable def negForm (A₀ : Matrix n n ℝ) : LinearMap.BilinForm ℝ (n → ℝ) := -(Matrix.toBilin' A₀)

theorem negForm_apply (A₀ : Matrix n n ℝ) (u v : n → ℝ) : negForm A₀ u v = -(u ⬝ᵥ (A₀ *ᵥ v)) := by
  simp [negForm, Matrix.toBilin'_apply']

theorem negForm_symm (A₀ : Matrix n n ℝ) (hsym : A₀ᵀ = A₀) (u v : n → ℝ) :
    negForm A₀ u v = negForm A₀ v u := by
  rw [negForm_apply, negForm_apply, dotProduct_mulVec, ← mulVec_transpose, hsym, dotProduct_comm]

theorem negForm_photon (A₀ : Matrix n n ℝ) (c x₀ : n → ℝ) (hx : A₀ *ᵥ x₀ = c) :
    negForm A₀ x₀ x₀ = -(c ⬝ᵥ x₀) := by
  rw [negForm_apply, hx, dotProduct_comm]

/-- Photon-free positivity of `A₀` is the Hodge hypothesis for `(−A₀, x₀)`. (No symmetry needed.) -/
theorem photonFree_iff_hodgeHyp (A₀ : Matrix n n ℝ) (c x₀ : n → ℝ) (hx : A₀ *ᵥ x₀ = c) :
    (∀ w : n → ℝ, c ⬝ᵥ w = 0 → 0 ≤ w ⬝ᵥ (A₀ *ᵥ w)) ↔ HodgeHyp (negForm A₀) x₀ := by
  have key : ∀ w, negForm A₀ w x₀ = -(c ⬝ᵥ w) := fun w => by
    rw [negForm_apply, hx, dotProduct_comm]
  constructor
  · intro h D hD
    rw [key, neg_eq_zero] at hD
    rw [negForm_apply]
    linarith [h D hD]
  · intro h w hw
    have := h w (by rw [key, hw, neg_zero])
    rw [negForm_apply] at this
    linarith

/-- Hodge ⟹ index `≤ 1`: photon-free positivity gives the right side of `pfSpan_iff_index_le_one`
(for every `A₀`; no symmetry or sign of `R` needed). -/
theorem index_le_one_of_photonFree (A₀ : Matrix n n ℝ) (c x₀ : n → ℝ) (hx : A₀ *ᵥ x₀ = c)
    (hpf : ∀ w : n → ℝ, c ⬝ᵥ w = 0 → 0 ≤ w ⬝ᵥ (A₀ *ᵥ w)) (u w : n → ℝ) :
    ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ 0 ≤ (a • u + b • w) ⬝ᵥ (A₀ *ᵥ (a • u + b • w)) := by
  obtain ⟨a, b, hab, hle⟩ := hodge_two_vectors ((photonFree_iff_hodgeHyp A₀ c x₀ hx).mp hpf) u w
  refine ⟨a, b, hab, ?_⟩
  rw [negForm_apply] at hle
  linarith

omit [DecidableEq n] in
/-- Index `≤ 1` ⟹ photon-free, through the **sealed** `RH.Thesis.PhotonSplit.photon_split` (`t = 0`):
`Q(a x₀ + b w) = a² R + b² Q(w)` for `w ⟂ c`. -/
theorem photonFree_of_index_le_one (A₀ : Matrix n n ℝ) (hsym : A₀ᵀ = A₀) (c x₀ : n → ℝ)
    (hx : A₀ *ᵥ x₀ = c) (hR : c ⬝ᵥ x₀ < 0)
    (hidx : ∀ u w : n → ℝ, ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      0 ≤ (a • u + b • w) ⬝ᵥ (A₀ *ᵥ (a • u + b • w))) :
    ∀ w : n → ℝ, c ⬝ᵥ w = 0 → 0 ≤ w ⬝ᵥ (A₀ *ᵥ w) := by
  intro w hw
  by_contra hneg
  push Not at hneg
  obtain ⟨a, b, hab, hle⟩ := hidx x₀ w
  have hbw : c ⬝ᵥ (b • w) = 0 := by rw [dotProduct_smul, hw, smul_zero]
  have e := RH.Thesis.PhotonSplit.photon_split A₀ hsym c x₀ hx 0 a (b • w) hbw
  have eb : (b • w) ⬝ᵥ (A₀ *ᵥ (b • w)) = b ^ 2 * (w ⬝ᵥ (A₀ *ᵥ w)) := by
    simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
  rw [eb] at e
  have e' : (a • x₀ + b • w) ⬝ᵥ (A₀ *ᵥ (a • x₀ + b • w)) =
      a ^ 2 * (c ⬝ᵥ x₀) + b ^ 2 * (w ⬝ᵥ (A₀ *ᵥ w)) := by linarith
  rw [e'] at hle
  have h1 : a ^ 2 * (c ⬝ᵥ x₀) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) hR.le
  have h2 : b ^ 2 * (w ⬝ᵥ (A₀ *ᵥ w)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b) hneg.le
  rcases hab with ha | hb
  · have : a ^ 2 * (c ⬝ᵥ x₀) < 0 := mul_neg_of_pos_of_neg (by positivity) hR
    linarith
  · have : b ^ 2 * (w ⬝ᵥ (A₀ *ᵥ w)) < 0 := mul_neg_of_pos_of_neg (by positivity) hneg
    linarith

/-- **The dictionary.** For symmetric `A₀` with `A₀ x₀ = c`, `R = ⟨c, x₀⟩ < 0`: the Hodge hypothesis for `(−A₀, x₀)`
⟺ `A₀` has no two-dimensional negative subspace (the matrix form of "one exceptional direction"). -/
theorem hodgeHyp_iff_index_le_one (A₀ : Matrix n n ℝ) (hsym : A₀ᵀ = A₀) (c x₀ : n → ℝ)
    (hx : A₀ *ᵥ x₀ = c) (hR : c ⬝ᵥ x₀ < 0) :
    HodgeHyp (negForm A₀) x₀ ↔ ∀ u w : n → ℝ, ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      0 ≤ (a • u + b • w) ⬝ᵥ (A₀ *ᵥ (a • u + b • w)) := by
  rw [← photonFree_iff_hodgeHyp A₀ c x₀ hx]
  exact ⟨fun h => index_le_one_of_photonFree A₀ c x₀ hx h,
    photonFree_of_index_le_one A₀ hsym c x₀ hx hR⟩

/-- With `R < 0`, `B = −A₀` has `B(H,H) > 0` at `H = x₀`: the photon is Hodge's ample class. -/
theorem photon_is_ample_class (A₀ : Matrix n n ℝ) (c x₀ : n → ℝ) (hx : A₀ *ᵥ x₀ = c)
    (hR : c ⬝ᵥ x₀ < 0) : 0 < negForm A₀ x₀ x₀ := by
  rw [negForm_photon A₀ c x₀ hx]; linarith

/-- The full signature statement on the matrix side: photon-free positivity of symmetric `A₀` (with `R < 0`) is the
abstract Hodge index situation for `(−A₀, x₀)`, so `−A₀` has exactly one positive direction. -/
theorem photonFree_signature (A₀ : Matrix n n ℝ) (hsym : A₀ᵀ = A₀) (c x₀ : n → ℝ)
    (hx : A₀ *ᵥ x₀ = c) (hR : c ⬝ᵥ x₀ < 0)
    (hpf : ∀ w : n → ℝ, c ⬝ᵥ w = 0 → 0 ≤ w ⬝ᵥ (A₀ *ᵥ w)) :
    (∀ W : Submodule ℝ (n → ℝ), (∀ w ∈ W, w ≠ 0 → 0 < negForm A₀ w w) → Module.finrank ℝ W ≤ 1) ∧
      (∃ W : Submodule ℝ (n → ℝ), (∀ w ∈ W, w ≠ 0 → 0 < negForm A₀ w w) ∧ Module.finrank ℝ W = 1) := by
  have hh := (photonFree_iff_hodgeHyp A₀ c x₀ hx).mp hpf
  have := hodge_index_abstract (negForm_symm A₀ hsym) (photon_is_ample_class A₀ c x₀ hx hR)
    ((hodgeHyp_iff_not_exists _ _).mp hh)
  exact ⟨this.2.2.1, this.2.2.2⟩

open RH.Thesis RH.ConnectWeil

/-- The sealed `PFMat` (photon-free positivity of the Weil Gram matrix) **is** the Hodge hypothesis for
`(−gram x φ, x₀)`. -/
theorem pfMat_iff_hodgeHyp {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ℝ) (φ : ι → ℝ → ℝ) (x₀ : ι → ℝ)
    (hx : gram x φ *ᵥ x₀ = poleVec φ) :
    PFMat x φ ↔ HodgeHyp (negForm (gram x φ)) x₀ :=
  photonFree_iff_hodgeHyp (gram x φ) (poleVec φ) x₀ hx

/-- Photon-free Weil positivity on a window span (`PFSpan`) is the Hodge hypothesis for `(−gram, x₀)`
(sealed `pfSpan_iff_pfMat`). -/
theorem pfSpan_iff_hodgeHyp {ι : Type*} [Fintype ι] [DecidableEq ι] {y : ℝ} {φ : ι → ℝ → ℝ}
    (hφ : ∀ i, IsWindow y (φ i)) (hA : ArchInt φ) (x : ℝ) (x₀ : ι → ℝ)
    (hx : gram x φ *ᵥ x₀ = poleVec φ) :
    PFSpan x φ ↔ HodgeHyp (negForm (gram x φ)) x₀ :=
  (pfSpan_iff_pfMat hφ hA x).trans (pfMat_iff_hodgeHyp x φ x₀ hx)

/-- On the Weil Gram matrix (with `R < 0`): Hodge hypothesis ⟺ one exceptional direction, composed from the sealed
`pfSpan_iff_pfMat` and `pfSpan_iff_index_le_one` (no symmetry of `gram` needed). -/
theorem weil_hodgeHyp_iff_index_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] {y : ℝ} {φ : ι → ℝ → ℝ}
    (hφ : ∀ i, IsWindow y (φ i)) (hA : ArchInt φ) (x : ℝ) (x₀ : ι → ℝ)
    (hx : gram x φ *ᵥ x₀ = poleVec φ) (hR : poleVec φ ⬝ᵥ x₀ < 0) :
    HodgeHyp (negForm (gram x φ)) x₀ ↔ ∀ u w : ι → ℝ, ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      0 ≤ (a • u + b • w) ⬝ᵥ (gram x φ *ᵥ (a • u + b • w)) :=
  (pfSpan_iff_hodgeHyp hφ hA x x₀ hx).symm.trans (pfSpan_iff_index_le_one hφ x x₀ hx hR)

end Dictionary

/-! ## §3  Hodge index for surfaces, from the Seshadri facts

`SeshadriSurface` abstracts the types of `OAI.MaximalSeshadri.Geometry` for one surface `S`: line bundles
`LineBundle S.scheme`, `LineBundle.tensor`, `LineBundle.pow`, `LineBundle.IsAmple`, "has a nonzero section"
(`∃ s : O S.scheme ⟶ M.sheaf, s ≠ 0`), `mixedEuler S`, `selfIntersection S`. Each field of `SeshadriFacts` is the
statement of the Seshadri theorem of the same name, with those types abstracted (file in the field's comment). The one
extra input, `HasDuals`, is not in Seshadri: for every `M` a line bundle `M'` with `(M.tensor M').sheaf ≅ O S.scheme`,
which gives `mixedEuler S P (M.tensor M') = 0` by `eulerCharacteristic_iso` (Model.lean). -/

section Surface

/-- The data of one smooth projective complex surface, as Seshadri sees it. -/
structure SeshadriSurface (LB : Type*) where
  tensor : LB → LB → LB
  pow : LB → ℕ → LB
  IsAmple : LB → Prop
  /-- `∃ s : O S.scheme ⟶ M.sheaf, s ≠ 0` -/
  HasSection : LB → Prop
  mixedEuler : LB → LB → ℤ
  selfIntersection : LB → ℤ

variable {LB : Type*}

/-- The Seshadri theorems used (all proved, with no sorries, in OpenAI's v4.34.1 development). -/
structure SeshadriFacts (S : SeshadriSurface LB) : Prop where
  /-- `Intersection/BivariateSurfaceEuler.lean` -/
  mixedEuler_self : ∀ L, S.mixedEuler L L = S.selfIntersection L
  /-- `Intersection/CurveIdealDegree.lean` -/
  mixedEuler_comm : ∀ L M, S.mixedEuler L M = S.mixedEuler M L
  /-- `Intersection/IntersectionBilinear.lean` -/
  mixedEuler_tensor_right_general : ∀ A, S.IsAmple A → ∀ M N P,
    S.mixedEuler M (S.tensor N P) = S.mixedEuler M N + S.mixedEuler M P
  /-- `Intersection/IntersectionBilinear.lean` -/
  mixedEuler_tensor_left_general : ∀ A, S.IsAmple A → ∀ M N P,
    S.mixedEuler (S.tensor M N) P = S.mixedEuler M P + S.mixedEuler N P
  /-- `Intersection/IntersectionBilinear.lean` -/
  mixedEuler_pow_right_general : ∀ A, S.IsAmple A → ∀ M N (n : ℕ),
    S.mixedEuler M (S.pow N n) = (n : ℤ) * S.mixedEuler M N
  /-- `Intersection/IntersectionBilinear.lean` -/
  mixedEuler_pow_left_general : ∀ A, S.IsAmple A → ∀ M N (n : ℕ),
    S.mixedEuler (S.pow M n) N = (n : ℤ) * S.mixedEuler M N
  /-- `Geometry/AmpleFromCover.lean` (`LineBundle.exists_ample_twist`) -/
  exists_ample_twist : ∀ L M, S.IsAmple L → ∃ d : ℕ, 0 < d ∧ S.IsAmple (S.tensor (S.pow L d) M)
  /-- `Intersection/PositiveSquareEffectivity.lean` (`Surface.positive_square_eventually_effective`) -/
  positive_square_eventually_effective : ∀ L, S.IsAmple L → ∀ M, 0 < S.selfIntersection M →
    0 ≤ S.mixedEuler L M → ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → S.HasSection (S.pow M n)
  /-- `Intersection/EffectiveDegree.lean` (`Surface.effective_mixed_nonneg`) -/
  effective_mixed_nonneg : ∀ L, S.IsAmple L → ∀ M, S.HasSection M → 0 ≤ S.mixedEuler L M
  /-- `Intersection/SurfacePositiveSquare.lean` (`Surface.selfIntersection_pos`) -/
  selfIntersection_pos : ∀ L, S.IsAmple L → 0 < S.selfIntersection L

/-- Not in Seshadri: every line bundle has a dual (`M ⊗ M' ≅ O`), seen numerically. -/
def HasDuals (S : SeshadriSurface LB) : Prop :=
  ∀ M, ∃ M', ∀ P, S.mixedEuler P (S.tensor M M') = 0

variable {S : SeshadriSurface LB}

/-- **Hodge index for surfaces (on Pic).** For `H` ample, `D·H = 0 ⟹ D² ≤ 0`.
Proof: if `D² > 0`, positive-square effectivity makes `D^N` effective; the dual `D'` has `D·D' = −D²`; the twist
`L = H^d ⊗ D'` is ample with `L·D = −D² < 0`, contradicting effective-degree nonnegativity `0 ≤ L·D^N`. -/
theorem hodge_index_surface (hS : SeshadriFacts S) (hD : HasDuals S) (H : LB) (hH : S.IsAmple H)
    (M : LB) (hM : S.mixedEuler H M = 0) : S.selfIntersection M ≤ 0 := by
  by_contra hpos
  push Not at hpos
  obtain ⟨M', hM'⟩ := hD M
  have h1 : S.mixedEuler M M' = -S.selfIntersection M := by
    have := hM' M
    rw [hS.mixedEuler_tensor_right_general H hH, hS.mixedEuler_self] at this
    linarith
  obtain ⟨d, -, hL⟩ := hS.exists_ample_twist H M' hH
  have hLM : S.mixedEuler (S.tensor (S.pow H d) M') M = -S.selfIntersection M := by
    rw [hS.mixedEuler_tensor_left_general H hH, hS.mixedEuler_pow_left_general H hH, hM,
      hS.mixedEuler_comm M' M, h1]
    ring
  obtain ⟨N, hN, hsec⟩ := hS.positive_square_eventually_effective H hH M hpos hM.ge
  have h0 := hS.effective_mixed_nonneg _ hL _ (hsec N le_rfl)
  rw [hS.mixedEuler_pow_right_general H hH, hLM] at h0
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  have : 0 < (N : ℤ) * S.selfIntersection M := mul_pos hN' hpos
  linarith

/-- Multiples, with duals: for every integer `a` some line bundle is numerically `a · U`. -/
theorem exists_smul (hS : SeshadriFacts S) (hD : HasDuals S) (H : LB) (hH : S.IsAmple H) (U : LB)
    (a : ℤ) : ∃ N, ∀ P, S.mixedEuler P N = a * S.mixedEuler P U := by
  rcases le_or_gt 0 a with ha | ha
  · refine ⟨S.pow U a.toNat, fun P => ?_⟩
    rw [hS.mixedEuler_pow_right_general H hH, Int.toNat_of_nonneg ha]
  · obtain ⟨U', hU'⟩ := hD U
    refine ⟨S.pow U' (-a).toNat, fun P => ?_⟩
    have := hU' P
    rw [hS.mixedEuler_tensor_right_general H hH] at this
    rw [hS.mixedEuler_pow_right_general H hH, Int.toNat_of_nonneg (by linarith)]
    linear_combination (-a) * this

/-- Integer combinations, with duals: some line bundle is numerically `a · U + b · W`. -/
theorem exists_combo (hS : SeshadriFacts S) (hD : HasDuals S) (H : LB) (hH : S.IsAmple H) (U W : LB)
    (a b : ℤ) : ∃ N, ∀ P, S.mixedEuler P N = a * S.mixedEuler P U + b * S.mixedEuler P W := by
  obtain ⟨N₁, h₁⟩ := exists_smul hS hD H hH U a
  obtain ⟨N₂, h₂⟩ := exists_smul hS hD H hH W b
  exact ⟨S.tensor N₁ N₂, fun P => by rw [hS.mixedEuler_tensor_right_general H hH, h₁, h₂]⟩

/-- The square of a realized combination. -/
theorem self_of_combo (hS : SeshadriFacts S) {U W N : LB} {a b : ℤ}
    (hN : ∀ P, S.mixedEuler P N = a * S.mixedEuler P U + b * S.mixedEuler P W) :
    S.selfIntersection N = a ^ 2 * S.selfIntersection U + 2 * a * b * S.mixedEuler U W +
      b ^ 2 * S.selfIntersection W := by
  rw [← hS.mixedEuler_self N, hN N, hS.mixedEuler_comm N U, hS.mixedEuler_comm N W, hN U, hN W,
    hS.mixedEuler_self U, hS.mixedEuler_self W, hS.mixedEuler_comm W U]
  ring

/-- **Hodge inequality on Pic**: `D² · H² ≤ (D·H)²` for every line bundle `D`. -/
theorem hodge_inequality_surface (hS : SeshadriFacts S) (hD : HasDuals S) (H : LB) (hH : S.IsAmple H)
    (M : LB) : S.selfIntersection M * S.selfIntersection H ≤ S.mixedEuler H M ^ 2 := by
  have hh := hS.selfIntersection_pos H hH
  obtain ⟨N, hN⟩ := exists_combo hS hD H hH M H (S.selfIntersection H) (-S.mixedEuler H M)
  have hperp : S.mixedEuler H N = 0 := by
    rw [hN H, hS.mixedEuler_self H]; ring
  have key := hodge_index_surface hS hD H hH N hperp
  rw [self_of_combo hS hN, hS.mixedEuler_comm M H] at key
  have e : S.selfIntersection H * (S.selfIntersection M * S.selfIntersection H - S.mixedEuler H M ^ 2) =
      S.selfIntersection H ^ 2 * S.selfIntersection M +
        2 * S.selfIntersection H * -S.mixedEuler H M * S.mixedEuler H M +
        (-S.mixedEuler H M) ^ 2 * S.selfIntersection H := by ring
  by_contra hc
  push Not at hc
  have : 0 < S.selfIntersection H *
      (S.selfIntersection M * S.selfIntersection H - S.mixedEuler H M ^ 2) := mul_pos hh (by linarith)
  linarith

/-- **One positive direction on Pic, two-class form**: for any two line bundles `U, W` there are integers `a, b`, not
both zero, with `(aU + bW)² ≤ 0`. -/
theorem hodge_two_classes_surface (hS : SeshadriFacts S) (hD : HasDuals S) (H : LB) (hH : S.IsAmple H)
    (U W : LB) : ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧
      a ^ 2 * S.selfIntersection U + 2 * a * b * S.mixedEuler U W + b ^ 2 * S.selfIntersection W ≤ 0 := by
  by_cases hw : S.mixedEuler H W = 0
  · refine ⟨0, 1, Or.inr one_ne_zero, ?_⟩
    have := hodge_index_surface hS hD H hH W hw
    simpa using this
  · obtain ⟨N, hN⟩ := exists_combo hS hD H hH U W (S.mixedEuler H W) (-S.mixedEuler H U)
    refine ⟨S.mixedEuler H W, -S.mixedEuler H U, Or.inl hw, ?_⟩
    rw [← self_of_combo hS hN]
    exact hodge_index_surface hS hD H hH N (by rw [hN H]; ring)

/-- **Negative definite modulo numerical equivalence**: `D·H = 0` and `D² = 0` force `D·E = 0` for every `E`. -/
theorem numTrivial_of_perp_sq_zero (hS : SeshadriFacts S) (hD : HasDuals S) (H : LB) (hH : S.IsAmple H)
    (D : LB) (hDH : S.mixedEuler H D = 0) (hDD : S.selfIntersection D = 0) (E : LB) :
    S.mixedEuler D E = 0 := by
  have hh := hS.selfIntersection_pos H hH
  -- `E' = H²·E − (E·H)·H` is orthogonal to `H`
  obtain ⟨E', hE'⟩ := exists_combo hS hD H hH E H (S.selfIntersection H) (-S.mixedEuler H E)
  have hDE' : S.mixedEuler D E' = S.selfIntersection H * S.mixedEuler D E := by
    rw [hE' D, hS.mixedEuler_comm D H, hDH]; ring
  set x := S.mixedEuler D E' with hx
  set c := S.selfIntersection E' with hc
  -- for every integer `t`, `(t D + E')·H = 0`, so `(t D + E')² = 2 t x + c ≤ 0`
  have hle : ∀ t : ℤ, 2 * t * x + c ≤ 0 := by
    intro t
    obtain ⟨N, hN⟩ := exists_combo hS hD H hH D E' t 1
    have hperp : S.mixedEuler H N = 0 := by
      rw [hN H, hDH, hE' H, hS.mixedEuler_self H]; ring
    have := hodge_index_surface hS hD H hH N hperp
    rw [self_of_combo hS hN, hDD] at this
    linarith
  have hx0 : x = 0 := by
    by_contra hne
    have h1 := hle (x * (|c| + 1))
    have hxx : 0 < x * x := mul_self_pos.mpr hne
    have hc1 : -c ≤ |c| := neg_le_abs c
    have : 2 * (x * (|c| + 1)) * x + c = 2 * (x * x) * (|c| + 1) + c := by ring
    rw [this] at h1
    have h2 : 2 * (|c| + 1) ≤ 2 * (x * x) * (|c| + 1) := by
      have : 1 ≤ x * x := hxx
      nlinarith [abs_nonneg c]
    linarith [abs_nonneg c]
  rw [hx0] at hDE'
  rcases mul_eq_zero.mp hDE'.symm with h | h
  · exact absurd h hh.ne'
  · exact h

/-- **Hodge index theorem for surfaces (numerical form).** For `H` ample: `H² > 0`; the form is negative semidefinite
on `H⊥`; the Hodge inequality holds; and on `H⊥` it is negative definite modulo numerical equivalence. -/
theorem hodge_index_theorem_surface (hS : SeshadriFacts S) (hD : HasDuals S) (H : LB) (hH : S.IsAmple H) :
    0 < S.selfIntersection H ∧
      (∀ D, S.mixedEuler H D = 0 → S.selfIntersection D ≤ 0) ∧
      (∀ D, S.selfIntersection D * S.selfIntersection H ≤ S.mixedEuler H D ^ 2) ∧
      (∀ D, S.mixedEuler H D = 0 → S.selfIntersection D = 0 → ∀ E, S.mixedEuler D E = 0) :=
  ⟨hS.selfIntersection_pos H hH, hodge_index_surface hS hD H hH, hodge_inequality_surface hS hD H hH,
    numTrivial_of_perp_sq_zero hS hD H hH⟩

end Surface

end RH.Hodge
