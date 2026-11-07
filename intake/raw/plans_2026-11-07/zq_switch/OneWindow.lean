import Definitions.Def_RH_ConnectWeil
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# OneWindow: widening by one window is one exact Schur-complement test

Tom: "keep digging into this and fucking try" (the switch's exact local step, carried to the window form).

The Z-in-Q switch changes the space by an exact local amount at each new prime. The window form's analogue is the widening of
`widen_core`: `weilForm n` is unchanged (`weilForm_succ_eq`, `gram_succ`) and only the span grows, and `widen_core` at `n` is
photon-free positivity of the Weil Gram matrix `A₀` for every finite family of level-`(n+1)` windows
(`RH.ConnectWeil.widenCore_iff_allSpans_all`). This file proves that adding one window changes photon-free positivity by exactly
two numbers: the Schur complement `s = d - wᵀA₀w` of the new window and its pole defect `δ = c_new - c·w`, with `w` the
Galerkin representer (`A₀ w = b`). For `δ ≠ 0` the test is `uᵀA₀u + (s/δ²)(c·u)² ≥ 0` on the old span; for `δ = 0` it is old
positivity and `s ≥ 0`; a photon in the old span forces `s > 0`. The Weil Gram matrix is symmetric for windows (`gram_symm`),
so `pfMat_option_iff` states this for `PFMat` itself. Nothing here decides the sign of `s` or the size of `s/δ²`.

Intake (not built). Compile: `lake env lean intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean`.
Checked with the lean-lsp `lean_run_code` and `lake env lean` at the pin: every theorem below depends on at most
`[propext, Classical.choice, Quot.sound]`.
-/

open Matrix MeasureTheory

namespace RH.ZQSwitch.OneWindow
variable {ι : Type*} [Fintype ι]

/-- For a matrix on `Option ι` (old windows `some i`, one new window `none`) with `G none (some i) = G (some i) none`, the quadratic form splits as the old block, twice the cross term, and the new diagonal entry. -/
theorem quad_option (G : Matrix (Option ι) (Option ι) ℝ) (hG : ∀ i, G none (some i) = G (some i) none)
    (f : Option ι → ℝ) :
    f ⬝ᵥ (G *ᵥ f) = (fun i => f (some i)) ⬝ᵥ ((G.submatrix some some) *ᵥ (fun i => f (some i)))
      + 2 * f none * (∑ i, f (some i) * G (some i) none) + f none ^ 2 * G none none := by
  simp only [dotProduct, mulVec, Fintype.sum_option, submatrix_apply, hG]
  have e1 : ∑ x, f (some x) * (G (some x) none * f none + ∑ y, G (some x) (some y) * f (some y))
      = f none * ∑ x, f (some x) * G (some x) none + ∑ x, f (some x) * ∑ y, G (some x) (some y) * f (some y) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have e2 : f none * (G none none * f none + ∑ y, G (some y) none * f (some y))
      = f none ^ 2 * G none none + f none * ∑ y, f (some y) * G (some y) none := by
    rw [show ∑ y, G (some y) none * f (some y) = ∑ y, f (some y) * G (some y) none from
      Finset.sum_congr rfl fun _ _ => by ring]
    ring
  rw [e1, e2]; ring

/-- For a symmetric matrix, `u ⬝ᵥ A w = w ⬝ᵥ A u`. -/
theorem dot_mulVec_symm {A : Matrix ι ι ℝ} (hA : A.IsSymm) (u w : ι → ℝ) :
    u ⬝ᵥ (A *ᵥ w) = w ⬝ᵥ (A *ᵥ u) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq, dotProduct_comm]

/-- Photon-free positivity of a matrix form: `G` is nonnegative on the orthogonal of the pole vector `c`. For the Weil Gram matrix this is `RH.ConnectWeil.PFMat`. -/
def PFM {κ : Type*} [Fintype κ] (G : Matrix κ κ ℝ) (c : κ → ℝ) : Prop :=
  ∀ f : κ → ℝ, c ⬝ᵥ f = 0 → 0 ≤ f ⬝ᵥ (G *ᵥ f)

/-- The Galerkin-shifted coordinates: `none ↦ t`, `some i ↦ u i - t * w i`. -/
def shiftVec (u w : ι → ℝ) (t : ℝ) : Option ι → ℝ := fun o => Option.elim o t (fun i => u i - t * w i)

/-- With `w` the Galerkin representer of the new window (`A w = b`, `A` the old block, `b` the cross column), the form in shifted coordinates is `uᵀAu + t² s`, `s = d - wᵀAw` the Schur complement of the new window. -/
theorem quad_shift (G : Matrix (Option ι) (Option ι) ℝ) (hG : ∀ i, G none (some i) = G (some i) none)
    (hA : (G.submatrix some some).IsSymm) (w : ι → ℝ)
    (hw : (G.submatrix some some) *ᵥ w = fun i => G (some i) none) (u : ι → ℝ) (t : ℝ) :
    shiftVec u w t ⬝ᵥ (G *ᵥ shiftVec u w t)
      = u ⬝ᵥ ((G.submatrix some some) *ᵥ u) + t ^ 2 * (G none none - w ⬝ᵥ ((G.submatrix some some) *ᵥ w)) := by
  rw [quad_option G hG]
  simp only [shiftVec, Option.elim]
  set A := G.submatrix some some
  have hb : (∑ i, (u i - t * w i) * G (some i) none) = u ⬝ᵥ (A *ᵥ w) - t * (w ⬝ᵥ (A *ᵥ w)) := by
    rw [hw]; simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hq : (fun i => u i - t * w i) = u - t • w := by funext i; simp
  rw [hb, hq]
  simp only [mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [dot_mulVec_symm hA w u]; ring

/-- In shifted coordinates the pole functional is `c'·u + t δ`, `δ = c_new - c'·w` the pole defect of the new window. -/
theorem pole_shift (c : Option ι → ℝ) (u w : ι → ℝ) (t : ℝ) :
    c ⬝ᵥ shiftVec u w t = (fun i => c (some i)) ⬝ᵥ u + t * (c none - (fun i => c (some i)) ⬝ᵥ w) := by
  simp only [dotProduct, shiftVec, Fintype.sum_option, Option.elim, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  have : ∑ x, c (some x) * (t * w x) = ∑ x, t * (c (some x) * w x) := Finset.sum_congr rfl fun _ _ => by ring
  rw [this]; ring

omit [Fintype ι] in
/-- Every vector on `Option ι` is a shifted vector. -/
theorem shiftVec_surj (f : Option ι → ℝ) (w : ι → ℝ) :
    shiftVec (fun i => f (some i) + f none * w i) w (f none) = f := by
  funext o; cases o <;> simp [shiftVec]

/-- **Exact one-window criterion.** Adding one window to a span: photon-free positivity of the enlarged Gram form is equivalent to `0 ≤ uᵀAu + t² s` on the hyperplane `c'·u + t δ = 0`, with `s` the Schur complement and `δ` the pole defect. This is the window analogue of the switch's exact local change: the whole effect of one new window is the pair `(s, δ)`. -/
theorem pfm_option_iff (G : Matrix (Option ι) (Option ι) ℝ) (c : Option ι → ℝ)
    (hG : ∀ i, G none (some i) = G (some i) none) (hA : (G.submatrix some some).IsSymm) (w : ι → ℝ)
    (hw : (G.submatrix some some) *ᵥ w = fun i => G (some i) none) :
    PFM G c ↔ ∀ (u : ι → ℝ) (t : ℝ), (fun i => c (some i)) ⬝ᵥ u + t * (c none - (fun i => c (some i)) ⬝ᵥ w) = 0 →
      0 ≤ u ⬝ᵥ ((G.submatrix some some) *ᵥ u) + t ^ 2 * (G none none - w ⬝ᵥ ((G.submatrix some some) *ᵥ w)) := by
  constructor
  · intro h u t hc
    have := h (shiftVec u w t) (by rw [pole_shift]; exact hc)
    rwa [quad_shift G hG hA w hw] at this
  · intro h f hf
    rw [← shiftVec_surj f w] at hf ⊢
    rw [pole_shift] at hf
    rw [quad_shift G hG hA w hw]
    exact h _ _ hf

/-- For pole defect `δ ≠ 0`, photon-free positivity after adding the window is exactly `uᵀAu + (s/δ²)(c'·u)² ≥ 0` for every old `u`: one scalar `s/δ²` against the photon depth of the old span. -/
theorem pfm_option_iff_of_delta_ne (G : Matrix (Option ι) (Option ι) ℝ) (c : Option ι → ℝ)
    (hG : ∀ i, G none (some i) = G (some i) none) (hA : (G.submatrix some some).IsSymm) (w : ι → ℝ)
    (hw : (G.submatrix some some) *ᵥ w = fun i => G (some i) none)
    (hδ : c none - (fun i => c (some i)) ⬝ᵥ w ≠ 0) :
    PFM G c ↔ ∀ u : ι → ℝ, 0 ≤ u ⬝ᵥ ((G.submatrix some some) *ᵥ u) +
      (G none none - w ⬝ᵥ ((G.submatrix some some) *ᵥ w)) / (c none - (fun i => c (some i)) ⬝ᵥ w) ^ 2 *
        ((fun i => c (some i)) ⬝ᵥ u) ^ 2 := by
  rw [pfm_option_iff G c hG hA w hw]
  set δ := c none - (fun i => c (some i)) ⬝ᵥ w
  set s := G none none - w ⬝ᵥ ((G.submatrix some some) *ᵥ w)
  set L := fun u : ι → ℝ => (fun i => c (some i)) ⬝ᵥ u
  constructor
  · intro h u
    have := h u (-(L u) / δ) (by simp only [L]; field_simp; ring)
    have e : (-(L u) / δ) ^ 2 * s = s / δ ^ 2 * (L u) ^ 2 := by field_simp
    simp only [L] at e this ⊢; linarith
  · intro h u t hut
    have ht : t = -(L u) / δ := by simp only [L]; field_simp; linarith
    have := h u
    have e : t ^ 2 * s = s / δ ^ 2 * (L u) ^ 2 := by rw [ht]; field_simp
    simp only [L] at e this ⊢; linarith

/-- For pole defect `δ = 0`, photon-free positivity after adding the window is photon-free positivity of the old span together with `s ≥ 0`. -/
theorem pfm_option_iff_of_delta_zero (G : Matrix (Option ι) (Option ι) ℝ) (c : Option ι → ℝ)
    (hG : ∀ i, G none (some i) = G (some i) none) (hA : (G.submatrix some some).IsSymm) (w : ι → ℝ)
    (hw : (G.submatrix some some) *ᵥ w = fun i => G (some i) none)
    (hδ : c none - (fun i => c (some i)) ⬝ᵥ w = 0) :
    PFM G c ↔ PFM (G.submatrix some some) (fun i => c (some i)) ∧
      0 ≤ G none none - w ⬝ᵥ ((G.submatrix some some) *ᵥ w) := by
  rw [pfm_option_iff G c hG hA w hw, hδ]
  constructor
  · intro h
    refine ⟨fun u hu => ?_, ?_⟩
    · simpa using h u 0 (by simpa using hu)
    · simpa using h 0 1 (by simp)
  · rintro ⟨h1, h2⟩ u t hut
    have := h1 u (by simpa using hut)
    nlinarith [sq_nonneg t]

/-- If the old span carries a photon (`u₀ᵀAu₀ < 0`) and `δ ≠ 0`, photon-free positivity after adding the window forces a strictly positive Schur complement `s > 0`. -/
theorem schur_pos_of_photon (G : Matrix (Option ι) (Option ι) ℝ) (c : Option ι → ℝ)
    (hG : ∀ i, G none (some i) = G (some i) none) (hA : (G.submatrix some some).IsSymm) (w : ι → ℝ)
    (hw : (G.submatrix some some) *ᵥ w = fun i => G (some i) none)
    (hδ : c none - (fun i => c (some i)) ⬝ᵥ w ≠ 0) (hPF : PFM G c)
    (u₀ : ι → ℝ) (hu₀ : u₀ ⬝ᵥ ((G.submatrix some some) *ᵥ u₀) < 0) :
    0 < G none none - w ⬝ᵥ ((G.submatrix some some) *ᵥ w) := by
  have h := (pfm_option_iff_of_delta_ne G c hG hA w hw hδ).1 hPF u₀
  by_contra hs; push Not at hs
  have : (G none none - w ⬝ᵥ ((G.submatrix some some) *ᵥ w)) / (c none - (fun i => c (some i)) ⬝ᵥ w) ^ 2 *
      ((fun i => c (some i)) ⬝ᵥ u₀) ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hs (sq_nonneg _)) (sq_nonneg _)
  linarith

/-- For even `g, h`, `crossAutocorr g h t = crossAutocorr h g t`. -/
theorem crossAutocorr_comm_of_even (g h : ℝ → ℝ) (hg : ∀ w, g (-w) = g w) (hh : ∀ w, h (-w) = h w) (t : ℝ) :
    RH.ConnectWeil.crossAutocorr g h t = RH.ConnectWeil.crossAutocorr h g t := by
  unfold RH.ConnectWeil.crossAutocorr
  set F : ℝ → ℝ := fun v => g (v - t) * h v
  have e1 : ∫ w, g w * h (w + t) = ∫ v, F v := by
    rw [← integral_add_right_eq_self F t]; congr 1; funext w; simp [F]
  have e2 : ∫ v, F v = ∫ v, h v * g (v + t) := by
    rw [← integral_neg_eq_self F]; congr 1; funext v
    simp only [F]
    rw [show -v - t = -(v + t) by ring, hg, hh, mul_comm]
  rw [e1, e2]

omit [Fintype ι] in
/-- The Weil Gram matrix `A₀` of a family of windows is symmetric. -/
theorem gram_symm {κ : Type*} [Fintype κ] {y : ℝ} {φ : κ → ℝ → ℝ} (hφ : ∀ i, RH.Thesis.IsWindow y (φ i)) (x : ℝ) :
    (RH.ConnectWeil.gram x φ).IsSymm := by
  ext i j
  simp only [transpose_apply, RH.ConnectWeil.gram, RH.ConnectWeil.archBilin, RH.ConnectWeil.primeBilin]
  congr 1
  · congr 2; funext τ; ring
  · congr 1; refine Finset.sum_congr rfl fun n _ => ?_
    rw [crossAutocorr_comm_of_even _ _ (hφ j).even (hφ i).even]

/-- **One window at a time, for the Weil form.** For windows `ψ` indexed by `Option ι` (a span `ψ ∘ some` and one new window
`ψ none`) and `w` the Galerkin representer of the new window in the old Gram matrix, `PFMat x ψ` (photon-free positivity of
`weilForm x` on the enlarged span) is exactly the scalar test of `pfm_option_iff`: `0 ≤ uᵀA₀u + t² s` whenever
`c·u + t δ = 0`. `widen_core` at `n` is `PFMat n` for every finite family of level-`(n+1)` windows
(`widenCore_iff_allSpans_all`), so this turns it into one Schur-complement test per added window. -/
theorem pfMat_option_iff {y : ℝ} {ψ : Option ι → ℝ → ℝ} (hψ : ∀ o, RH.Thesis.IsWindow y (ψ o)) (x : ℝ)
    (w : ι → ℝ) (hw : RH.ConnectWeil.gram x (fun i => ψ (some i)) *ᵥ w = fun i => RH.ConnectWeil.gram x ψ (some i) none) :
    RH.ConnectWeil.PFMat x ψ ↔ ∀ (u : ι → ℝ) (t : ℝ),
      RH.ConnectWeil.poleVec (fun i => ψ (some i)) ⬝ᵥ u +
          t * (RH.Thesis.poleMoment (ψ none) - RH.ConnectWeil.poleVec (fun i => ψ (some i)) ⬝ᵥ w) = 0 →
        0 ≤ u ⬝ᵥ (RH.ConnectWeil.gram x (fun i => ψ (some i)) *ᵥ u) +
          t ^ 2 * (RH.ConnectWeil.gram x ψ none none - w ⬝ᵥ (RH.ConnectWeil.gram x (fun i => ψ (some i)) *ᵥ w)) := by
  have hS := gram_symm hψ x
  exact pfm_option_iff (RH.ConnectWeil.gram x ψ) (RH.ConnectWeil.poleVec ψ)
    (fun i => by rw [← hS.apply]) (gram_symm (fun i => hψ (some i)) x) w hw

end RH.ZQSwitch.OneWindow
