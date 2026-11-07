-- VENDORED from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane): the module laid out at Gate A as Plans.Nov07.OneWindow, minus the
-- declarations frozen in ['Def_RH_ZQSwitch_OneWindow'], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit46. Do not edit; regenerate.
import Definitions.Def_RH_ConnectWeil
import Theorems.Thm_RH_ConnectWeil_weilForm_combo_all
import Theorems.Thm_RH_ConnectWeil_widenCore_iff_allSpans_all
import Mathlib.LinearAlgebra.Dual.Lemmas
import Theorems.Thm_RH_Thesis_TheSwing_stability_iff_rh
import Theorems.Thm_RH_Hub_hub
import Theorems.Thm_RH_Stitch_riemannHypothesis_of_widen_core
import Theorems.Thm_RH_Stitch_TransferStep_weilForm_succ_eq
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Theorems.Thm_RH_Hammer_WeilCohnElkies_weilForm_eq_kernel_photon
import Theorems.Thm_RH_Hammer_WeilCohnElkies_integral_sq_Ex
import Theorems.Thm_RH_Hammer_WeilCohnElkies_integrableOn_sq_Ex
import Theorems.Thm_RH_Hammer_WeilCohnElkies_integrableOn_sq_Kx
import Theorems.Thm_RH_Hammer_WeilCohnElkies_integrableOn_sq_cossum
import Theorems.Thm_RH_Hammer_WeilCohnElkies_spectral_cossum_far
import Theorems.Thm_RH_Hammer_WeilCohnElkies_photon_reads_pole
import Theorems.Thm_RH_Stitch_B2_photonFree_le_two
import Vendor.Nov01.ConnectWeil
import Theorems.Thm_RH_Flips_pfMat_of_nondeg_dilation
import Theorems.Thm_RH_Flips_pdOn_path_iff
import Theorems.Thm_RH_Flips_isWindow_dilFam
import Theorems.Thm_RH_Flips_isWindow_undilate
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Definitions.Def_RH_ZQSwitch_OneWindow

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
so `pfMat_option_iff` states this for `PFMat` itself. With the old span's photon `x₀` (`A₀x₀ = c`, energy `R = c·x₀`, the
quantity of `pfSpan_iff_index_le_one`), the threshold is exactly `-1/R` (`deep_iff`), the step is the single sign condition
`0 ≤ R (R s + δ²)` (`pfm_step_iff`), the new photon has energy `R + δ²/s` (`photon_step`), and for `s > 0` the energy only grows
(`energy_mono`). Window by window, photon-free positivity propagates while the photon energy stays negative and fails from the
first step where it turns positive (`chain_iff`, `chain_crossing`). Nothing here decides the sign of `s` or of `R` for real
windows.

Globally (`pfm_iff_energy`): photon-free positivity is "at most one negative square" when the pole vector is nonzero with a photon of
energy `≤ 0`, and `A₀ ⪰ 0` otherwise; so `widen_core` is that classification for every finite family of level-`(n+1)` windows
(`widenCore_iff_energy`). Energy `≤ 0` is what allows the one negative square; it does not by itself give positivity. Positivity of
the whole Weil form on a span with negative photon energy is photon-free positivity together with `R ≤ -1/2` (`posSpan_iff_energy`,
extending the sealed `R = -1/2` case).

With the sealed `stability_iff_rh` and `RH.Hub.hub` this gives RH itself by photon energy (`rh_iff_energy`, `mathlibRH_iff_energy`):
RH holds exactly when every finite span of windows is photon-free positive and its photon energy is positive or `≤ -1/2`, never in
`(-1/2, 0]`. So the true invariant has a margin of 1/2 that `widen_core` does not ask for, and with the margin the window-by-window
step needs no photon at all: one Schur complement of the whole Gram matrix `A₀ + 2ccᵀ` per window (`posSpan_step_iff`).

Whole-form positivity on a span with a photon of nonzero energy is photon-free positivity plus the value `R(1 + 2R)` of the form at
the single photon window (`posSpan_iff_photon_window`). At levels `1 < x ≤ 2` the photon-free part is the sealed
`photonFree_le_two`, so the base case of the margin chain is exactly the energy margin `R ≤ -1/2` of every level-2 span with
negative energy (`base_level_two_iff_energy`). Nothing here proves that margin, and no statement about photon-free windows alone
can (`photonFree_data_blind`): adding `t M₀(g) M₀(h)` to the form leaves all photon-free data unchanged and breaks the margin.

The dilation-path (flip) argument of `RH.Flips` meets the photon energy exactly: on `c^⊥` the form degenerates when the Gram matrix
is singular or the photon energy vanishes (`nondegOn_iff_energy`). So along the path from the sealed level-2 base to level `n+1`,
photon-free positivity survives while the photon energy stays off 0 (`pfMat_of_energy_dilation`); for the `n = 2` rung that is the
stretch `t ∈ [2, 3]` where the prime 2 enters (`rung_two_of_energy`). Nothing here shows the energy stays off 0.

The photon energy is a minimum: `1/R` is the minimum of the photon-free form over the pole hyperplane `{M₀ = 1}`
(`inv_energy_le`, `inv_energy_attained`); boundedness there gives photon-free positivity (`pfm_of_bddBelow`) and the bound `-2` there is
whole-form positivity (`posM_iff_ge_neg_two`). Switching on the prime 2 moves the energy by exactly `2 (log 2/√2) x₁ᵀ C₂ x₀`, `C₂` the
cross-autocorrelation at `log 2` (`energy_prime_two`), which sees only the outer collars of the windows (`crossAutocorr_eq_zero_of_sep`).

At window level the same boundedness closes the loop: if `weilForm n` is bounded below by any constant on the level-`(n+1)` windows
with pole moment 1, `widen_core` holds at `n` (`widen_core_of_bddBelow`), and RH is exactly such a bound for every `n ≥ 2`
(`rh_iff_bddBelow`). By scaling, a bound `m` is positivity of `weilForm n + (−m)M₀²`: the constant only enlarges the pole term.

The sealed magic certificates fit the same picture: a `WeilMagicP x` with photon constant `c` gives `weilForm x ≥ (2 − c) M₀²` on every
level-`x` window (`weilForm_ge_of_magicP`), so `c` bounds the photon depth of every span (`energy_le_of_magicP`: `R ≤ −1/c`), `c ≤ 2` is
whole-form positivity (`fullLevel_of_magicP`), and any `c` gives the rung.

Intake (not built). Compile: `lake env lean intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean`.
Checked with the lean-lsp `lean_run_code` and `lake env lean` at the pin: every theorem below depends on at most
`[propext, Classical.choice, Quot.sound]`.
-/

open Matrix MeasureTheory

namespace RH.ZQSwitch.OneWindow
variable {ι : Type*} [Fintype ι]

/-- For a matrix on `Option ι` (old windows `some i`, one new window `none`) with `G none (some i) = G (some i) none`, the quadratic form splits as the old block, twice the cross term, and the new diagonal entry. -/
theorem quad_option_vendored (G : Matrix (Option ι) (Option ι) ℝ) (hG : ∀ i, G none (some i) = G (some i) none)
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
theorem dot_mulVec_symm_vendored {A : Matrix ι ι ℝ} (hA : A.IsSymm) (u w : ι → ℝ) :
    u ⬝ᵥ (A *ᵥ w) = w ⬝ᵥ (A *ᵥ u) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq, dotProduct_comm]







/-- With `w` the Galerkin representer of the new window (`A w = b`, `A` the old block, `b` the cross column), the form in shifted coordinates is `uᵀAu + t² s`, `s = d - wᵀAw` the Schur complement of the new window. -/
theorem quad_shift_vendored (G : Matrix (Option ι) (Option ι) ℝ) (hG : ∀ i, G none (some i) = G (some i) none)
    (hA : (G.submatrix some some).IsSymm) (w : ι → ℝ)
    (hw : (G.submatrix some some) *ᵥ w = fun i => G (some i) none) (u : ι → ℝ) (t : ℝ) :
    shiftVec u w t ⬝ᵥ (G *ᵥ shiftVec u w t)
      = u ⬝ᵥ ((G.submatrix some some) *ᵥ u) + t ^ 2 * (G none none - w ⬝ᵥ ((G.submatrix some some) *ᵥ w)) := by
  rw [quad_option_vendored G hG]
  simp only [shiftVec, Option.elim]
  set A := G.submatrix some some
  have hb : (∑ i, (u i - t * w i) * G (some i) none) = u ⬝ᵥ (A *ᵥ w) - t * (w ⬝ᵥ (A *ᵥ w)) := by
    rw [hw]; simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hq : (fun i => u i - t * w i) = u - t • w := by funext i; simp
  rw [hb, hq]
  simp only [mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [dot_mulVec_symm_vendored hA w u]; ring

/-- In shifted coordinates the pole functional is `c'·u + t δ`, `δ = c_new - c'·w` the pole defect of the new window. -/
theorem pole_shift_vendored (c : Option ι → ℝ) (u w : ι → ℝ) (t : ℝ) :
    c ⬝ᵥ shiftVec u w t = (fun i => c (some i)) ⬝ᵥ u + t * (c none - (fun i => c (some i)) ⬝ᵥ w) := by
  simp only [dotProduct, shiftVec, Fintype.sum_option, Option.elim, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  have : ∑ x, c (some x) * (t * w x) = ∑ x, t * (c (some x) * w x) := Finset.sum_congr rfl fun _ _ => by ring
  rw [this]; ring

omit [Fintype ι] in
/-- Every vector on `Option ι` is a shifted vector. -/
theorem shiftVec_surj_vendored (f : Option ι → ℝ) (w : ι → ℝ) :
    shiftVec (fun i => f (some i) + f none * w i) w (f none) = f := by
  funext o; cases o <;> simp [shiftVec]

/-- **Exact one-window criterion.** Adding one window to a span: photon-free positivity of the enlarged Gram form is equivalent to `0 ≤ uᵀAu + t² s` on the hyperplane `c'·u + t δ = 0`, with `s` the Schur complement and `δ` the pole defect. This is the window analogue of the switch's exact local change: the whole effect of one new window is the pair `(s, δ)`. -/
theorem pfm_option_iff_vendored (G : Matrix (Option ι) (Option ι) ℝ) (c : Option ι → ℝ)
    (hG : ∀ i, G none (some i) = G (some i) none) (hA : (G.submatrix some some).IsSymm) (w : ι → ℝ)
    (hw : (G.submatrix some some) *ᵥ w = fun i => G (some i) none) :
    PFM G c ↔ ∀ (u : ι → ℝ) (t : ℝ), (fun i => c (some i)) ⬝ᵥ u + t * (c none - (fun i => c (some i)) ⬝ᵥ w) = 0 →
      0 ≤ u ⬝ᵥ ((G.submatrix some some) *ᵥ u) + t ^ 2 * (G none none - w ⬝ᵥ ((G.submatrix some some) *ᵥ w)) := by
  constructor
  · intro h u t hc
    have := h (shiftVec u w t) (by rw [pole_shift_vendored]; exact hc)
    rwa [quad_shift_vendored G hG hA w hw] at this
  · intro h f hf
    rw [← shiftVec_surj_vendored f w] at hf ⊢
    rw [pole_shift_vendored] at hf
    rw [quad_shift_vendored G hG hA w hw]
    exact h _ _ hf

/-- For pole defect `δ ≠ 0`, photon-free positivity after adding the window is exactly `uᵀAu + (s/δ²)(c'·u)² ≥ 0` for every old `u`: one scalar `s/δ²` against the photon depth of the old span. -/
theorem pfm_option_iff_of_delta_ne_vendored (G : Matrix (Option ι) (Option ι) ℝ) (c : Option ι → ℝ)
    (hG : ∀ i, G none (some i) = G (some i) none) (hA : (G.submatrix some some).IsSymm) (w : ι → ℝ)
    (hw : (G.submatrix some some) *ᵥ w = fun i => G (some i) none)
    (hδ : c none - (fun i => c (some i)) ⬝ᵥ w ≠ 0) :
    PFM G c ↔ ∀ u : ι → ℝ, 0 ≤ u ⬝ᵥ ((G.submatrix some some) *ᵥ u) +
      (G none none - w ⬝ᵥ ((G.submatrix some some) *ᵥ w)) / (c none - (fun i => c (some i)) ⬝ᵥ w) ^ 2 *
        ((fun i => c (some i)) ⬝ᵥ u) ^ 2 := by
  rw [pfm_option_iff_vendored G c hG hA w hw]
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
theorem pfm_option_iff_of_delta_zero_vendored (G : Matrix (Option ι) (Option ι) ℝ) (c : Option ι → ℝ)
    (hG : ∀ i, G none (some i) = G (some i) none) (hA : (G.submatrix some some).IsSymm) (w : ι → ℝ)
    (hw : (G.submatrix some some) *ᵥ w = fun i => G (some i) none)
    (hδ : c none - (fun i => c (some i)) ⬝ᵥ w = 0) :
    PFM G c ↔ PFM (G.submatrix some some) (fun i => c (some i)) ∧
      0 ≤ G none none - w ⬝ᵥ ((G.submatrix some some) *ᵥ w) := by
  rw [pfm_option_iff_vendored G c hG hA w hw, hδ]
  constructor
  · intro h
    refine ⟨fun u hu => ?_, ?_⟩
    · simpa using h u 0 (by simpa using hu)
    · simpa using h 0 1 (by simp)
  · rintro ⟨h1, h2⟩ u t hut
    have := h1 u (by simpa using hut)
    nlinarith [sq_nonneg t]

/-- If the old span carries a photon (`u₀ᵀAu₀ < 0`) and `δ ≠ 0`, photon-free positivity after adding the window forces a strictly positive Schur complement `s > 0`. -/
theorem schur_pos_of_photon_vendored (G : Matrix (Option ι) (Option ι) ℝ) (c : Option ι → ℝ)
    (hG : ∀ i, G none (some i) = G (some i) none) (hA : (G.submatrix some some).IsSymm) (w : ι → ℝ)
    (hw : (G.submatrix some some) *ᵥ w = fun i => G (some i) none)
    (hδ : c none - (fun i => c (some i)) ⬝ᵥ w ≠ 0) (hPF : PFM G c)
    (u₀ : ι → ℝ) (hu₀ : u₀ ⬝ᵥ ((G.submatrix some some) *ᵥ u₀) < 0) :
    0 < G none none - w ⬝ᵥ ((G.submatrix some some) *ᵥ w) := by
  have h := (pfm_option_iff_of_delta_ne_vendored G c hG hA w hw hδ).1 hPF u₀
  by_contra hs; push Not at hs
  have : (G none none - w ⬝ᵥ ((G.submatrix some some) *ᵥ w)) / (c none - (fun i => c (some i)) ⬝ᵥ w) ^ 2 *
      ((fun i => c (some i)) ⬝ᵥ u₀) ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hs (sq_nonneg _)) (sq_nonneg _)
  linarith

/-- For even `g, h`, `crossAutocorr g h t = crossAutocorr h g t`. -/
theorem crossAutocorr_comm_of_even_vendored (g h : ℝ → ℝ) (hg : ∀ w, g (-w) = g w) (hh : ∀ w, h (-w) = h w) (t : ℝ) :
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
theorem gram_symm_vendored {κ : Type*} [Fintype κ] {y : ℝ} {φ : κ → ℝ → ℝ} (hφ : ∀ i, RH.Thesis.IsWindow y (φ i)) (x : ℝ) :
    (RH.ConnectWeil.gram x φ).IsSymm := by
  ext i j
  simp only [transpose_apply, RH.ConnectWeil.gram, RH.ConnectWeil.archBilin, RH.ConnectWeil.primeBilin]
  congr 1
  · congr 2; funext τ; ring
  · congr 1; refine Finset.sum_congr rfl fun n _ => ?_
    rw [crossAutocorr_comm_of_even_vendored _ _ (hφ j).even (hφ i).even]

/-- **One window at a time, for the Weil form.** For windows `ψ` indexed by `Option ι` (a span `ψ ∘ some` and one new window
`ψ none`) and `w` the Galerkin representer of the new window in the old Gram matrix, `PFMat x ψ` (photon-free positivity of
`weilForm x` on the enlarged span) is exactly the scalar test of `pfm_option_iff`: `0 ≤ uᵀA₀u + t² s` whenever
`c·u + t δ = 0`. `widen_core` at `n` is `PFMat n` for every finite family of level-`(n+1)` windows
(`widenCore_iff_allSpans_all`), so this turns it into one Schur-complement test per added window. -/
theorem pfMat_option_iff_vendored {y : ℝ} {ψ : Option ι → ℝ → ℝ} (hψ : ∀ o, RH.Thesis.IsWindow y (ψ o)) (x : ℝ)
    (w : ι → ℝ) (hw : RH.ConnectWeil.gram x (fun i => ψ (some i)) *ᵥ w = fun i => RH.ConnectWeil.gram x ψ (some i) none) :
    RH.ConnectWeil.PFMat x ψ ↔ ∀ (u : ι → ℝ) (t : ℝ),
      RH.ConnectWeil.poleVec (fun i => ψ (some i)) ⬝ᵥ u +
          t * (RH.Thesis.poleMoment (ψ none) - RH.ConnectWeil.poleVec (fun i => ψ (some i)) ⬝ᵥ w) = 0 →
        0 ≤ u ⬝ᵥ (RH.ConnectWeil.gram x (fun i => ψ (some i)) *ᵥ u) +
          t ^ 2 * (RH.ConnectWeil.gram x ψ none none - w ⬝ᵥ (RH.ConnectWeil.gram x (fun i => ψ (some i)) *ᵥ w)) := by
  have hS := gram_symm_vendored hψ x
  exact pfm_option_iff_vendored (RH.ConnectWeil.gram x ψ) (RH.ConnectWeil.poleVec ψ)
    (fun i => by rw [← hS.apply]) (gram_symm_vendored (fun i => hψ (some i)) x) w hw


/-- With a photon `x₀` of the span (`A x₀ = c`, `R = c·x₀ ≠ 0`), every `u` splits `A`-orthogonally into a photon-free part and a multiple of `x₀`: `uᵀAu = kᵀAk + (c·u)²/R`, `k = u - ((c·u)/R) x₀`. -/
theorem quad_photon_vendored {A : Matrix ι ι ℝ} (hA : A.IsSymm) (c x₀ : ι → ℝ) (hx : A *ᵥ x₀ = c)
    (hR : c ⬝ᵥ x₀ ≠ 0) (u : ι → ℝ) :
    u ⬝ᵥ (A *ᵥ u) = (u - ((c ⬝ᵥ u) / (c ⬝ᵥ x₀)) • x₀) ⬝ᵥ (A *ᵥ (u - ((c ⬝ᵥ u) / (c ⬝ᵥ x₀)) • x₀))
      + (c ⬝ᵥ u) ^ 2 / (c ⬝ᵥ x₀) := by
  set a := (c ⬝ᵥ u) / (c ⬝ᵥ x₀)
  have h1 : u ⬝ᵥ (A *ᵥ x₀) = c ⬝ᵥ u := by rw [hx, dotProduct_comm]
  have h2 : x₀ ⬝ᵥ (A *ᵥ x₀) = c ⬝ᵥ x₀ := by rw [hx, dotProduct_comm]
  have h3 : x₀ ⬝ᵥ (A *ᵥ u) = c ⬝ᵥ u := by rw [← dot_mulVec_symm_vendored hA, h1]
  simp only [mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, h1, h2, h3]
  have ha : a * (c ⬝ᵥ x₀) = c ⬝ᵥ u := by simp only [a]; field_simp
  have e : (c ⬝ᵥ u) ^ 2 / (c ⬝ᵥ x₀) = a * (c ⬝ᵥ u) := by simp only [a]; field_simp
  rw [e, ha]; ring

/-- **Photon depth.** With a photon `x₀` (`A x₀ = c`, `R = c·x₀ ≠ 0`), `uᵀAu + σ (c·u)² ≥ 0` for all `u` exactly when the span is photon-free positive and `σ ≥ -1/R`. The threshold of the one-window test is `-1/R`; for `R < 0` it is `1/|R|`. -/
theorem deep_iff_vendored {A : Matrix ι ι ℝ} (hA : A.IsSymm) (c x₀ : ι → ℝ) (hx : A *ᵥ x₀ = c)
    (hR : c ⬝ᵥ x₀ ≠ 0) (σ : ℝ) :
    (∀ u, 0 ≤ u ⬝ᵥ (A *ᵥ u) + σ * (c ⬝ᵥ u) ^ 2) ↔ PFM A c ∧ -1 / (c ⬝ᵥ x₀) ≤ σ := by
  constructor
  · intro h
    refine ⟨fun u hu => by simpa [hu] using h u, ?_⟩
    have := h x₀
    have h2 : x₀ ⬝ᵥ (A *ᵥ x₀) = c ⬝ᵥ x₀ := by rw [hx, dotProduct_comm]
    rw [h2] at this
    have hR2 : 0 < (c ⬝ᵥ x₀) ^ 2 := by positivity
    have h4 : 0 ≤ (c ⬝ᵥ x₀ + σ * (c ⬝ᵥ x₀) ^ 2) / (c ⬝ᵥ x₀) ^ 2 := div_nonneg this hR2.le
    have e : (c ⬝ᵥ x₀ + σ * (c ⬝ᵥ x₀) ^ 2) / (c ⬝ᵥ x₀) ^ 2 = σ - (-1 / (c ⬝ᵥ x₀)) := by
      field_simp; ring
    linarith
  · rintro ⟨hPF, hσ⟩ u
    rw [quad_photon_vendored hA c x₀ hx hR u]
    have hk : c ⬝ᵥ (u - ((c ⬝ᵥ u) / (c ⬝ᵥ x₀)) • x₀) = 0 := by
      simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul]; field_simp; ring
    have := hPF _ hk
    have e : (c ⬝ᵥ u) ^ 2 / (c ⬝ᵥ x₀) + σ * (c ⬝ᵥ u) ^ 2 = (c ⬝ᵥ u) ^ 2 * (σ - (-1 / (c ⬝ᵥ x₀))) := by
      field_simp; ring
    have : 0 ≤ (c ⬝ᵥ u) ^ 2 * (σ - (-1 / (c ⬝ᵥ x₀))) := mul_nonneg (sq_nonneg _) (by linarith)
    linarith

/-- **The step criterion.** With Galerkin representer `w` and old photon `x₀` (`R ≠ 0`), photon-free positivity after adding one window is old photon-free positivity together with `0 ≤ R (R s + δ²)`, `s` the Schur complement and `δ` the pole defect. One sign condition per window. -/
theorem pfm_step_iff_vendored (G : Matrix (Option ι) (Option ι) ℝ) (c : Option ι → ℝ)
    (hG : ∀ i, G none (some i) = G (some i) none) (hA : (G.submatrix some some).IsSymm) (w : ι → ℝ)
    (hw : (G.submatrix some some) *ᵥ w = fun i => G (some i) none)
    (x₀ : ι → ℝ) (hx : (G.submatrix some some) *ᵥ x₀ = fun i => c (some i))
    (hR : (fun i => c (some i)) ⬝ᵥ x₀ ≠ 0) :
    PFM G c ↔ PFM (G.submatrix some some) (fun i => c (some i)) ∧
      0 ≤ ((fun i => c (some i)) ⬝ᵥ x₀) * (((fun i => c (some i)) ⬝ᵥ x₀) *
        (G none none - w ⬝ᵥ ((G.submatrix some some) *ᵥ w)) + (c none - (fun i => c (some i)) ⬝ᵥ w) ^ 2) := by
  set R := (fun i => c (some i)) ⬝ᵥ x₀
  set s := G none none - w ⬝ᵥ ((G.submatrix some some) *ᵥ w)
  set δ := c none - (fun i => c (some i)) ⬝ᵥ w
  have hR2 : 0 < R ^ 2 := by positivity
  by_cases hδ : δ = 0
  · rw [pfm_option_iff_of_delta_zero_vendored G c hG hA w hw hδ, hδ]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by nlinarith⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      have : 0 ≤ R ^ 2 * s := by nlinarith
      by_contra hs; push Not at hs
      nlinarith [mul_neg_of_pos_of_neg hR2 hs]
  · rw [pfm_option_iff_of_delta_ne_vendored G c hG hA w hw hδ, deep_iff_vendored hA _ x₀ hx hR]
    have hδ2 : 0 < δ ^ 2 := by positivity
    have e : (s / δ ^ 2 - (-1 / R)) * (R ^ 2 * δ ^ 2) = R * (R * s + δ ^ 2) := by
      field_simp; ring
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [← e]; exact mul_nonneg (by linarith) (by positivity)
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [← e] at h2
      have := (mul_nonneg_iff_of_pos_right (by positivity : 0 < R ^ 2 * δ ^ 2)).1 h2
      linarith


/-- **Photon update.** For `s ≠ 0`, the shifted vector `(x₀ - (δ/s) w, δ/s)` is the photon of the enlarged span, and its energy is `R' = R + δ²/s`. -/
theorem photon_step_vendored (G : Matrix (Option ι) (Option ι) ℝ) (c : Option ι → ℝ)
    (hG : ∀ i, G none (some i) = G (some i) none) (hA : (G.submatrix some some).IsSymm) (w : ι → ℝ)
    (hw : (G.submatrix some some) *ᵥ w = fun i => G (some i) none)
    (x₀ : ι → ℝ) (hx : (G.submatrix some some) *ᵥ x₀ = fun i => c (some i))
    (hs : G none none - w ⬝ᵥ ((G.submatrix some some) *ᵥ w) ≠ 0) :
    G *ᵥ shiftVec x₀ w ((c none - (fun i => c (some i)) ⬝ᵥ w) / (G none none - w ⬝ᵥ ((G.submatrix some some) *ᵥ w))) = c ∧
    c ⬝ᵥ shiftVec x₀ w ((c none - (fun i => c (some i)) ⬝ᵥ w) / (G none none - w ⬝ᵥ ((G.submatrix some some) *ᵥ w)))
      = (fun i => c (some i)) ⬝ᵥ x₀ + (c none - (fun i => c (some i)) ⬝ᵥ w) ^ 2 /
          (G none none - w ⬝ᵥ ((G.submatrix some some) *ᵥ w)) := by
  set A := G.submatrix some some
  set s := G none none - w ⬝ᵥ (A *ᵥ w)
  set δ := c none - (fun i => c (some i)) ⬝ᵥ w
  set t := δ / s
  refine ⟨?_, ?_⟩
  · funext o
    cases o with
    | none =>
      simp only [mulVec, dotProduct, Fintype.sum_option, shiftVec, Option.elim, hG]
      have e1 : ∑ i, G (some i) none * (x₀ i - t * w i)
          = (A *ᵥ w) ⬝ᵥ x₀ - t * ((A *ᵥ w) ⬝ᵥ w) := by
        rw [hw]; simp only [dotProduct, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
      have e2 : (A *ᵥ w) ⬝ᵥ x₀ = (fun i => c (some i)) ⬝ᵥ w := by
        rw [dotProduct_comm, dot_mulVec_symm_vendored hA, hx, dotProduct_comm]
      have e3 : (A *ᵥ w) ⬝ᵥ w = w ⬝ᵥ (A *ᵥ w) := dotProduct_comm _ _
      rw [e1, e2, e3]
      have : t * s = δ := by simp only [t]; field_simp
      simp only [s, δ] at this
      linear_combination this
    | some j =>
      simp only [mulVec, dotProduct, Fintype.sum_option, shiftVec, Option.elim]
      have hxj := congrFun hx j
      have hwj := congrFun hw j
      simp only [mulVec, dotProduct, submatrix_apply, A] at hxj hwj
      have : ∑ i, G (some j) (some i) * (x₀ i - t * w i)
          = ∑ i, G (some j) (some i) * x₀ i - t * ∑ i, G (some j) (some i) * w i := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [this, hxj, hwj]; ring
  · rw [pole_shift_vendored]
    simp only [t]; field_simp; ring


/-- The photon energy `c·x₀` does not depend on the choice of `x₀` with `A x₀ = c` (`A` symmetric). -/
theorem energy_unique_vendored {A : Matrix ι ι ℝ} (hA : A.IsSymm) (c x y : ι → ℝ) (hx : A *ᵥ x = c) (hy : A *ᵥ y = c) :
    c ⬝ᵥ x = c ⬝ᵥ y := by
  calc c ⬝ᵥ x = (A *ᵥ y) ⬝ᵥ x := by rw [hy]
    _ = x ⬝ᵥ (A *ᵥ y) := dotProduct_comm _ _
    _ = y ⬝ᵥ (A *ᵥ x) := dot_mulVec_symm_vendored hA x y
    _ = c ⬝ᵥ y := by rw [hx, dotProduct_comm]

/-- Photon-free positivity on the enlarged span implies it on the old span. -/
theorem pfm_restrict_vendored (G : Matrix (Option ι) (Option ι) ℝ) (c : Option ι → ℝ)
    (hG : ∀ i, G none (some i) = G (some i) none) (h : PFM G c) :
    PFM (G.submatrix some some) (fun i => c (some i)) := by
  intro u hu
  have := h (fun o => Option.elim o 0 u) (by simpa [dotProduct, Fintype.sum_option] using hu)
  rw [quad_option_vendored G hG] at this
  simpa using this

/-- For a negative photon energy `R < 0` (the case of `pfSpan_iff_index_le_one`), the step criterion is `δ² ≤ |R| s`. -/
theorem pfm_step_iff_of_neg_vendored (G : Matrix (Option ι) (Option ι) ℝ) (c : Option ι → ℝ)
    (hG : ∀ i, G none (some i) = G (some i) none) (hA : (G.submatrix some some).IsSymm) (w : ι → ℝ)
    (hw : (G.submatrix some some) *ᵥ w = fun i => G (some i) none)
    (x₀ : ι → ℝ) (hx : (G.submatrix some some) *ᵥ x₀ = fun i => c (some i))
    (hR : (fun i => c (some i)) ⬝ᵥ x₀ < 0) :
    PFM G c ↔ PFM (G.submatrix some some) (fun i => c (some i)) ∧
      (c none - (fun i => c (some i)) ⬝ᵥ w) ^ 2 ≤
        -((fun i => c (some i)) ⬝ᵥ x₀) * (G none none - w ⬝ᵥ ((G.submatrix some some) *ᵥ w)) := by
  rw [pfm_step_iff_vendored G c hG hA w hw x₀ hx hR.ne]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by nlinarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by nlinarith⟩

/-- For `R < 0` and `s > 0`, the step criterion is that the new photon energy `R + δ²/s` stays `≤ 0`. -/
theorem pfm_step_iff_energy_vendored (G : Matrix (Option ι) (Option ι) ℝ) (c : Option ι → ℝ)
    (hG : ∀ i, G none (some i) = G (some i) none) (hA : (G.submatrix some some).IsSymm) (w : ι → ℝ)
    (hw : (G.submatrix some some) *ᵥ w = fun i => G (some i) none)
    (x₀ : ι → ℝ) (hx : (G.submatrix some some) *ᵥ x₀ = fun i => c (some i))
    (hR : (fun i => c (some i)) ⬝ᵥ x₀ < 0) (hs : 0 < G none none - w ⬝ᵥ ((G.submatrix some some) *ᵥ w)) :
    PFM G c ↔ PFM (G.submatrix some some) (fun i => c (some i)) ∧
      (fun i => c (some i)) ⬝ᵥ x₀ + (c none - (fun i => c (some i)) ⬝ᵥ w) ^ 2 /
        (G none none - w ⬝ᵥ ((G.submatrix some some) *ᵥ w)) ≤ 0 := by
  rw [pfm_step_iff_of_neg_vendored G c hG hA w hw x₀ hx hR]
  have e : ∀ a b : ℝ, a + b / (G none none - w ⬝ᵥ ((G.submatrix some some) *ᵥ w)) ≤ 0 ↔
      b ≤ -a * (G none none - w ⬝ᵥ ((G.submatrix some some) *ᵥ w)) := by
    intro a b
    rw [← sub_nonpos, show a + b / _ - 0 = (a * (G none none - w ⬝ᵥ ((G.submatrix some some) *ᵥ w)) + b) /
      (G none none - w ⬝ᵥ ((G.submatrix some some) *ᵥ w)) by field_simp; ring, div_nonpos_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · linarith
      · linarith
    · intro h; right; exact ⟨by linarith, hs.le⟩
  rw [e]

/-- For `s > 0` the photon energy can only grow when a window is added: `R ≤ R + δ²/s`. -/
theorem energy_mono_vendored (G : Matrix (Option ι) (Option ι) ℝ) (c : Option ι → ℝ) (w : ι → ℝ)
    (hs : 0 < G none none - w ⬝ᵥ ((G.submatrix some some) *ᵥ w)) (x₀ : ι → ℝ) :
    (fun i => c (some i)) ⬝ᵥ x₀ ≤ (fun i => c (some i)) ⬝ᵥ x₀ + (c none - (fun i => c (some i)) ⬝ᵥ w) ^ 2 /
        (G none none - w ⬝ᵥ ((G.submatrix some some) *ᵥ w)) := by
  have := div_nonneg (sq_nonneg (c none - (fun i => c (some i)) ⬝ᵥ w)) hs.le
  linarith


/-- The step criterion for the Weil form: for windows `ψ` on `Option ι`, Galerkin representer `w` and old photon `x₀` with `R < 0`, `PFMat x ψ` is `PFMat` of the old windows together with `δ² ≤ |R| s`. -/
theorem pfMat_step_iff_of_neg_vendored {y : ℝ} {ψ : Option ι → ℝ → ℝ} (hψ : ∀ o, RH.Thesis.IsWindow y (ψ o)) (x : ℝ)
    (w : ι → ℝ) (hw : RH.ConnectWeil.gram x (fun i => ψ (some i)) *ᵥ w = fun i => RH.ConnectWeil.gram x ψ (some i) none)
    (x₀ : ι → ℝ) (hx : RH.ConnectWeil.gram x (fun i => ψ (some i)) *ᵥ x₀ = RH.ConnectWeil.poleVec (fun i => ψ (some i)))
    (hR : RH.ConnectWeil.poleVec (fun i => ψ (some i)) ⬝ᵥ x₀ < 0) :
    RH.ConnectWeil.PFMat x ψ ↔ RH.ConnectWeil.PFMat x (fun i => ψ (some i)) ∧
      (RH.Thesis.poleMoment (ψ none) - RH.ConnectWeil.poleVec (fun i => ψ (some i)) ⬝ᵥ w) ^ 2 ≤
        -(RH.ConnectWeil.poleVec (fun i => ψ (some i)) ⬝ᵥ x₀) *
          (RH.ConnectWeil.gram x ψ none none - w ⬝ᵥ (RH.ConnectWeil.gram x (fun i => ψ (some i)) *ᵥ w)) := by
  have hS := gram_symm_vendored hψ x
  exact pfm_step_iff_of_neg_vendored (RH.ConnectWeil.gram x ψ) (RH.ConnectWeil.poleVec ψ)
    (fun i => by rw [← hS.apply]) (gram_symm_vendored (fun i => hψ (some i)) x) w hw x₀ hx hR

/-- The step criterion for the Weil form in energy form: for `R < 0` and `s > 0`, `PFMat x ψ` is `PFMat` of the old windows together with `R + δ²/s ≤ 0`. -/
theorem pfMat_step_iff_energy_vendored {y : ℝ} {ψ : Option ι → ℝ → ℝ} (hψ : ∀ o, RH.Thesis.IsWindow y (ψ o)) (x : ℝ)
    (w : ι → ℝ) (hw : RH.ConnectWeil.gram x (fun i => ψ (some i)) *ᵥ w = fun i => RH.ConnectWeil.gram x ψ (some i) none)
    (x₀ : ι → ℝ) (hx : RH.ConnectWeil.gram x (fun i => ψ (some i)) *ᵥ x₀ = RH.ConnectWeil.poleVec (fun i => ψ (some i)))
    (hR : RH.ConnectWeil.poleVec (fun i => ψ (some i)) ⬝ᵥ x₀ < 0)
    (hs : 0 < RH.ConnectWeil.gram x ψ none none - w ⬝ᵥ (RH.ConnectWeil.gram x (fun i => ψ (some i)) *ᵥ w)) :
    RH.ConnectWeil.PFMat x ψ ↔ RH.ConnectWeil.PFMat x (fun i => ψ (some i)) ∧
      RH.ConnectWeil.poleVec (fun i => ψ (some i)) ⬝ᵥ x₀ +
        (RH.Thesis.poleMoment (ψ none) - RH.ConnectWeil.poleVec (fun i => ψ (some i)) ⬝ᵥ w) ^ 2 /
          (RH.ConnectWeil.gram x ψ none none - w ⬝ᵥ (RH.ConnectWeil.gram x (fun i => ψ (some i)) *ᵥ w)) ≤ 0 := by
  have hS := gram_symm_vendored hψ x
  exact pfm_step_iff_energy_vendored (RH.ConnectWeil.gram x ψ) (RH.ConnectWeil.poleVec ψ)
    (fun i => by rw [← hS.apply]) (gram_symm_vendored (fun i => hψ (some i)) x) w hw x₀ hx hR hs

/-- The photon of the enlarged Weil span exists and has energy `R + δ²/s`. -/
theorem pfMat_photon_step_vendored {y : ℝ} {ψ : Option ι → ℝ → ℝ} (hψ : ∀ o, RH.Thesis.IsWindow y (ψ o)) (x : ℝ)
    (w : ι → ℝ) (hw : RH.ConnectWeil.gram x (fun i => ψ (some i)) *ᵥ w = fun i => RH.ConnectWeil.gram x ψ (some i) none)
    (x₀ : ι → ℝ) (hx : RH.ConnectWeil.gram x (fun i => ψ (some i)) *ᵥ x₀ = RH.ConnectWeil.poleVec (fun i => ψ (some i)))
    (hs : RH.ConnectWeil.gram x ψ none none - w ⬝ᵥ (RH.ConnectWeil.gram x (fun i => ψ (some i)) *ᵥ w) ≠ 0) :
    ∃ x₁ : Option ι → ℝ, RH.ConnectWeil.gram x ψ *ᵥ x₁ = RH.ConnectWeil.poleVec ψ ∧
      RH.ConnectWeil.poleVec ψ ⬝ᵥ x₁ = RH.ConnectWeil.poleVec (fun i => ψ (some i)) ⬝ᵥ x₀ +
        (RH.Thesis.poleMoment (ψ none) - RH.ConnectWeil.poleVec (fun i => ψ (some i)) ⬝ᵥ w) ^ 2 /
          (RH.ConnectWeil.gram x ψ none none - w ⬝ᵥ (RH.ConnectWeil.gram x (fun i => ψ (some i)) *ᵥ w)) := by
  have hS := gram_symm_vendored hψ x
  exact ⟨_, photon_step_vendored (RH.ConnectWeil.gram x ψ) (RH.ConnectWeil.poleVec ψ)
    (fun i => by rw [← hS.apply]) (gram_symm_vendored (fun i => hψ (some i)) x) w hw x₀ hx hs⟩


/-- **Window by window.** If each step satisfies the energy criterion while the energy is negative, and the energy never decreases, then photon-free positivity at stage `N` is photon-free positivity at stage 0 as long as the energy at stage `N` is negative: positivity propagates for free while the photon energy stays below 0. -/
theorem chain_iff_vendored (P : ℕ → Prop) (R : ℕ → ℝ) (hstep : ∀ N, R N < 0 → (P (N + 1) ↔ P N ∧ R (N + 1) ≤ 0))
    (hmono : ∀ N, R N ≤ R (N + 1)) : ∀ N, R N < 0 → (P N ↔ P 0) := by
  intro N
  induction N with
  | zero => intro _; exact Iff.rfl
  | succ N ih =>
    intro hN
    have hN' : R N < 0 := lt_of_le_of_lt (hmono N) hN
    rw [hstep N hN', ih hN']
    exact ⟨fun h => h.1, fun h => ⟨h, hN.le⟩⟩

/-- If the energy crosses from negative to positive at step `N → N + 1`, photon-free positivity fails at every later stage. Along any ordering of windows, `widen_core` can break only where the photon energy crosses 0. -/
theorem chain_crossing_vendored (P : ℕ → Prop) (R : ℕ → ℝ) (hstep : ∀ N, R N < 0 → (P (N + 1) ↔ P N ∧ R (N + 1) ≤ 0))
    (hrestrict : ∀ N, P (N + 1) → P N) (N : ℕ) (hN : R N < 0) (hN1 : 0 < R (N + 1)) :
    ∀ M, N + 1 ≤ M → ¬ P M := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => intro h; have := ((hstep N hN).1 h).2; linarith
  | succ M _ ih => exact fun h => ih (hrestrict M h)








/-- The quadratic form on a plane: `(au + bv)ᵀA(au + bv) = a² uᵀAu + 2ab uᵀAv + b² vᵀAv` for symmetric `A`. -/
theorem quad_two_vendored {A : Matrix ι ι ℝ} (hA : A.IsSymm) (u v : ι → ℝ) (a b : ℝ) :
    (a • u + b • v) ⬝ᵥ (A *ᵥ (a • u + b • v)) =
      a ^ 2 * (u ⬝ᵥ (A *ᵥ u)) + 2 * a * b * (u ⬝ᵥ (A *ᵥ v)) + b ^ 2 * (v ⬝ᵥ (A *ᵥ v)) := by
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
    smul_eq_mul]
  rw [dot_mulVec_symm_vendored hA v u]; ring

/-- Photon-free positivity gives at most one negative square: every plane meets the pole hyperplane. -/
theorem nnp_of_pfm_vendored {A : Matrix ι ι ℝ} {c : ι → ℝ} (h : PFM A c) : NNP A := by
  intro u v
  by_cases hu : c ⬝ᵥ u = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, h _ (by simpa using hu)⟩
  · refine ⟨c ⬝ᵥ v, -(c ⬝ᵥ u), Or.inr (neg_ne_zero.mpr hu), h _ ?_⟩
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]; ring

/-- With a photon of negative energy, at most one negative square gives photon-free positivity: the photon itself is the one negative direction, `A`-orthogonal to the pole hyperplane. -/
theorem pfm_of_nnp_neg_vendored {A : Matrix ι ι ℝ} (hA : A.IsSymm) (c x₀ : ι → ℝ) (hx : A *ᵥ x₀ = c)
    (hR : c ⬝ᵥ x₀ < 0) (h : NNP A) : PFM A c := by
  intro k hk
  by_contra hneg; push Not at hneg
  obtain ⟨a, b, hab, hq⟩ := h k x₀
  rw [quad_two_vendored hA] at hq
  have h1 : k ⬝ᵥ (A *ᵥ x₀) = 0 := by rw [hx, dotProduct_comm, hk]
  have h2 : x₀ ⬝ᵥ (A *ᵥ x₀) = c ⬝ᵥ x₀ := by rw [hx, dotProduct_comm]
  rw [h1, h2] at hq
  rcases hab with ha | hb
  · have : 0 < a ^ 2 := by positivity
    nlinarith [sq_nonneg b, mul_neg_of_pos_of_neg this hneg]
  · have : 0 < b ^ 2 := by positivity
    nlinarith [sq_nonneg a, mul_neg_of_pos_of_neg this hR]

/-- With a null photon (`c·x₀ = 0`, `c ≠ 0`), at most one negative square still gives photon-free positivity: the photon and any `u` with `c·u = 1` span a hyperbolic plane, and a negative photon-free vector would complete a negative plane. -/
theorem pfm_of_nnp_zero_vendored {A : Matrix ι ι ℝ} (hA : A.IsSymm) (c x₀ : ι → ℝ) (hx : A *ᵥ x₀ = c)
    (hR : c ⬝ᵥ x₀ = 0) (hc : c ≠ 0) (h : NNP A) : PFM A c := by
  intro k hk
  by_contra hneg; push Not at hneg
  have hcc : c ⬝ᵥ c ≠ 0 := fun h0 => hc (dotProduct_self_eq_zero.mp h0)
  set u : ι → ℝ := (1 / (c ⬝ᵥ c)) • c
  have hu : c ⬝ᵥ u = 1 := by simp only [u, dotProduct_smul, smul_eq_mul]; field_simp
  set Qk := k ⬝ᵥ (A *ᵥ k)
  set β := k ⬝ᵥ (A *ᵥ u)
  set q := u ⬝ᵥ (A *ᵥ u)
  set α := (β ^ 2 / Qk - 2 - q) / 2
  set v := u + α • x₀
  have hux : u ⬝ᵥ (A *ᵥ x₀) = 1 := by rw [hx, dotProduct_comm, hu]
  have hkx : k ⬝ᵥ (A *ᵥ x₀) = 0 := by rw [hx, dotProduct_comm, hk]
  have hxx : x₀ ⬝ᵥ (A *ᵥ x₀) = 0 := by rw [hx, dotProduct_comm, hR]
  have hv : v ⬝ᵥ (A *ᵥ v) = β ^ 2 / Qk - 2 := by
    have := quad_two_vendored hA u x₀ 1 α
    simp only [one_smul, one_pow, one_mul] at this
    simp only [v]; rw [this, hux, hxx]; simp only [α, q]; ring
  have hkv : k ⬝ᵥ (A *ᵥ v) = β := by
    simp only [v, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul, hkx]; ring
  obtain ⟨s, t, hst, hq⟩ := h k v
  rw [quad_two_vendored hA, hv, hkv] at hq
  have hq' : 0 ≤ s ^ 2 * Qk + 2 * s * t * β + t ^ 2 * (β ^ 2 / Qk - 2) := hq
  have hQk : Qk ≠ 0 := hneg.ne
  have hd : Qk * (β ^ 2 / Qk - 2) = β ^ 2 - 2 * Qk := by field_simp
  have key : Qk * (s ^ 2 * Qk + 2 * s * t * β + t ^ 2 * (β ^ 2 / Qk - 2)) =
      (s * Qk + t * β) ^ 2 + t ^ 2 * (-2 * Qk) := by
    have : Qk * (t ^ 2 * (β ^ 2 / Qk - 2)) = t ^ 2 * (Qk * (β ^ 2 / Qk - 2)) := by ring
    rw [mul_add, mul_add, this, hd]; ring
  have hpos : 0 < (s * Qk + t * β) ^ 2 + t ^ 2 * (-2 * Qk) := by
    by_cases ht : t = 0
    · have hs : s ≠ 0 := by rcases hst with h | h; exact h; exact absurd ht h
      have h0 : 0 < (s * Qk) * (s * Qk) := mul_self_pos.mpr (mul_ne_zero hs hQk)
      subst ht; nlinarith [h0]
    · have : 0 < t ^ 2 := by positivity
      nlinarith [sq_nonneg (s * Qk + t * β)]
  have : Qk * (s ^ 2 * Qk + 2 * s * t * β + t ^ 2 * (β ^ 2 / Qk - 2)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hneg.le hq'
  linarith

/-- With a photon of positive energy, photon-free positivity forces `A ⪰ 0`: no negative square is allowed. -/
theorem psd_of_pfm_pos_vendored {A : Matrix ι ι ℝ} (hA : A.IsSymm) (c x₀ : ι → ℝ) (hx : A *ᵥ x₀ = c)
    (hR : 0 < c ⬝ᵥ x₀) (h : PFM A c) : PSD A := by
  intro u
  rw [quad_photon_vendored hA c x₀ hx hR.ne' u]
  have hk : c ⬝ᵥ (u - ((c ⬝ᵥ u) / (c ⬝ᵥ x₀)) • x₀) = 0 := by
    simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul]; field_simp; ring
  have := h _ hk
  have : 0 ≤ (c ⬝ᵥ u) ^ 2 / (c ⬝ᵥ x₀) := div_nonneg (sq_nonneg _) hR.le
  linarith

/-- Fredholm alternative for symmetric `A`: if no `x` has `A x = c`, some null vector `z` (`A z = 0`) has `c·z ≠ 0`. -/
theorem exists_null_of_no_photon_vendored [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm) (c : ι → ℝ)
    (h : ∀ x, A *ᵥ x ≠ c) : ∃ z, A *ᵥ z = 0 ∧ c ⬝ᵥ z ≠ 0 := by
  have hc : c ∉ LinearMap.range (Matrix.mulVecLin A) := by
    rintro ⟨x, hx⟩; exact h x hx
  obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hc inferInstance
  set z : ι → ℝ := fun i => f (Pi.single i 1)
  have hfz : ∀ v, f v = z ⬝ᵥ v := by
    intro v
    conv_lhs => rw [show v = ∑ i, v i • Pi.single i (1 : ℝ) by
      ext j; simp [Finset.sum_apply, Pi.single_apply]]
    simp [map_sum, z, dotProduct, mul_comm]
  have hz0 : ∀ v, z ⬝ᵥ (A *ᵥ v) = 0 := by
    intro v
    have : f (A *ᵥ v) ∈ Submodule.map f (LinearMap.range (Matrix.mulVecLin A)) :=
      ⟨A *ᵥ v, ⟨v, rfl⟩, rfl⟩
    rw [hmap] at this
    rw [← hfz]; simpa using this
  refine ⟨z, ?_, ?_⟩
  · ext i
    have := hz0 (Pi.single i 1)
    rw [dot_mulVec_symm_vendored hA] at this
    simpa [dotProduct, Pi.single_apply] using this
  · rw [dotProduct_comm, ← hfz]; exact hf

/-- Without a photon, photon-free positivity forces `A ⪰ 0`. -/
theorem psd_of_pfm_no_photon_vendored [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm) (c : ι → ℝ)
    (hno : ∀ x, A *ᵥ x ≠ c) (h : PFM A c) : PSD A := by
  obtain ⟨z, hz, hcz⟩ := exists_null_of_no_photon_vendored hA c hno
  intro u
  have hk : c ⬝ᵥ (u - ((c ⬝ᵥ u) / (c ⬝ᵥ z)) • z) = 0 := by
    simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul]; field_simp; ring
  have := h _ hk
  have e : (u - ((c ⬝ᵥ u) / (c ⬝ᵥ z)) • z) ⬝ᵥ (A *ᵥ (u - ((c ⬝ᵥ u) / (c ⬝ᵥ z)) • z)) = u ⬝ᵥ (A *ᵥ u) := by
    have h1 : u ⬝ᵥ (A *ᵥ z) = 0 := by rw [hz, dotProduct_zero]
    have h2 : z ⬝ᵥ (A *ᵥ u) = 0 := by rw [← dot_mulVec_symm_vendored hA, h1]
    simp only [mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, hz, dotProduct_zero, h2]; ring
  linarith




/-- **The photon-energy classification.** For symmetric `A`: photon-free positivity on `c^⊥` is exactly "at most one negative square" when `c ≠ 0` has a photon of energy `≤ 0`, and exactly `A ⪰ 0` otherwise (positive energy, no photon, or `c = 0`). The photon energy decides whether the one negative square is allowed. -/
theorem pfm_iff_energy_vendored [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm) (c : ι → ℝ) :
    PFM A c ↔ (NonposPhoton A c → NNP A) ∧ (¬ NonposPhoton A c → PSD A) := by
  constructor
  · intro h
    refine ⟨fun _ => nnp_of_pfm_vendored h, fun hE => ?_⟩
    by_cases hc : c = 0
    · intro u; exact h u (by simp [hc])
    · by_cases hph : ∃ x, A *ᵥ x = c
      · obtain ⟨x₀, hx⟩ := hph
        have hR : 0 < c ⬝ᵥ x₀ := by
          by_contra hle; push Not at hle; exact hE ⟨hc, x₀, hx, hle⟩
        exact psd_of_pfm_pos_vendored hA c x₀ hx hR h
      · push Not at hph
        exact psd_of_pfm_no_photon_vendored hA c hph h
  · rintro ⟨h1, h2⟩
    by_cases hE : NonposPhoton A c
    · obtain ⟨hc, x₀, hx, hle⟩ := hE
      have hN := h1 ⟨hc, x₀, hx, hle⟩
      rcases hle.lt_or_eq with hlt | heq
      · exact pfm_of_nnp_neg_vendored hA c x₀ hx hlt hN
      · exact pfm_of_nnp_zero_vendored hA c x₀ hx heq hc hN
    · intro u _; exact h2 hE u




/-- With a photon of negative energy `R`, positivity of the whole form `A + 2ccᵀ` is photon-free positivity together with `R ≤ -1/2`. -/
theorem posM_iff_energy_vendored {A : Matrix ι ι ℝ} (hA : A.IsSymm) (c x₀ : ι → ℝ) (hx : A *ᵥ x₀ = c)
    (hR : c ⬝ᵥ x₀ < 0) : PosM A c ↔ PFM A c ∧ c ⬝ᵥ x₀ ≤ -1 / 2 := by
  unfold PosM
  rw [deep_iff_vendored hA c x₀ hx hR.ne 2]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [div_le_iff_of_neg hR] at h2; linarith
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [div_le_iff_of_neg hR]; linarith

/-- Positivity of `weilForm x` on the span of windows `φ` with a photon of negative energy `R` is `PFMat x φ` together with `R ≤ -1/2`. This extends the sealed `posSpan_iff_pfMat_of_R_eq_all` (`R = -1/2`) to every negative energy: the pole term `2M₀²` pays for the photon exactly when `R ≤ -1/2`. -/
theorem posSpan_iff_energy_vendored {y : ℝ} {φ : ι → ℝ → ℝ} (hφ : ∀ i, RH.Thesis.IsWindow y (φ i)) (x : ℝ)
    (x₀ : ι → ℝ) (hx : RH.ConnectWeil.gram x φ *ᵥ x₀ = RH.ConnectWeil.poleVec φ)
    (hR : RH.ConnectWeil.poleVec φ ⬝ᵥ x₀ < 0) :
    RH.ConnectWeil.PosSpan x φ ↔ RH.ConnectWeil.PFMat x φ ∧ RH.ConnectWeil.poleVec φ ⬝ᵥ x₀ ≤ -1 / 2 := by
  have e : RH.ConnectWeil.PosSpan x φ ↔ PosM (RH.ConnectWeil.gram x φ) (RH.ConnectWeil.poleVec φ) := by
    unfold RH.ConnectWeil.PosSpan PosM
    simp only [RH.ConnectWeil.weilForm_combo_all hφ x]
  rw [e]; exact posM_iff_energy_vendored (gram_symm_vendored hφ x) _ x₀ hx hR

/-- The photon-energy classification for `PFMat` on the Weil Gram matrix. -/
theorem pfMat_iff_energy_vendored [DecidableEq ι] {y : ℝ} {φ : ι → ℝ → ℝ} (hφ : ∀ i, RH.Thesis.IsWindow y (φ i)) (x : ℝ) :
    RH.ConnectWeil.PFMat x φ ↔
      (NonposPhoton (RH.ConnectWeil.gram x φ) (RH.ConnectWeil.poleVec φ) → NNP (RH.ConnectWeil.gram x φ)) ∧
      (¬ NonposPhoton (RH.ConnectWeil.gram x φ) (RH.ConnectWeil.poleVec φ) → PSD (RH.ConnectWeil.gram x φ)) :=
  pfm_iff_energy_vendored (gram_symm_vendored hφ x) _

/-- **`widen_core` by photon energy.** `widen_core` at `n` holds exactly when, for every finite family of level-`(n+1)` windows, the Gram matrix `A₀` of `weilForm n` has at most one negative square if the pole vector is nonzero with a photon of energy `≤ 0`, and `A₀ ⪰ 0` otherwise. -/
theorem widenCore_iff_energy_vendored (n : ℕ) :
    RH.ConnectWeil.WidenCore n ↔ ∀ (N : ℕ) (φ : Fin N → ℝ → ℝ), (∀ i, RH.Thesis.IsWindow ((n : ℝ) + 1) (φ i)) →
      (NonposPhoton (RH.ConnectWeil.gram (n : ℝ) φ) (RH.ConnectWeil.poleVec φ) → NNP (RH.ConnectWeil.gram (n : ℝ) φ)) ∧
      (¬ NonposPhoton (RH.ConnectWeil.gram (n : ℝ) φ) (RH.ConnectWeil.poleVec φ) → PSD (RH.ConnectWeil.gram (n : ℝ) φ)) := by
  rw [RH.ConnectWeil.widenCore_iff_allSpans_all]
  exact forall_congr' fun N => forall_congr' fun φ => forall_congr' fun hφ => pfMat_iff_energy_vendored hφ _


/-- **Whole-form positivity by photon energy.** For symmetric `A`, `A + 2ccᵀ ⪰ 0` exactly when `A` is photon-free positive on `c^⊥` and every photon of energy `≤ 0` of a nonzero `c` has energy `≤ -1/2`. A null photon (energy 0) with `c ≠ 0` is excluded: it makes the whole form unbounded below. -/
theorem posM_iff_pfm_energy_vendored [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm) (c : ι → ℝ) :
    PosM A c ↔ PFM A c ∧ ∀ x₀, A *ᵥ x₀ = c → c ⬝ᵥ x₀ ≤ 0 → c = 0 ∨ c ⬝ᵥ x₀ ≤ -1 / 2 := by
  constructor
  · intro h
    have hPF : PFM A c := fun u hu => by simpa [hu] using h u
    refine ⟨hPF, fun x₀ hx hle => ?_⟩
    by_cases hc : c = 0
    · exact Or.inl hc
    · right
      rcases hle.lt_or_eq with hlt | heq
      · exact ((posM_iff_energy_vendored hA c x₀ hx hlt).1 h).2
      · exfalso
        have hcc : c ⬝ᵥ c ≠ 0 := fun h0 => hc (dotProduct_self_eq_zero.mp h0)
        set u : ι → ℝ := (1 / (c ⬝ᵥ c)) • c
        have hu : c ⬝ᵥ u = 1 := by simp only [u, dotProduct_smul, smul_eq_mul]; field_simp
        have hux : u ⬝ᵥ (A *ᵥ x₀) = 1 := by rw [hx, dotProduct_comm, hu]
        have hxx : x₀ ⬝ᵥ (A *ᵥ x₀) = 0 := by rw [hx, dotProduct_comm, heq]
        set a := -(u ⬝ᵥ (A *ᵥ u) + 3) / 2
        have := h ((1:ℝ) • u + a • x₀)
        rw [quad_two_vendored hA] at this
        have hc1 : c ⬝ᵥ ((1:ℝ) • u + a • x₀) = 1 := by
          simp only [one_smul, dotProduct_add, dotProduct_smul, smul_eq_mul, hu, heq]; ring
        rw [hc1, hux, hxx] at this
        simp only [a] at this; nlinarith
  · rintro ⟨hPF, hE⟩ u
    by_cases hc : c = 0
    · have := hPF u (by simp [hc]); simp [hc]; linarith
    · by_cases hph : ∃ x, A *ᵥ x = c
      · obtain ⟨x₀, hx⟩ := hph
        rcases le_or_gt (c ⬝ᵥ x₀) 0 with hle | hpos
        · rcases hE x₀ hx hle with h0 | hR
          · exact absurd h0 hc
          · have hlt : c ⬝ᵥ x₀ < 0 := by linarith
            exact (posM_iff_energy_vendored hA c x₀ hx hlt).2 ⟨hPF, hR⟩ u
        · have := (deep_iff_vendored hA c x₀ hx hpos.ne' 2).2 ⟨hPF, by
            have : -1 / (c ⬝ᵥ x₀) < 0 := div_neg_of_neg_of_pos (by norm_num) hpos
            linarith⟩
          exact this u
      · push Not at hph
        have := psd_of_pfm_no_photon_vendored hA c hph hPF u
        nlinarith [sq_nonneg (c ⬝ᵥ u)]

/-- A finite linear combination of level-`x` windows is a level-`x` window. -/
theorem isWindow_combo_vendored {κ : Type*} [Fintype κ] {x : ℝ} {φ : κ → ℝ → ℝ} (hφ : ∀ i, RH.Thesis.IsWindow x (φ i))
    (v : κ → ℝ) : RH.Thesis.IsWindow x (RH.ConnectWeil.combo φ v) where
  smooth := by
    unfold RH.ConnectWeil.combo
    exact ContDiff.sum fun i _ => contDiff_const.mul (hφ i).smooth
  even := by
    intro w; unfold RH.ConnectWeil.combo
    exact Finset.sum_congr rfl fun i _ => by rw [(hφ i).even]
  support := by
    intro w hw; unfold RH.ConnectWeil.combo
    exact Finset.sum_eq_zero fun i _ => by rw [(hφ i).support w hw, mul_zero]

/-- `StabilityHypothesis` (`weilForm x` is `≥ 0` on every level-`x` window) is positivity on every finite span of level-`x` windows. -/
theorem stability_iff_posSpan_vendored :
    RH.Thesis.StabilityHypothesis ↔ ∀ x : ℝ, 1 < x → ∀ (N : ℕ) (φ : Fin N → ℝ → ℝ),
      (∀ i, RH.Thesis.IsWindow x (φ i)) → RH.ConnectWeil.PosSpan x φ := by
  constructor
  · intro h x hx N φ hφ v
    exact h x hx _ (isWindow_combo_vendored hφ v)
  · intro h x hx g hg
    have := h x hx 1 (fun _ => g) (fun _ => hg) (fun _ => 1)
    have e : RH.ConnectWeil.combo (fun _ : Fin 1 => g) (fun _ => 1) = g := by
      funext w; simp [RH.ConnectWeil.combo]
    rwa [e] at this




/-- `StabilityHypothesis` is: on every finite span of level-`x` windows, `x > 1`, photon-free positivity holds and the photon energy has the margin `≤ -1/2` whenever it is `≤ 0`. -/
theorem stability_iff_energy_vendored :
    RH.Thesis.StabilityHypothesis ↔ ∀ x : ℝ, 1 < x → ∀ (N : ℕ) (φ : Fin N → ℝ → ℝ),
      (∀ i, RH.Thesis.IsWindow x (φ i)) →
        RH.ConnectWeil.PFMat x φ ∧ EnergyMargin (RH.ConnectWeil.gram x φ) (RH.ConnectWeil.poleVec φ) := by
  rw [stability_iff_posSpan_vendored]
  refine forall_congr' fun x => forall_congr' fun _ => forall_congr' fun N => forall_congr' fun φ =>
    forall_congr' fun hφ => ?_
  have e : RH.ConnectWeil.PosSpan x φ ↔ PosM (RH.ConnectWeil.gram x φ) (RH.ConnectWeil.poleVec φ) := by
    unfold RH.ConnectWeil.PosSpan PosM
    simp only [RH.ConnectWeil.weilForm_combo_all hφ x]
  rw [e]; exact posM_iff_pfm_energy_vendored (gram_symm_vendored hφ x) _

/-- **RH by photon energy.** Through the sealed `stability_iff_rh`: `RH.Thesis.RiemannHypothesis` holds exactly when every finite span of level-`x` windows (`x > 1`) is photon-free positive with a photon energy that is positive or `≤ -1/2`, never in `(-1/2, 0]`. -/
theorem rh_iff_energy_vendored :
    RH.Thesis.RiemannHypothesis ↔ ∀ x : ℝ, 1 < x → ∀ (N : ℕ) (φ : Fin N → ℝ → ℝ),
      (∀ i, RH.Thesis.IsWindow x (φ i)) →
        RH.ConnectWeil.PFMat x φ ∧ EnergyMargin (RH.ConnectWeil.gram x φ) (RH.ConnectWeil.poleVec φ) := by
  rw [← RH.Thesis.TheSwing.stability_iff_rh, stability_iff_energy_vendored]

/-- Mathlib's `RiemannHypothesis`, through the sealed `RH.Hub.hub`: the same photon-energy statement. -/
theorem mathlibRH_iff_energy_vendored :
    RiemannHypothesis ↔ ∀ x : ℝ, 1 < x → ∀ (N : ℕ) (φ : Fin N → ℝ → ℝ),
      (∀ i, RH.Thesis.IsWindow x (φ i)) →
        RH.ConnectWeil.PFMat x φ ∧ EnergyMargin (RH.ConnectWeil.gram x φ) (RH.ConnectWeil.poleVec φ) := by
  have e : RiemannHypothesis ↔ RH.Thesis.RiemannHypothesis := RH.Hub.hub.out 1 2
  rw [e, rh_iff_energy_vendored]

/-- The whole Weil form as one matrix: `fᵀ(G + 2ccᵀ)f = fᵀGf + 2(c·f)²`. -/
theorem quad_rankOne_vendored {κ : Type*} [Fintype κ] (G : Matrix κ κ ℝ) (c f : κ → ℝ) :
    f ⬝ᵥ ((G + (2 : ℝ) • vecMulVec c c) *ᵥ f) = f ⬝ᵥ (G *ᵥ f) + 2 * (c ⬝ᵥ f) ^ 2 := by
  rw [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have : vecMulVec c c *ᵥ f = (c ⬝ᵥ f) • c := by
    ext i; simp [vecMulVec, mulVec, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]
  rw [this, dotProduct_smul, smul_eq_mul, dotProduct_comm f c]; ring

/-- Whole-form positivity is positive semidefiniteness of `W = G + 2ccᵀ`. -/
theorem posM_iff_psd_vendored {κ : Type*} [Fintype κ] (G : Matrix κ κ ℝ) (c : κ → ℝ) :
    PosM G c ↔ PFM (G + (2 : ℝ) • vecMulVec c c) 0 := by
  unfold PosM PFM
  simp only [zero_dotProduct, forall_const, quad_rankOne_vendored]

/-- **The margin chain, one window.** With `w` the Galerkin representer of the new window for `W = G + 2ccᵀ`, whole-form positivity after adding the window is whole-form positivity of the old span together with `s_W ≥ 0`, the Schur complement of the new window in `W`. No photon is needed. -/
theorem posM_step_iff_vendored (G : Matrix (Option ι) (Option ι) ℝ) (c : Option ι → ℝ)
    (hG : ∀ i, G none (some i) = G (some i) none) (hA : (G.submatrix some some).IsSymm) (w : ι → ℝ)
    (hw : ((G + (2 : ℝ) • vecMulVec c c).submatrix some some) *ᵥ w =
      fun i => (G + (2 : ℝ) • vecMulVec c c) (some i) none) :
    PosM G c ↔ PosM (G.submatrix some some) (fun i => c (some i)) ∧
      0 ≤ (G + (2 : ℝ) • vecMulVec c c) none none -
        w ⬝ᵥ (((G + (2 : ℝ) • vecMulVec c c).submatrix some some) *ᵥ w) := by
  set W := G + (2 : ℝ) • vecMulVec c c
  have hWG : ∀ i, W none (some i) = W (some i) none := by
    intro i; simp only [W, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, hG]; ring
  have hWA : (W.submatrix some some).IsSymm := by
    ext i j
    have := congrFun (congrFun hA.eq i) j
    simp only [transpose_apply, submatrix_apply] at this
    simp only [W, transpose_apply, submatrix_apply, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, this]
    ring
  have hsub : W.submatrix some some = G.submatrix some some + (2 : ℝ) • vecMulVec (fun i => c (some i)) (fun i => c (some i)) := by
    ext i j; simp [W, vecMulVec_apply]
  rw [posM_iff_psd_vendored, posM_iff_psd_vendored, ← hsub]
  have := pfm_option_iff_of_delta_zero_vendored W 0 hWG hWA w hw (by simp)
  have e0 : (fun i : ι => (0 : Option ι → ℝ) (some i)) = 0 := rfl
  rw [e0] at this
  exact this

/-- The margin chain for `weilForm x`: positivity on the enlarged span is positivity on the old span together with the Schur complement of the new window in the whole Gram matrix `A₀ + 2ccᵀ` being `≥ 0`. -/
theorem posSpan_step_iff_vendored {y : ℝ} {ψ : Option ι → ℝ → ℝ} (hψ : ∀ o, RH.Thesis.IsWindow y (ψ o)) (x : ℝ) (w : ι → ℝ)
    (hw : ((RH.ConnectWeil.gram x ψ + (2 : ℝ) • vecMulVec (RH.ConnectWeil.poleVec ψ) (RH.ConnectWeil.poleVec ψ)).submatrix
      some some) *ᵥ w = fun i => (RH.ConnectWeil.gram x ψ + (2 : ℝ) •
        vecMulVec (RH.ConnectWeil.poleVec ψ) (RH.ConnectWeil.poleVec ψ)) (some i) none) :
    RH.ConnectWeil.PosSpan x ψ ↔ RH.ConnectWeil.PosSpan x (fun i => ψ (some i)) ∧
      0 ≤ (RH.ConnectWeil.gram x ψ + (2 : ℝ) • vecMulVec (RH.ConnectWeil.poleVec ψ) (RH.ConnectWeil.poleVec ψ)) none none -
        w ⬝ᵥ (((RH.ConnectWeil.gram x ψ + (2 : ℝ) •
          vecMulVec (RH.ConnectWeil.poleVec ψ) (RH.ConnectWeil.poleVec ψ)).submatrix some some) *ᵥ w) := by
  have e : ∀ {κ : Type _} [Fintype κ] {φ : κ → ℝ → ℝ}, (∀ i, RH.Thesis.IsWindow y (φ i)) →
      (RH.ConnectWeil.PosSpan x φ ↔ PosM (RH.ConnectWeil.gram x φ) (RH.ConnectWeil.poleVec φ)) := by
    intro κ _ φ hφ
    unfold RH.ConnectWeil.PosSpan PosM
    simp only [RH.ConnectWeil.weilForm_combo_all hφ x]
  have hS := gram_symm_vendored hψ x
  rw [e hψ, e (fun i => hψ (some i))]
  exact posM_step_iff_vendored (RH.ConnectWeil.gram x ψ) (RH.ConnectWeil.poleVec ψ) (fun i => by rw [← hS.apply])
    (gram_symm_vendored (fun i => hψ (some i)) x) w hw


/-- On the photon `x₀` (`A x₀ = c`, energy `R = c·x₀`) the whole form `x₀ᵀAx₀ + 2(c·x₀)²` equals `R(1 + 2R)`. -/
theorem photon_whole_value_vendored {A : Matrix ι ι ℝ} (c x₀ : ι → ℝ) (hx : A *ᵥ x₀ = c) :
    x₀ ⬝ᵥ (A *ᵥ x₀) + 2 * (c ⬝ᵥ x₀) ^ 2 = (c ⬝ᵥ x₀) * (1 + 2 * (c ⬝ᵥ x₀)) := by
  rw [hx, dotProduct_comm]; ring

/-- **Positivity is photon-free positivity plus one vector.** With a photon of nonzero energy, the whole form `A + 2ccᵀ` is `⪰ 0` exactly when `A` is photon-free positive and the whole form is `≥ 0` at the photon itself. -/
theorem posM_iff_pfm_photon_vendored [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm) (c x₀ : ι → ℝ)
    (hx : A *ᵥ x₀ = c) (hR : c ⬝ᵥ x₀ ≠ 0) :
    PosM A c ↔ PFM A c ∧ 0 ≤ x₀ ⬝ᵥ (A *ᵥ x₀) + 2 * (c ⬝ᵥ x₀) ^ 2 := by
  have hc : c ≠ 0 := by rintro rfl; simp at hR
  rw [posM_iff_pfm_energy_vendored hA c, photon_whole_value_vendored c x₀ hx]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rcases le_or_gt (c ⬝ᵥ x₀) 0 with hle | hpos
    · rcases h2 x₀ hx hle with h0 | hR2
      · exact absurd h0 hc
      · nlinarith
    · positivity
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun y hy hle => Or.inr ?_⟩
    have hyx : c ⬝ᵥ y = c ⬝ᵥ x₀ := energy_unique_vendored hA c y x₀ hy hx
    rw [hyx] at hle ⊢
    have hlt : c ⬝ᵥ x₀ < 0 := lt_of_le_of_ne hle hR
    nlinarith

/-- For windows `φ` with a photon of nonzero energy, `weilForm x ≥ 0` on the whole span exactly when `PFMat x φ` holds and `weilForm x` is `≥ 0` at the single photon window `Σ x₀ᵢ φᵢ`. -/
theorem posSpan_iff_photon_window_vendored {y : ℝ} {φ : ι → ℝ → ℝ} [DecidableEq ι] (hφ : ∀ i, RH.Thesis.IsWindow y (φ i))
    (x : ℝ) (x₀ : ι → ℝ) (hx : RH.ConnectWeil.gram x φ *ᵥ x₀ = RH.ConnectWeil.poleVec φ)
    (hR : RH.ConnectWeil.poleVec φ ⬝ᵥ x₀ ≠ 0) :
    RH.ConnectWeil.PosSpan x φ ↔
      RH.ConnectWeil.PFMat x φ ∧ 0 ≤ RH.Thesis.weilForm x (RH.ConnectWeil.combo φ x₀) := by
  have e : RH.ConnectWeil.PosSpan x φ ↔ PosM (RH.ConnectWeil.gram x φ) (RH.ConnectWeil.poleVec φ) := by
    unfold RH.ConnectWeil.PosSpan PosM
    simp only [RH.ConnectWeil.weilForm_combo_all hφ x]
  rw [e, posM_iff_pfm_photon_vendored (gram_symm_vendored hφ x) _ x₀ hx hR, RH.ConnectWeil.weilForm_combo_all hφ x]
  exact Iff.rfl

/-- The Weil form at the photon window is `R(1 + 2R)`, `R` the photon energy. -/
theorem weilForm_photon_window_vendored {y : ℝ} {φ : ι → ℝ → ℝ} (hφ : ∀ i, RH.Thesis.IsWindow y (φ i))
    (x : ℝ) (x₀ : ι → ℝ) (hx : RH.ConnectWeil.gram x φ *ᵥ x₀ = RH.ConnectWeil.poleVec φ) :
    RH.Thesis.weilForm x (RH.ConnectWeil.combo φ x₀) =
      (RH.ConnectWeil.poleVec φ ⬝ᵥ x₀) * (1 + 2 * (RH.ConnectWeil.poleVec φ ⬝ᵥ x₀)) := by
  rw [RH.ConnectWeil.weilForm_combo_all hφ x, photon_whole_value_vendored _ x₀ hx]

/-- **The base case of the margin chain, reduced to one window.** At levels `1 < x ≤ 2`, with the sealed photon-free base (`photonFree_le_two`), `weilForm x ≥ 0` on a span of level-`x` windows with a photon of nonzero energy is `weilForm x ≥ 0` at the photon window alone. -/
theorem base_level_two_iff_vendored [DecidableEq ι] {x : ℝ} (hx1 : 1 < x) (hx2 : x ≤ 2) {φ : ι → ℝ → ℝ}
    (hφ : ∀ i, RH.Thesis.IsWindow x (φ i)) (x₀ : ι → ℝ)
    (hx : RH.ConnectWeil.gram x φ *ᵥ x₀ = RH.ConnectWeil.poleVec φ)
    (hR : RH.ConnectWeil.poleVec φ ⬝ᵥ x₀ ≠ 0) :
    RH.ConnectWeil.PosSpan x φ ↔ 0 ≤ RH.Thesis.weilForm x (RH.ConnectWeil.combo φ x₀) := by
  rw [posSpan_iff_photon_window_vendored hφ x x₀ hx hR]
  have hPF : RH.ConnectWeil.PFMat x φ := by
    intro v hv
    have h1 := RH.Stitch.B2.photonFree_le_two x hx1 hx2 _ (isWindow_combo_vendored hφ v)
      (by rw [RH.ConnectWeil.poleMoment_combo' hφ v]; exact hv)
    rw [RH.ConnectWeil.weilForm_combo_all hφ x, hv] at h1
    simpa using h1
  exact ⟨fun h => h.2, fun h => ⟨hPF, h⟩⟩


/-- At levels `1 < x ≤ 2`, whole-form positivity on a span with photon energy `R ≠ 0` is exactly `R < 0 → R ≤ -1/2`: the base case of the margin chain is the energy margin of the level-2 spans, nothing else. -/
theorem base_level_two_iff_energy_vendored [DecidableEq ι] {x : ℝ} (hx1 : 1 < x) (hx2 : x ≤ 2) {φ : ι → ℝ → ℝ}
    (hφ : ∀ i, RH.Thesis.IsWindow x (φ i)) (x₀ : ι → ℝ)
    (hx : RH.ConnectWeil.gram x φ *ᵥ x₀ = RH.ConnectWeil.poleVec φ)
    (hR : RH.ConnectWeil.poleVec φ ⬝ᵥ x₀ ≠ 0) :
    RH.ConnectWeil.PosSpan x φ ↔ (RH.ConnectWeil.poleVec φ ⬝ᵥ x₀ < 0 → RH.ConnectWeil.poleVec φ ⬝ᵥ x₀ ≤ -1 / 2) := by
  rw [base_level_two_iff_vendored hx1 hx2 hφ x₀ hx hR, weilForm_photon_window_vendored hφ x x₀ hx]
  constructor
  · intro h hlt; nlinarith
  · intro h
    rcases lt_or_gt_of_ne hR with hlt | hpos
    · have := h hlt; nlinarith
    · positivity


/-- Adding `t ccᵀ` (in Weil terms, `t M₀(g) M₀(h)`) does not change the form on photon-free vectors. -/
theorem rankOne_agrees_on_photonFree_vendored (A : Matrix ι ι ℝ) (c : ι → ℝ) (t : ℝ) (u v : ι → ℝ)
    (_hu : c ⬝ᵥ u = 0) (hv : c ⬝ᵥ v = 0) :
    u ⬝ᵥ ((A + t • vecMulVec c c) *ᵥ v) = u ⬝ᵥ (A *ᵥ v) := by
  have : vecMulVec c c *ᵥ v = (c ⬝ᵥ v) • c := by
    ext i; simp [vecMulVec, mulVec, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]
  rw [add_mulVec, smul_mulVec, this, hv, zero_smul, smul_zero, add_zero]

/-- Adding `t ccᵀ` does not change photon-free positivity. -/
theorem pfm_add_rankOne_vendored (A : Matrix ι ι ℝ) (c : ι → ℝ) (t : ℝ) :
    PFM (A + t • vecMulVec c c) c ↔ PFM A c := by
  unfold PFM
  exact forall_congr' fun f => forall_congr' fun hf => by rw [rankOne_agrees_on_photonFree_vendored A c t f f hf hf]

/-- For `c ≠ 0`, some `t` makes the whole form of `A + t ccᵀ` negative at `c`. -/
theorem not_posM_add_rankOne_vendored (A : Matrix ι ι ℝ) (c : ι → ℝ) (hc : c ≠ 0) :
    ∃ t : ℝ, ¬ PosM (A + t • vecMulVec c c) c := by
  have hcc : 0 < c ⬝ᵥ c := by
    rcases (dotProduct_self_star_nonneg c).lt_or_eq with h | h
    · simpa using h
    · exact absurd (dotProduct_self_eq_zero.mp (by simpa using h.symm)) hc
  refine ⟨-2 - (|c ⬝ᵥ (A *ᵥ c)| + 1) / (c ⬝ᵥ c) ^ 2, fun h => ?_⟩
  have := h c
  have e : vecMulVec c c *ᵥ c = (c ⬝ᵥ c) • c := by
    ext i; simp [vecMulVec, mulVec, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]
  rw [add_mulVec, smul_mulVec, e, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul] at this
  have hpos : 0 < (c ⬝ᵥ c) ^ 2 := by positivity
  have key : (-2 - (|c ⬝ᵥ (A *ᵥ c)| + 1) / (c ⬝ᵥ c) ^ 2) * ((c ⬝ᵥ c) * (c ⬝ᵥ c)) + 2 * (c ⬝ᵥ c) ^ 2
      = -(|c ⬝ᵥ (A *ᵥ c)| + 1) := by field_simp; ring
  have habs := le_abs_self (c ⬝ᵥ (A *ᵥ c))
  linarith

/-- **Photon-free data cannot decide the margin.** For any `A` and `c ≠ 0` there is `A'` equal to `A` on every pair of photon-free vectors, photon-free positive exactly when `A` is, with the whole form of `A'` not `⪰ 0`. A statement that constrains the Weil form only on windows with `M₀ = 0` (such as the Connes–Consani statements `sonin_trace_identity` and `eps_form_bound`, or `photonFree_le_two`) cannot by itself give the energy margin: the margin needs information on a window with `M₀ ≠ 0`, the photon window. -/
theorem photonFree_data_blind_vendored (A : Matrix ι ι ℝ) (c : ι → ℝ) (hc : c ≠ 0) :
    ∃ A' : Matrix ι ι ℝ, (∀ u v, c ⬝ᵥ u = 0 → c ⬝ᵥ v = 0 → u ⬝ᵥ (A' *ᵥ v) = u ⬝ᵥ (A *ᵥ v)) ∧
      (PFM A' c ↔ PFM A c) ∧ ¬ PosM A' c := by
  obtain ⟨t, ht⟩ := not_posM_add_rankOne_vendored A c hc
  exact ⟨A + t • vecMulVec c c, fun u v hu hv => rankOne_agrees_on_photonFree_vendored A c t u v hu hv,
    pfm_add_rankOne_vendored A c t, ht⟩


/-- **A flip is a zero of the photon energy.** For symmetric `A` with a photon `x₀` of a nonzero pole vector `c`, the form is nondegenerate on `c^⊥` exactly when `A` is nonsingular and the photon energy `c·x₀` is nonzero. The degeneracies of the dilation-path argument (`RH.Flips`) are the points where `A` becomes singular or the photon energy vanishes. -/
theorem nondegOn_iff_energy_vendored {A : Matrix ι ι ℝ} (hA : A.IsSymm) (c x₀ : ι → ℝ) (hx : A *ᵥ x₀ = c)
    (hc : c ≠ 0) :
    RH.Flips.NondegOn A c ↔ (∀ z, A *ᵥ z = 0 → z = 0) ∧ c ⬝ᵥ x₀ ≠ 0 := by
  have hcz : ∀ z, A *ᵥ z = 0 → c ⬝ᵥ z = 0 := by
    intro z hz
    rw [← hx, dotProduct_comm, dot_mulVec_symm_vendored hA, hz, dotProduct_zero]
  constructor
  · intro h
    refine ⟨fun z hz => h z (hcz z hz) (fun u _ => by rw [hz, dotProduct_zero]), fun hR => ?_⟩
    have hx0 : x₀ = 0 := h x₀ (by rw [hR]) (fun u hu => by rw [hx, dotProduct_comm, hu])
    exact hc (by rw [← hx, hx0, mulVec_zero])
  · rintro ⟨hinj, hR⟩ w hw hrad
    have hR' : c ⬝ᵥ x₀ ≠ 0 := hR
    set R := c ⬝ᵥ x₀
    set lam := x₀ ⬝ᵥ (A *ᵥ w) / R
    set v := A *ᵥ w - lam • c
    have hv : ∀ u, u ⬝ᵥ v = 0 := by
      intro u
      have hk : c ⬝ᵥ (u - ((c ⬝ᵥ u) / R) • x₀) = 0 := by
        rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hR', sub_self]
      have h1 := hrad _ hk
      have h2 : x₀ ⬝ᵥ v = 0 := by
        simp only [v, dotProduct_sub, dotProduct_smul, smul_eq_mul, lam]
        rw [dotProduct_comm x₀ c]; field_simp; ring
      have h3 : (u - ((c ⬝ᵥ u) / R) • x₀) ⬝ᵥ (lam • c) = 0 := by
        rw [dotProduct_smul, dotProduct_comm, hk, smul_zero]
      have : u = (u - ((c ⬝ᵥ u) / R) • x₀) + ((c ⬝ᵥ u) / R) • x₀ := by abel
      rw [this, add_dotProduct, smul_dotProduct, h2, smul_zero, add_zero]
      simp only [v, dotProduct_sub, h1, h3, sub_zero]
    have hv0 : v = 0 := dotProduct_self_eq_zero.mp (hv v)
    have hAw : A *ᵥ (w - lam • x₀) = 0 := by
      rw [mulVec_sub, mulVec_smul, hx]; simpa [v, sub_eq_zero] using hv0
    have hw' : w = lam • x₀ := by rw [← sub_eq_zero]; exact hinj _ hAw
    have : lam * R = 0 := by rw [hw', dotProduct_smul, smul_eq_mul] at hw; exact hw
    have hlam : lam = 0 := (mul_eq_zero.mp this).resolve_right hR
    rw [hw', hlam, zero_smul]





/-- Nonvanishing photon energy and a nonsingular path Gram matrix along the dilation path give the sealed `NondegAlong`. -/
theorem nondegAlong_of_energyAlong_vendored {ψ : ι → ℝ → ℝ} (hψ : ∀ i, RH.Thesis.IsWindow 2 (ψ i)) {b : ℝ}
    (h : EnergyAlong ψ b) : RH.Flips.NondegAlong ψ b := by
  intro t ht
  obtain ⟨hc, hinj, x₀, hx, hR⟩ := h t ht
  have ht1 : 1 < t := by linarith [ht.1]
  have hS : (RH.Flips.pathGram ψ t).IsSymm :=
    gram_symm_vendored (fun i => RH.Flips.isWindow_dilFam hψ ht1 i) t
  exact ⟨hc, (nondegOn_iff_energy_vendored hS _ x₀ hx hc).2 ⟨hinj, hR⟩⟩

/-- **`widen_core` along the flip path, by photon energy.** For a family of level-`(n+1)` windows whose undilated path from level 2 is continuous, photon-free positivity of `weilForm n` on the family follows when, at every support `t ∈ [2, n+1]`, the path Gram matrix is nonsingular and the path photon has nonzero energy. From the sealed `pfMat_of_nondeg_dilation`: positivity starts at level 2 and can only be lost at a zero of the photon energy. -/
theorem pfMat_of_energy_dilation_vendored {n : ℕ} (hn : 1 ≤ n) {φ : ι → ℝ → ℝ}
    (hφ : ∀ i, RH.Thesis.IsWindow ((n : ℝ) + 1) (φ i))
    (hcont : RH.Flips.DilationContinuous (RH.Flips.undilate ((n : ℝ) + 1) φ) ((n : ℝ) + 1))
    (hE : EnergyAlong (RH.Flips.undilate ((n : ℝ) + 1) φ) ((n : ℝ) + 1)) : RH.ConnectWeil.PFMat (n : ℝ) φ := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hb : (1 : ℝ) < (n : ℝ) + 1 := by linarith
  exact RH.Flips.pfMat_of_nondeg_dilation hn hφ hcont
    (nondegAlong_of_energyAlong_vendored (fun i => RH.Flips.isWindow_undilate hb hφ i) hE)

/-- **The `n = 2` rung.** For level-3 windows with a continuous undilated path, photon-free positivity of `weilForm 2` follows when the path photon energy and the path Gram determinant do not vanish for `t ∈ [2, 3]`, the stretch over which the prime 2 enters. -/
theorem rung_two_of_energy_vendored {ι : Type*} [Fintype ι] {φ : ι → ℝ → ℝ} (hφ : ∀ i, RH.Thesis.IsWindow 3 (φ i))
    (hcont : RH.Flips.DilationContinuous (RH.Flips.undilate 3 φ) 3)
    (hE : EnergyAlong (RH.Flips.undilate 3 φ) 3) : RH.ConnectWeil.PFMat 2 φ := by
  have := @pfMat_of_energy_dilation_vendored ι _ 2 (by norm_num) φ (by norm_num; exact hφ) (by norm_num; exact hcont)
    (by norm_num; exact hE)
  simpa using this


/-- A nonzero pole vector has a vector with `c·u = 1`. -/
theorem exists_pole_one_vendored (c : ι → ℝ) (hc : c ≠ 0) : ∃ u₁ : ι → ℝ, c ⬝ᵥ u₁ = 1 := by
  have hcc : c ⬝ᵥ c ≠ 0 := fun h0 => hc (dotProduct_self_eq_zero.mp h0)
  exact ⟨(1 / (c ⬝ᵥ c)) • c, by rw [dotProduct_smul, smul_eq_mul]; field_simp⟩

/-- **Photon-free positivity from boundedness on the pole hyperplane.** If the form is bounded below on `{c·u = 1}` (`M₀ = 1`), it is photon-free positive: a negative photon-free direction drives the form to `-∞` along the hyperplane. -/
theorem pfm_of_bddBelow_vendored {A : Matrix ι ι ℝ} (hA : A.IsSymm) (c : ι → ℝ) (hc : c ≠ 0)
    (h : ∃ m : ℝ, ∀ u, c ⬝ᵥ u = 1 → m ≤ u ⬝ᵥ (A *ᵥ u)) : PFM A c := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨u₁, hu₁⟩ := exists_pole_one_vendored c hc
  intro k hk
  by_contra hneg; push Not at hneg
  have hval : ∀ s : ℝ, (u₁ + s • k) ⬝ᵥ (A *ᵥ (u₁ + s • k)) =
      u₁ ⬝ᵥ (A *ᵥ u₁) + 2 * s * (u₁ ⬝ᵥ (A *ᵥ k)) + s ^ 2 * (k ⬝ᵥ (A *ᵥ k)) := by
    intro s
    have := quad_two_vendored hA u₁ k 1 s
    simp only [one_smul, one_pow, one_mul] at this
    rw [this]; ring
  have hcs : ∀ s : ℝ, c ⬝ᵥ (u₁ + s • k) = 1 := by
    intro s; rw [dotProduct_add, dotProduct_smul, hk, smul_zero, add_zero, hu₁]
  set q := k ⬝ᵥ (A *ᵥ k)
  set β := u₁ ⬝ᵥ (A *ᵥ k)
  set d := u₁ ⬝ᵥ (A *ᵥ u₁)
  set M := |d - m| + 2 * |β| + 1
  have hq : 0 < -q := by linarith
  have hM : 0 < M := by positivity
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = M / (-q) + 1 := ⟨_, rfl⟩
  have hs1 : 1 ≤ s := by have := div_nonneg hM.le hq.le; rw [hsdef]; linarith
  have hsq : M ≤ s * (-q) := by
    have e : s * (-q) = M + (-q) := by rw [hsdef, add_mul, div_mul_cancel₀ _ hq.ne', one_mul]
    rw [e]; linarith
  have h1 := hm _ (hcs s)
  rw [hval s] at h1
  have e1 : s ^ 2 * q = -(s * (s * (-q))) := by ring
  have h2 : s * M ≤ s * (s * (-q)) := mul_le_mul_of_nonneg_left hsq (by linarith)
  have hb : 2 * s * β ≤ 2 * s * |β| := by nlinarith [le_abs_self β]
  have hd : d - m ≤ |d - m| := le_abs_self _
  have hMd : M = |d - m| + 2 * |β| + 1 := rfl
  have h3 : |d - m| ≤ s * |d - m| := by nlinarith [abs_nonneg (d - m)]
  have h5 : s * M = s * |d - m| + 2 * s * |β| + s := by rw [hMd]; ring
  linarith

/-- **Whole-form positivity is a bound on the pole hyperplane.** For `c ≠ 0`, `A + 2ccᵀ ⪰ 0` exactly when `A ≥ -2` on `{c·u = 1}`. For the Weil form: `weilForm ≥ 0` on a span exactly when the photon-free form `weilForm - 2M₀²` is `≥ -2` on the windows of the span with `M₀ = 1`. -/
theorem posM_iff_ge_neg_two_vendored {A : Matrix ι ι ℝ} (hA : A.IsSymm) (c : ι → ℝ) (hc : c ≠ 0) :
    PosM A c ↔ ∀ u, c ⬝ᵥ u = 1 → -2 ≤ u ⬝ᵥ (A *ᵥ u) := by
  constructor
  · intro h u hu; have := h u; rw [hu] at this; linarith
  · intro h u
    have hPF := pfm_of_bddBelow_vendored hA c hc ⟨-2, h⟩
    by_cases ht : c ⬝ᵥ u = 0
    · rw [ht]; have := hPF u ht; linarith
    · have := h ((1 / (c ⬝ᵥ u)) • u) (by rw [dotProduct_smul, smul_eq_mul]; field_simp)
      rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at this
      have hpos : 0 < (c ⬝ᵥ u) ^ 2 := by positivity
      have e : 1 / (c ⬝ᵥ u) * (1 / (c ⬝ᵥ u) * (u ⬝ᵥ (A *ᵥ u))) = (u ⬝ᵥ (A *ᵥ u)) / (c ⬝ᵥ u) ^ 2 := by
        field_simp
      rw [e, le_div_iff₀ hpos] at this
      linarith

/-- **The photon energy is a minimum.** With photon-free positivity and a photon of nonzero energy `R`, the form is `≥ 1/R` on `{c·u = 1}`. -/
theorem inv_energy_le_vendored {A : Matrix ι ι ℝ} (hA : A.IsSymm) (c x₀ : ι → ℝ) (hx : A *ᵥ x₀ = c)
    (hR : c ⬝ᵥ x₀ ≠ 0) (hPF : PFM A c) (u : ι → ℝ) (hu : c ⬝ᵥ u = 1) :
    1 / (c ⬝ᵥ x₀) ≤ u ⬝ᵥ (A *ᵥ u) := by
  rw [quad_photon_vendored hA c x₀ hx hR u, hu]
  have hk : c ⬝ᵥ (u - ((c ⬝ᵥ u) / (c ⬝ᵥ x₀)) • x₀) = 0 := by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hR, sub_self]
  rw [hu] at hk
  have := hPF _ hk
  simp only [one_pow]; linarith

/-- The minimum `1/R` on `{c·u = 1}` is attained at `x₀ / R`. So `1/R` is the minimum of the photon-free form over the pole hyperplane, and the margin `R ≤ -1/2` is that minimum being `≥ -2`. -/
theorem inv_energy_attained_vendored {A : Matrix ι ι ℝ} (c x₀ : ι → ℝ) (hx : A *ᵥ x₀ = c) (hR : c ⬝ᵥ x₀ ≠ 0) :
    c ⬝ᵥ ((1 / (c ⬝ᵥ x₀)) • x₀) = 1 ∧
      ((1 / (c ⬝ᵥ x₀)) • x₀) ⬝ᵥ (A *ᵥ ((1 / (c ⬝ᵥ x₀)) • x₀)) = 1 / (c ⬝ᵥ x₀) := by
  refine ⟨by rw [dotProduct_smul, smul_eq_mul]; field_simp, ?_⟩
  rw [mulVec_smul, hx, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, dotProduct_comm]
  field_simp

/-- **Exact change of the photon energy.** For two forms `A₀`, `A₁` (`A₁` symmetric) with photons `x₀`, `x₁` of the same pole vector, `R₁ - R₀ = -x₁ᵀ(A₁ - A₀)x₀`. -/
theorem energy_change_vendored {A₀ A₁ : Matrix ι ι ℝ} (hA₁ : A₁.IsSymm) (c x₀ x₁ : ι → ℝ)
    (h₀ : A₀ *ᵥ x₀ = c) (h₁ : A₁ *ᵥ x₁ = c) :
    c ⬝ᵥ x₁ - c ⬝ᵥ x₀ = -(x₁ ⬝ᵥ ((A₁ - A₀) *ᵥ x₀)) := by
  rw [sub_mulVec, dotProduct_sub, h₀, dot_mulVec_symm_vendored hA₁, h₁]
  rw [dotProduct_comm x₁ c, dotProduct_comm x₀ c]; ring





omit [Fintype ι] in
/-- Passing from `weilForm (3/2)` (no prime) to `weilForm 2` adds exactly the prime-2 term: `gram 2 φ - gram (3/2) φ = -2 (log 2/√2) · prime2Mat φ`. -/
theorem gram_two_sub_vendored (φ : ι → ℝ → ℝ) :
    RH.ConnectWeil.gram 2 φ - RH.ConnectWeil.gram (3 / 2) φ =
      (-2 * (Real.log 2 / Real.sqrt 2)) • prime2Mat φ := by
  have f2 : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
  have f32 : ⌊(3 / 2 : ℝ)⌋₊ = 1 := by rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, RH.ConnectWeil.gram, RH.ConnectWeil.primeBilin, prime2Mat,
    Matrix.of_apply, smul_eq_mul, f2, f32]
  rw [show Finset.Icc 1 2 = {1, 2} by decide, show Finset.Icc 1 1 = {1} by decide]
  simp [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
  ring

/-- **How far the prime 2 moves the photon energy.** On the same windows, switching on the prime 2 changes the photon energy by `2 (log 2/√2) · x₁ᵀ (prime2Mat φ) x₀`, the cross-autocorrelation at `log 2` of the photons before and after. This is the exact local change at the prime 2. -/
theorem energy_prime_two_vendored {y : ℝ} {φ : ι → ℝ → ℝ} (hφ : ∀ i, RH.Thesis.IsWindow y (φ i))
    (x₀ x₁ : ι → ℝ) (h₀ : RH.ConnectWeil.gram (3 / 2) φ *ᵥ x₀ = RH.ConnectWeil.poleVec φ)
    (h₁ : RH.ConnectWeil.gram 2 φ *ᵥ x₁ = RH.ConnectWeil.poleVec φ) :
    RH.ConnectWeil.poleVec φ ⬝ᵥ x₁ - RH.ConnectWeil.poleVec φ ⬝ᵥ x₀ =
      2 * (Real.log 2 / Real.sqrt 2) * (x₁ ⬝ᵥ (prime2Mat φ *ᵥ x₀)) := by
  rw [energy_change_vendored (gram_symm_vendored hφ 2) _ x₀ x₁ h₀ h₁, gram_two_sub_vendored, smul_mulVec, dotProduct_smul, smul_eq_mul]
  ring


/-- If `g` vanishes outside `|w| ≤ a`, `h` outside `|w| ≤ b`, and `a + b < t`, then `crossAutocorr g h t = 0`. For level-3 windows the prime-2 term only sees the collars `|w| ≥ log 2 - log 3 / 2`. -/
theorem crossAutocorr_eq_zero_of_sep_vendored {g h : ℝ → ℝ} {a b t : ℝ} (hg : ∀ w, a < |w| → g w = 0)
    (hh : ∀ w, b < |w| → h w = 0) (hab : a + b < t) : RH.ConnectWeil.crossAutocorr g h t = 0 := by
  unfold RH.ConnectWeil.crossAutocorr
  have : (fun w => g w * h (w + t)) = fun _ => (0 : ℝ) := by
    funext w
    by_cases hw : a < |w|
    · rw [hg w hw, zero_mul]
    · push Not at hw
      have h1 : -a ≤ w := by linarith [neg_abs_le w]
      have h2 : b < |w + t| := by
        have : b < w + t := by linarith
        exact lt_of_lt_of_le this (le_abs_self _)
      rw [hh _ h2, mul_zero]
  rw [this, MeasureTheory.integral_zero]


/-- For `x > 1` there is a level-`x` window with positive pole moment (a smooth bump). -/
theorem exists_window_pole_pos_vendored {x : ℝ} (hx : 1 < x) :
    ∃ g : ℝ → ℝ, RH.Thesis.IsWindow x g ∧ 0 < RH.Thesis.poleMoment g := by
  have hl : 0 < Real.log x / 2 := by have := Real.log_pos hx; linarith
  let b : ContDiffBump (0 : ℝ) := ⟨Real.log x / 4, Real.log x / 2, by linarith, by linarith⟩
  refine ⟨b, ⟨b.contDiff, fun w => b.neg w, ?_⟩, ?_⟩
  · intro w hw
    apply b.zero_of_le_dist
    simpa [Real.dist_eq] using hw.le
  · unfold RH.Thesis.poleMoment
    have hcont : Continuous (fun w => b w * Real.exp (-w / 2)) := b.continuous.mul (by fun_prop)
    have hint : Integrable (fun w => b w * Real.exp (-w / 2)) :=
      hcont.integrable_of_hasCompactSupport b.hasCompactSupport.mul_right
    rw [integral_pos_iff_support_of_nonneg (fun w => mul_nonneg (b.nonneg) (Real.exp_pos _).le) hint]
    have : Function.support (fun w => b w * Real.exp (-w / 2)) = Metric.ball 0 (Real.log x / 2) := by
      ext w
      simp only [Function.mem_support, ne_eq, mul_eq_zero, (Real.exp_pos _).ne', or_false]
      have := congrArg (fun s => w ∈ s) b.support_eq
      simpa [Function.mem_support] using this
    rw [this]
    exact Metric.measure_ball_pos _ _ hl

/-- On a span of windows with nonzero pole vector, a lower bound for `weilForm x` on the combinations with `M₀ = 1` gives `PFMat x`. -/
theorem pfMat_of_bddBelow_span_vendored {κ : Type*} [Fintype κ] {y : ℝ} {φ : κ → ℝ → ℝ}
    (hφ : ∀ i, RH.Thesis.IsWindow y (φ i)) (x : ℝ) (hc : RH.ConnectWeil.poleVec φ ≠ 0)
    (m : ℝ) (hm : ∀ v, RH.Thesis.poleMoment (RH.ConnectWeil.combo φ v) = 1 →
      m ≤ RH.Thesis.weilForm x (RH.ConnectWeil.combo φ v)) :
    RH.ConnectWeil.PFMat x φ := by
  have hS := gram_symm_vendored hφ x
  refine pfm_of_bddBelow_vendored hS _ hc ⟨m - 2, fun u hu => ?_⟩
  have := hm u (by rw [RH.ConnectWeil.poleMoment_combo' hφ u]; exact hu)
  rw [RH.ConnectWeil.weilForm_combo_all hφ x, hu] at this
  linarith

/-- If `weilForm x` is bounded below by some constant on the level-`y` windows with pole moment 1, it is `≥ 0` on every photon-free level-`y` window: a photon-free window with negative value would drive the form to `-∞` along the pole hyperplane. -/
theorem photonFree_of_bddBelow_vendored {x y : ℝ} (hy : 1 < y)
    (hbdd : ∃ m : ℝ, ∀ g, RH.Thesis.IsWindow y g → RH.Thesis.poleMoment g = 1 → m ≤ RH.Thesis.weilForm x g) :
    ∀ g, RH.Thesis.IsWindow y g → RH.Thesis.poleMoment g = 0 → 0 ≤ RH.Thesis.weilForm x g := by
  obtain ⟨m, hm⟩ := hbdd
  intro g hg hg0
  obtain ⟨u₀, hu₀, hp⟩ := exists_window_pole_pos_vendored hy
  let φ : Fin 2 → ℝ → ℝ := ![u₀, g]
  have hφ : ∀ i, RH.Thesis.IsWindow y (φ i) := by
    intro i; fin_cases i
    · exact hu₀
    · exact hg
  have hc : RH.ConnectWeil.poleVec φ ≠ 0 := by
    intro h
    have := congrFun h 0
    simp [RH.ConnectWeil.poleVec, φ] at this
    linarith
  have hPF := pfMat_of_bddBelow_span_vendored hφ x hc m (fun v hv => hm _ (isWindow_combo_vendored hφ v) hv)
  have hv : RH.ConnectWeil.poleVec φ ⬝ᵥ ![0, 1] = 0 := by
    simp [RH.ConnectWeil.poleVec, φ, dotProduct, Fin.sum_univ_two, hg0]
  have := hPF ![0, 1] hv
  have hcombo : RH.ConnectWeil.combo φ ![0, 1] = g := by
    funext w; simp [RH.ConnectWeil.combo, φ, Fin.sum_univ_two]
  have hW := RH.ConnectWeil.weilForm_combo_all hφ x ![0, 1]
  rw [hcombo, hv] at hW
  rw [hW]; simpa using this

/-- **The rung from a lower bound.** If `weilForm n` is bounded below, by any constant, on the level-`(n+1)` windows with pole moment 1, then `widen_core` holds at `n` (without using photon-free positivity at level `n`). -/
theorem widen_core_of_bddBelow_vendored {n : ℕ}
    (hbdd : ∃ m : ℝ, ∀ g, RH.Thesis.IsWindow ((n : ℝ) + 1) g → RH.Thesis.poleMoment g = 1 →
      m ≤ RH.Thesis.weilForm (n : ℝ) g) (hn : 1 ≤ n) :
    ∀ g, RH.Thesis.IsWindow ((n : ℝ) + 1) g → RH.Thesis.poleMoment g = 0 → 0 ≤ RH.Thesis.weilForm (n : ℝ) g := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact photonFree_of_bddBelow_vendored (by linarith) hbdd

/-- **RH as a lower bound on the pole hyperplane.** `RiemannHypothesis` holds exactly when, for every `n ≥ 2`, `weilForm n` is bounded below by some constant on the level-`(n+1)` windows with pole moment 1. Through the sealed `riemannHypothesis_of_widen_core` one way, and `stability_iff_rh`, `RH.Hub.hub`, `weilForm_succ_eq` (bound 0) the other. -/
theorem rh_iff_bddBelow_vendored :
    RiemannHypothesis ↔ ∀ n : ℕ, 2 ≤ n → ∃ m : ℝ, ∀ g, RH.Thesis.IsWindow ((n : ℝ) + 1) g →
      RH.Thesis.poleMoment g = 1 → m ≤ RH.Thesis.weilForm (n : ℝ) g := by
  constructor
  · intro hRH n hn
    have hS : RH.Thesis.StabilityHypothesis :=
      RH.Thesis.TheSwing.stability_iff_rh.2 ((RH.Hub.hub.out 1 2).1 hRH)
    refine ⟨0, fun g hg _ => ?_⟩
    rw [← RH.Stitch.TransferStep.weilForm_succ_eq hn hg]
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    exact hS _ (by linarith) g hg
  · intro h
    exact RH.Stitch.riemannHypothesis_of_widen_core fun n hn _ g hg hM =>
      widen_core_of_bddBelow_vendored (h n hn) (by omega) g hg hM



/-- **The magic constant is the photon depth.** A magic certificate `WeilMagicP x` (the Euler-completed kernel plus far cosines plus `c` times the photon kernel, pointwise `≥ 0`) gives `weilForm x g ≥ (2 − c) M₀(g)²` for every level-`x` window, photon-free or not: the photon kernel reads the pole (`photon_reads_pole`), the far cosines read nothing. -/
theorem weilForm_ge_of_magicP_vendored {x : ℝ} (hx : 1 < x) (C : RH.Hammer.WeilCohnElkies.WeilMagicP x) {g : ℝ → ℝ} (hg : RH.Thesis.IsWindow x g) :
    (2 - C.c) * RH.Thesis.poleMoment g ^ 2 ≤ RH.Thesis.weilForm x g := by
  set D : ℝ → ℝ := fun τ => ∑ j, C.d j * Real.cos (τ * C.s j)
  have hK := RH.Hammer.WeilCohnElkies.integrableOn_sq_Ex hg
  have hKx := RH.Hammer.WeilCohnElkies.integrableOn_sq_Kx hg
  have hD := RH.Hammer.WeilCohnElkies.integrableOn_sq_cossum hg C.d C.s
  have hD0 := RH.Hammer.WeilCohnElkies.spectral_cossum_far hg C.d C.s C.farS
  obtain ⟨hP, hP0⟩ := RH.Hammer.WeilCohnElkies.photon_reads_pole hg (le_refl (Real.log x))
  have hsum : ∫ τ in Set.Ioi (0:ℝ), RH.Thesis.cosTransform g τ ^ 2 * (RH.Hammer.WeilCohnElkies.Ex x τ + D τ + C.c * RH.Hammer.WeilCohnElkies.photonK (Real.log x) τ)
      = (∫ τ in Set.Ioi (0:ℝ), RH.Thesis.cosTransform g τ ^ 2 * RH.Hammer.WeilCohnElkies.Ex x τ)
        + (∫ τ in Set.Ioi (0:ℝ), RH.Thesis.cosTransform g τ ^ 2 * D τ)
        + C.c * ∫ τ in Set.Ioi (0:ℝ), RH.Thesis.cosTransform g τ ^ 2 * RH.Hammer.WeilCohnElkies.photonK (Real.log x) τ := by
    have h3 : IntegrableOn (fun τ => RH.Thesis.cosTransform g τ ^ 2 * RH.Hammer.WeilCohnElkies.Ex x τ + RH.Thesis.cosTransform g τ ^ 2 * D τ) (Set.Ioi 0) :=
      hK.add hD
    have h4 : IntegrableOn (fun τ => C.c * (RH.Thesis.cosTransform g τ ^ 2 * RH.Hammer.WeilCohnElkies.photonK (Real.log x) τ)) (Set.Ioi 0) :=
      hP.const_mul C.c
    calc ∫ τ in Set.Ioi (0:ℝ), RH.Thesis.cosTransform g τ ^ 2 * (RH.Hammer.WeilCohnElkies.Ex x τ + D τ + C.c * RH.Hammer.WeilCohnElkies.photonK (Real.log x) τ)
        = ∫ τ in Set.Ioi (0:ℝ), ((RH.Thesis.cosTransform g τ ^ 2 * RH.Hammer.WeilCohnElkies.Ex x τ + RH.Thesis.cosTransform g τ ^ 2 * D τ)
            + C.c * (RH.Thesis.cosTransform g τ ^ 2 * RH.Hammer.WeilCohnElkies.photonK (Real.log x) τ)) := by congr 1; ext τ; ring
      _ = (∫ τ in Set.Ioi (0:ℝ), (RH.Thesis.cosTransform g τ ^ 2 * RH.Hammer.WeilCohnElkies.Ex x τ + RH.Thesis.cosTransform g τ ^ 2 * D τ))
            + ∫ τ in Set.Ioi (0:ℝ), C.c * (RH.Thesis.cosTransform g τ ^ 2 * RH.Hammer.WeilCohnElkies.photonK (Real.log x) τ) := integral_add h3 h4
      _ = _ := by rw [integral_add hK hD, integral_const_mul]
  have hnn : 0 ≤ ∫ τ in Set.Ioi (0:ℝ), RH.Thesis.cosTransform g τ ^ 2 * (RH.Hammer.WeilCohnElkies.Ex x τ + D τ + C.c * RH.Hammer.WeilCohnElkies.photonK (Real.log x) τ) :=
    setIntegral_nonneg measurableSet_Ioi fun τ hτ => mul_nonneg (sq_nonneg _) (C.lift τ hτ)
  rw [hsum, hD0, hP0, RH.Hammer.WeilCohnElkies.integral_sq_Ex hx hg] at hnn
  have hW := RH.Hammer.WeilCohnElkies.weilForm_eq_kernel_photon hg
  have hsplit : ∫ τ in Set.Ioi (0:ℝ), RH.Thesis.cosTransform g τ ^ 2 * (RH.Hammer.WeilCohnElkies.Kx x τ + 2 * RH.Hammer.WeilCohnElkies.photonK (Real.log x) τ)
      = (∫ τ in Set.Ioi (0:ℝ), RH.Thesis.cosTransform g τ ^ 2 * RH.Hammer.WeilCohnElkies.Kx x τ) + 2 * (Real.pi * RH.Thesis.poleMoment g ^ 2) := by
    rw [← hP0, ← integral_const_mul, ← integral_add hKx (hP.const_mul 2)]
    congr 1; ext τ; ring
  rw [hsplit] at hW
  have hpi : 0 < Real.pi := Real.pi_pos
  have : RH.Thesis.weilForm x g = (1 / Real.pi) * (∫ τ in Set.Ioi (0:ℝ), RH.Thesis.cosTransform g τ ^ 2 * RH.Hammer.WeilCohnElkies.Kx x τ) + 2 * RH.Thesis.poleMoment g ^ 2 := by
    rw [hW]; field_simp
  rw [this]
  have h5 : 0 ≤ (1 / Real.pi) * ((∫ τ in Set.Ioi (0:ℝ), RH.Thesis.cosTransform g τ ^ 2 * RH.Hammer.WeilCohnElkies.Kx x τ) + 0 + C.c * (Real.pi * RH.Thesis.poleMoment g ^ 2)) :=
    mul_nonneg (by positivity) hnn
  have e : (1 / Real.pi) * ((∫ τ in Set.Ioi (0:ℝ), RH.Thesis.cosTransform g τ ^ 2 * RH.Hammer.WeilCohnElkies.Kx x τ) + 0 + C.c * (Real.pi * RH.Thesis.poleMoment g ^ 2))
      = (1 / Real.pi) * (∫ τ in Set.Ioi (0:ℝ), RH.Thesis.cosTransform g τ ^ 2 * RH.Hammer.WeilCohnElkies.Kx x τ) + C.c * RH.Thesis.poleMoment g ^ 2 := by
    field_simp; ring
  rw [e] at h5
  linarith


/-- With a magic certificate of photon constant `c > 0` at level `x`, every span of level-`x` windows with a photon of negative energy has energy `R ≤ −1/c`. The certificate's `c` bounds the photon depth `1/|R|` of every span. -/
theorem energy_le_of_magicP_vendored [DecidableEq ι] {x : ℝ} (hx : 1 < x) (C : RH.Hammer.WeilCohnElkies.WeilMagicP x)
    {φ : ι → ℝ → ℝ} (hφ : ∀ i, RH.Thesis.IsWindow x (φ i)) (x₀ : ι → ℝ)
    (hx₀ : RH.ConnectWeil.gram x φ *ᵥ x₀ = RH.ConnectWeil.poleVec φ)
    (hR : RH.ConnectWeil.poleVec φ ⬝ᵥ x₀ < 0) (hc : 0 < C.c) :
    RH.ConnectWeil.poleVec φ ⬝ᵥ x₀ ≤ -1 / C.c := by
  have hdeep : ∀ v, 0 ≤ v ⬝ᵥ (RH.ConnectWeil.gram x φ *ᵥ v) + C.c * (RH.ConnectWeil.poleVec φ ⬝ᵥ v) ^ 2 := by
    intro v
    have h1 := weilForm_ge_of_magicP_vendored hx C (isWindow_combo_vendored hφ v)
    rw [RH.ConnectWeil.weilForm_combo_all hφ x v, RH.ConnectWeil.poleMoment_combo' hφ v] at h1
    linarith
  have := ((deep_iff_vendored (gram_symm_vendored hφ x) _ x₀ hx₀ hR.ne C.c).1 hdeep).2
  rw [div_le_iff_of_neg hR] at this
  rw [le_div_iff₀ hc]; linarith

/-- A magic certificate with photon constant `c ≤ 2` gives whole-form positivity at level `x` (the energy margin `R ≤ −1/2`); any `c` gives photon-free positivity. -/
theorem fullLevel_of_magicP_vendored {x : ℝ} (hx : 1 < x) (C : RH.Hammer.WeilCohnElkies.WeilMagicP x) (hc : C.c ≤ 2)
    {g : ℝ → ℝ} (hg : RH.Thesis.IsWindow x g) : 0 ≤ RH.Thesis.weilForm x g := by
  have := weilForm_ge_of_magicP_vendored hx C hg
  nlinarith [sq_nonneg (RH.Thesis.poleMoment g)]

end RH.ZQSwitch.OneWindow
