-- MOVED from intake/raw/plans_2026-11-08/level_three/MatrixForm.lean@b75b7a677 (whole file, raw).
import Mathlib
import Vendor.Whole.Nov08.LevelThree.Arch

/-!
# MatrixForm: the level-3 form on a combination of polynomial pieces is `cᵀ M c`

Tom: "Yes, matrix form".

`Arch.lean` gives the level-3 form of one polynomial piece in window space, `W(f) = k(0) ∫ q² + E(q) − √2 log 2 · A_q(log 2)`
(`q = f 1_{(−r,r)}`; `Wpiece`). By polarisation the matrix of the form on pieces `qᵢ = pᵢ 1_{(−r,r)}` is
`Mᵢⱼ = (W(pᵢ + pⱼ) − W(pᵢ − pⱼ))/4` (`Mw`), each entry a difference of two window-space values, and
`(1/π) ∫₀^∞ (Σ cᵢ qᵢ)^² K₂ = Σᵢ Σⱼ cᵢ cⱼ Mᵢⱼ` (`form_sum_pieces`): the low block of the level-3 certificate as a matrix.

Intake (not built). Compile after `Arch.lean`'s scratch module (`lake env lean -R intake/raw/plans_2026-11-08 -o
.lake/level3_scratch/level_three/Arch.olean intake/raw/plans_2026-11-08/level_three/Arch.lean` under the same `LEAN_PATH`):
`lake env sh -c 'LEAN_PATH=$LEAN_PATH:.lake/level3_scratch lean intake/raw/plans_2026-11-08/level_three/MatrixForm.lean'`.
-/

open MeasureTheory Filter Topology RH.Thesis

namespace RH.LevelThree

/-- The window-space value of the level-3 form on the piece of `f`: `k(0) ∫ q² + E(q) − √2 log 2 · A_q(log 2)`. -/
noncomputable def Wpiece (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  archKernel 0 * (∫ w, piece f r w ^ 2) + RH.Thesis.LevyEnergy.levyEnergy (piece f r)
    - Real.sqrt 2 * Real.log 2 * autocorr (piece f r) (Real.log 2)

/-- The matrix entry by polarisation: `Mᵢⱼ = (W(pᵢ + pⱼ) − W(pᵢ − pⱼ))/4`. -/
noncomputable def Mw {ι : Type*} (p : ι → ℝ → ℝ) (r : ℝ) (i j : ι) : ℝ :=
  (Wpiece (fun w => p i w + p j w) r - Wpiece (fun w => p i w - p j w) r) / 4

/-! ## Linearity -/

theorem piece_add (f g : ℝ → ℝ) (r : ℝ) : piece (fun w => f w + g w) r = fun w => piece f r w + piece g r w := by
  funext w; unfold piece
  by_cases h : w ∈ Set.Ioo (-r) r
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

theorem piece_sub (f g : ℝ → ℝ) (r : ℝ) : piece (fun w => f w - g w) r = fun w => piece f r w - piece g r w := by
  funext w; unfold piece
  by_cases h : w ∈ Set.Ioo (-r) r
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

theorem piece_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (p : ι → ℝ → ℝ) (r : ℝ) :
    piece (fun w => ∑ i ∈ s, c i * p i w) r = fun w => ∑ i ∈ s, c i * piece (p i) r w := by
  funext w; unfold piece
  by_cases h : w ∈ Set.Ioo (-r) r
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

theorem cosTransform_piece_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (r τ : ℝ) :
    cosTransform (piece (fun w => f w + g w) r) τ = cosTransform (piece f r) τ + cosTransform (piece g r) τ := by
  rw [piece_add]; exact cosTransform_add (piece_integrable hf r) (piece_integrable hg r) τ

theorem cosTransform_piece_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (r τ : ℝ) :
    cosTransform (piece (fun w => f w - g w) r) τ = cosTransform (piece f r) τ - cosTransform (piece g r) τ := by
  rw [piece_sub]; exact cosTransform_sub (piece_integrable hf r) (piece_integrable hg r) τ

theorem cosTransform_piece_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) {p : ι → ℝ → ℝ}
    (hp : ∀ i, Continuous (p i)) (r τ : ℝ) :
    cosTransform (piece (fun w => ∑ i ∈ s, c i * p i w) r) τ = ∑ i ∈ s, c i * cosTransform (piece (p i) r) τ := by
  rw [piece_sum]
  unfold cosTransform
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum s fun i _ => (integrable_mul_cos (piece_integrable (hp i) r) τ).const_mul (c i) |>.congr
    (Filter.Eventually.of_forall fun w => by ring)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  congr 1; ext w; ring

/-! ## One piece: integrability and the window-space value -/

theorem integrableOn_sq_K2_piece {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hev : ∀ w, f (-w) = f w) {r : ℝ}
    (hr : 0 < r) :
    IntegrableOn (fun τ => cosTransform (piece f r) τ ^ 2 * RH.RungTwo.K2 τ) (Set.Ioi 0) := by
  have hS := spectral_piece hf hev hr
  have hcos : IntegrableOn (fun τ => cosTransform (piece f r) τ ^ 2 * Real.cos (τ * Real.log 2)) (Set.Ioi 0) := by
    refine hS.sq.mono' ((hS.cont.pow 2).mul (Real.continuous_cos.comp
      (continuous_id.mul continuous_const))).aestronglyMeasurable (Filter.Eventually.of_forall fun τ => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _)
  have h := hS.arch.sub (hcos.const_mul (Real.sqrt 2 * Real.log 2))
  refine h.congr_fun (fun τ _ => ?_) measurableSet_Ioi
  simp only [Pi.sub_apply]; unfold RH.RungTwo.K2; ring

theorem form_piece_W {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hev : ∀ w, f (-w) = f w) {r : ℝ} (hr : 0 < r) :
    (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ), cosTransform (piece f r) τ ^ 2 * RH.RungTwo.K2 τ = Wpiece f r :=
  form_piece hf hev hr

/-! ## Two pieces: the polarised entry -/

/-- **The entry**: for `f, g` smooth and even, `q̂_f q̂_g K₂` is integrable on `(0, ∞)` and
`(1/π) ∫₀^∞ q̂_f q̂_g K₂ = (W(f + g) − W(f − g))/4`. -/
theorem polar_entry {f g : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfe : ∀ w, f (-w) = f w)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hge : ∀ w, g (-w) = g w) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun τ => cosTransform (piece f r) τ * cosTransform (piece g r) τ * RH.RungTwo.K2 τ) (Set.Ioi 0) ∧
      (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ),
          cosTransform (piece f r) τ * cosTransform (piece g r) τ * RH.RungTwo.K2 τ =
        (Wpiece (fun w => f w + g w) r - Wpiece (fun w => f w - g w) r) / 4 := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun w => f w + g w) := hf.add hg
  have hd : ContDiff ℝ (⊤ : ℕ∞) (fun w => f w - g w) := hf.sub hg
  have hse : ∀ w, f (-w) + g (-w) = f w + g w := fun w => by rw [hfe, hge]
  have hde : ∀ w, f (-w) - g (-w) = f w - g w := fun w => by rw [hfe, hge]
  have iS := integrableOn_sq_K2_piece hs hse hr
  have iD := integrableOn_sq_K2_piece hd hde hr
  have eS := cosTransform_piece_add hf.continuous hg.continuous r
  have eD := cosTransform_piece_sub hf.continuous hg.continuous r
  simp only [eS] at iS; simp only [eD] at iD
  have hpt : ∀ τ, cosTransform (piece f r) τ * cosTransform (piece g r) τ * RH.RungTwo.K2 τ =
      ((cosTransform (piece f r) τ + cosTransform (piece g r) τ) ^ 2 * RH.RungTwo.K2 τ -
        (cosTransform (piece f r) τ - cosTransform (piece g r) τ) ^ 2 * RH.RungTwo.K2 τ) / 4 := fun τ => by ring
  have hint : IntegrableOn (fun τ => cosTransform (piece f r) τ * cosTransform (piece g r) τ * RH.RungTwo.K2 τ)
      (Set.Ioi 0) := by
    have h4 : IntegrableOn (fun τ => ((cosTransform (piece f r) τ + cosTransform (piece g r) τ) ^ 2 * RH.RungTwo.K2 τ -
        (cosTransform (piece f r) τ - cosTransform (piece g r) τ) ^ 2 * RH.RungTwo.K2 τ) / 4) (Set.Ioi 0) :=
      (iS.sub iD).div_const 4
    exact IntegrableOn.congr_fun h4 (fun τ _ => (hpt τ).symm) measurableSet_Ioi
  refine ⟨hint, ?_⟩
  have WS := form_piece_W hs hse hr
  have WD := form_piece_W hd hde hr
  simp only [eS] at WS; simp only [eD] at WD
  rw [setIntegral_congr_fun measurableSet_Ioi fun τ _ => hpt τ, integral_div, integral_sub iS iD, ← WS, ← WD]
  ring

/-! ## The matrix form -/

/-- **The level-3 form on a combination of pieces is `cᵀ M c`**: for smooth even `pᵢ` and `r > 0`,
`(1/π) ∫₀^∞ (Σ cᵢ pᵢ 1_{(−r,r)})^² K₂ = Σᵢ Σⱼ cᵢ cⱼ Mᵢⱼ`, `Mᵢⱼ = (W(pᵢ + pⱼ) − W(pᵢ − pⱼ))/4`. -/
theorem form_sum_pieces {ι : Type*} [Fintype ι] (p : ι → ℝ → ℝ) (hp : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (p i))
    (hev : ∀ i w, p i (-w) = p i w) {r : ℝ} (hr : 0 < r) (c : ι → ℝ) :
    (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ),
        cosTransform (piece (fun w => ∑ i, c i * p i w) r) τ ^ 2 * RH.RungTwo.K2 τ =
      ∑ i, ∑ j, c i * c j * Mw p r i j := by
  have e : ∀ τ, cosTransform (piece (fun w => ∑ i, c i * p i w) r) τ = ∑ i, c i * cosTransform (piece (p i) r) τ :=
    cosTransform_piece_sum Finset.univ c (fun i => (hp i).continuous) r
  have hpt : ∀ τ, cosTransform (piece (fun w => ∑ i, c i * p i w) r) τ ^ 2 * RH.RungTwo.K2 τ =
      ∑ i, ∑ j, c i * c j * (cosTransform (piece (p i) r) τ * cosTransform (piece (p j) r) τ * RH.RungTwo.K2 τ) := by
    intro τ
    rw [e, sq, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hij : ∀ i j, IntegrableOn (fun τ => c i * c j *
      (cosTransform (piece (p i) r) τ * cosTransform (piece (p j) r) τ * RH.RungTwo.K2 τ)) (Set.Ioi 0) :=
    fun i j => (polar_entry (hp i) (hev i) (hp j) (hev j) hr).1.const_mul _
  rw [setIntegral_congr_fun measurableSet_Ioi fun τ _ => hpt τ,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hij i j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hij i j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, ← mul_assoc, mul_comm (1 / Real.pi), mul_assoc,
    (polar_entry (hp i) (hev i) (hp j) (hev j) hr).2]
  rfl

end RH.LevelThree
