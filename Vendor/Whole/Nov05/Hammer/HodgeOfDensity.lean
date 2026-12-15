-- MOVED from intake/raw/plans_2026-11-05/hammer/HodgeOfDensity.lean@b75b7a677 (whole file, raw).
import Definitions.Def_RH_HodgeRealisation
import Theorems.Thm_RH_HodgeRealisation_rh_of_hodgeRealisation
import Theorems.Thm_RH_Thesis_CC_window_hasCompactSupport
import Mathlib.LinearAlgebra.Projection

-- Intake (not built), 2026-11-05: scratch file work_hammer/HodgeOfDensity.lean of the hammer session (Tom: "hammer in lean",
-- "there is some pretty big stuff there...", "Yes, intake them"), laid under namespace RH.Plans.Hammer.HodgeOfDensity; `#print axioms` lines dropped.

namespace RH.Plans.Hammer.HodgeOfDensity

/-! # A positive spectral density is a Hodge realisation (the compact square, built)

If at every level `x > 1` some density `ρ_x ≥ 0` on `(0, ∞)` reads Weil's form on photon-free windows,
`weilForm x g = (1/π) ∫ ĝ² ρ_x`, then `N x = ℝ · H ⊕ {level-x windows}`, `B((a,f),(b,h)) = a b − (1/π) ∫ f̂ ĥ ρ_x`,
`H = (1, 0)`, `U g = (0, proj g)` is a `HodgeRealisation`: the photon is the ample line, `L²(ρ_x)` is the primitive part,
and the Hodge index is the positivity of `ρ_x`. A magic certificate is exactly such a `ρ_x`. -/

open RH.Thesis RH.HodgeRealisation MeasureTheory

/-- The level-`x` windows form a subspace. -/
def windowSub (x : ℝ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {g | IsWindow x g}
  add_mem' := fun {f g} hf hg =>
    ⟨hf.smooth.add hg.smooth, fun w => by simp [hf.even w, hg.even w],
      fun w hw => by simp [hf.support w hw, hg.support w hw]⟩
  zero_mem' := ⟨contDiff_const, fun _ => rfl, fun _ _ => rfl⟩
  smul_mem' := fun c f hf =>
    ⟨contDiff_const.smul hf.smooth, fun w => by simp [hf.even w], fun w hw => by simp [hf.support w hw]⟩

lemma integrable_window_cos {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (τ : ℝ) :
    Integrable (fun w => g w * Real.cos (τ * w)) :=
  (hg.smooth.continuous.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport
    (RH.Thesis.CC.window_hasCompactSupport hg).mul_right

lemma cosTransform_add_win {x : ℝ} {f g : ℝ → ℝ} (hf : IsWindow x f) (hg : IsWindow x g) (τ : ℝ) :
    cosTransform (f + g) τ = cosTransform f τ + cosTransform g τ := by
  unfold cosTransform
  rw [← integral_add (integrable_window_cos hf τ) (integrable_window_cos hg τ)]
  congr 1; ext w; simp only [Pi.add_apply]; ring

lemma cosTransform_smul (c : ℝ) (f : ℝ → ℝ) (τ : ℝ) : cosTransform (c • f) τ = c * cosTransform f τ := by
  unfold cosTransform; rw [← integral_const_mul]; congr 1; ext w; simp only [Pi.smul_apply, smul_eq_mul]; ring

section Build
variable (ρ : ℝ → ℝ → ℝ)
  (hint : ∀ x, 1 < x → ∀ g, IsWindow x g → IntegrableOn (fun τ => cosTransform g τ ^ 2 * ρ x τ) (Set.Ioi 0))

/-- The window pairing `(1/π) ∫ f̂ ĥ ρ_x`, by polarization. -/
noncomputable def winPair (x : ℝ) (f h : ℝ → ℝ) : ℝ :=
  (1 / Real.pi) * ∫ τ in Set.Ioi (0:ℝ), cosTransform f τ * cosTransform h τ * ρ x τ

include hint in
lemma integrableOn_pair {x : ℝ} (hx : 1 < x) {f h : ℝ → ℝ} (hf : IsWindow x f) (hh : IsWindow x h) :
    IntegrableOn (fun τ => cosTransform f τ * cosTransform h τ * ρ x τ) (Set.Ioi 0) := by
  have hfh : IsWindow x (f + h) := (windowSub x).add_mem hf hh
  have e : ∀ τ, cosTransform f τ * cosTransform h τ * ρ x τ
      = (1 / 2) * (cosTransform (f + h) τ ^ 2 * ρ x τ - cosTransform f τ ^ 2 * ρ x τ
          - cosTransform h τ ^ 2 * ρ x τ) := by
    intro τ; rw [cosTransform_add_win hf hh]; ring
  refine MeasureTheory.IntegrableOn.congr_fun ((((hint x hx _ hfh).sub (hint x hx _ hf)).sub (hint x hx _ hh)).const_mul
    (1 / 2)) (fun τ _ => (e τ).symm) measurableSet_Ioi

end Build

/-- **The compact square from a positive density.** -/
theorem hodgeRealisation_of_density (ρ : ℝ → ℝ → ℝ)
    (hpos : ∀ x, 1 < x → ∀ τ, 0 < τ → 0 ≤ ρ x τ)
    (hint : ∀ x, 1 < x → ∀ g, IsWindow x g → IntegrableOn (fun τ => cosTransform g τ ^ 2 * ρ x τ) (Set.Ioi 0))
    (hW : ∀ x, 1 < x → ∀ g, IsWindow x g → poleMoment g = 0 →
      weilForm x g = (1 / Real.pi) * ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * ρ x τ) :
    Nonempty HodgeRealisation := by
  classical
  -- the primitive part at level x: windows (only used for x > 1; trivial otherwise)
  let W : ℝ → Submodule ℝ (ℝ → ℝ) := fun x => if 1 < x then windowSub x else ⊥
  have hWmem : ∀ x, 1 < x → ∀ v : W x, IsWindow x (v : ℝ → ℝ) := by
    intro x hx v; have := v.2; simp only [W, if_pos hx] at this; exact this
  have hWbot : ∀ x, ¬ 1 < x → ∀ v : W x, (v : ℝ → ℝ) = 0 := by
    intro x hx v; have := v.2; simp only [W, if_neg hx, Submodule.mem_bot] at this; exact this
  let P : ∀ x, W x → W x → ℝ := fun x f h =>
    if 1 < x then winPair ρ x f h else 0
  have Padd : ∀ x (f₁ f₂ h : W x), P x (f₁ + f₂) h = P x f₁ h + P x f₂ h := by
    intro x f₁ f₂ h
    by_cases hx : 1 < x
    · simp only [P, if_pos hx, winPair, Submodule.coe_add]
      rw [← mul_add, ← integral_add (integrableOn_pair ρ hint hx (hWmem x hx f₁) (hWmem x hx h))
        (integrableOn_pair ρ hint hx (hWmem x hx f₂) (hWmem x hx h))]
      congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
      rw [cosTransform_add_win (hWmem x hx f₁) (hWmem x hx f₂)]; ring
    · simp [P, if_neg hx]
  have Psmul : ∀ x (c : ℝ) (f h : W x), P x (c • f) h = c * P x f h := by
    intro x c f h
    by_cases hx : 1 < x
    · simp only [P, if_pos hx, winPair, Submodule.coe_smul]
      rw [show (∫ τ in Set.Ioi (0:ℝ), cosTransform (c • (f : ℝ → ℝ)) τ * cosTransform h τ * ρ x τ)
          = c * ∫ τ in Set.Ioi (0:ℝ), cosTransform f τ * cosTransform h τ * ρ x τ by
          rw [← integral_const_mul]; congr 1; ext τ; rw [cosTransform_smul]; ring]
      ring
    · simp [P, if_neg hx]
  have Psymm : ∀ x (f h : W x), P x f h = P x h f := by
    intro x f h
    by_cases hx : 1 < x
    · simp only [P, if_pos hx, winPair]; congr 1; congr 1; ext τ; ring
    · simp [P, if_neg hx]
  have P0l : ∀ x (h : W x), P x 0 h = 0 := by
    intro x h; have := Padd x 0 0 h; simp only [add_zero] at this; linarith
  have P0 : ∀ x (f : W x), P x f 0 = 0 := fun x f => by rw [Psymm]; exact P0l x f
  -- the bilinear form on ℝ × W x
  let B : ∀ x, LinearMap.BilinForm ℝ (ℝ × W x) := fun x =>
    LinearMap.mk₂ ℝ (fun u v => u.1 * v.1 - P x u.2 v.2)
      (fun u u' v => by simp only [Prod.fst_add, Prod.snd_add, Padd]; ring)
      (fun c u v => by simp only [Prod.smul_fst, Prod.smul_snd, Psmul, smul_eq_mul]; ring)
      (fun u v v' => by simp only [Prod.fst_add, Prod.snd_add]; rw [Psymm, Padd, Psymm x v.2, Psymm x v'.2]; ring)
      (fun c u v => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; rw [Psymm, Psmul, Psymm]; ring)
  -- a linear projection of all functions onto the windows
  have hcompl : ∀ x, ∃ q : Submodule ℝ (ℝ → ℝ), IsCompl (W x) q := fun x => Submodule.exists_isCompl (W x)
  let q : ∀ x, Submodule ℝ (ℝ → ℝ) := fun x => (hcompl x).choose
  let proj : ∀ x, (ℝ → ℝ) →ₗ[ℝ] W x := fun x => Submodule.projectionOnto (W x) (q x) (hcompl x).choose_spec
  have hproj : ∀ x, 1 < x → ∀ g, IsWindow x g → ((proj x g : W x) : ℝ → ℝ) = g := by
    intro x hx g hg
    have hmem : g ∈ W x := by simp only [W, if_pos hx]; exact hg
    have := Submodule.projectionOnto_apply_left (hcompl x).choose_spec ⟨g, hmem⟩
    simp only [proj]; rw [this]
  refine ⟨{ N := fun x => ℝ × W x, B := B, H := fun x => (1, 0),
            U := fun x => LinearMap.inr ℝ ℝ (W x) ∘ₗ proj x,
            symm := ?_, pos := ?_, hodge := ?_, orth := ?_, weil_eq := ?_ }⟩
  · intro x _ a b
    simp only [B, LinearMap.mk₂_apply]; rw [Psymm]; ring
  · intro x _; simp only [B, LinearMap.mk₂_apply]; rw [P0]; norm_num
  · intro x hx D hD
    simp only [B, LinearMap.mk₂_apply] at hD ⊢
    have h1 : D.1 = 0 := by
      have : P x D.2 0 = 0 := by
        have := Psmul x 0 D.2 0; simp at this; rw [show (0 : W x) = (0:ℝ) • (0 : W x) by simp, Psymm, Psmul]; ring
      simpa [this] using hD
    rw [h1]
    simp only [P, if_pos hx, winPair, zero_mul, zero_sub, neg_nonpos]
    refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun τ hτ => ?_)
    have := hpos x hx τ hτ
    nlinarith [sq_nonneg (cosTransform (D.2 : ℝ → ℝ) τ)]
  · intro x _ g _ _
    simp only [B, LinearMap.mk₂_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.inr_apply]
    rw [P0]; ring
  · intro x hx g hg hM
    simp only [B, LinearMap.mk₂_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.inr_apply, mul_zero,
      zero_sub, neg_neg, P, if_pos hx, winPair]
    rw [hproj x hx g hg, hW x hx g hg hM]
    congr 1; congr 1; ext τ; ring

end RH.Plans.Hammer.HodgeOfDensity
