import Definitions.Def_RH_NaturalHodge
import Theorems.Thm_RH_NaturalHodge_rh_of_natural
import Theorems.Thm_RH_Thesis_CC_window_hasCompactSupport
import Vendor.Nov01.ConnectWeil
import Mathlib.LinearAlgebra.Projection

-- Intake (not built), 2026-11-05: scratch file work_hammer/NaturalOfMeasure.lean of the hammer session (Tom: "hammer in lean",
-- "there is some pretty big stuff there...", "Yes, intake them"), laid under namespace RH.Plans.Hammer.NaturalOfMeasure; `#print axioms` lines dropped.

namespace RH.Plans.Hammer.NaturalOfMeasure

/-! # One positive spectral density, the same at every level, is a natural Hodge realisation

`N = ℝ·H ⊕ {φ : ∫ φ² ρ < ∞}`, `B = a b − (1/π) ∫ φ ψ ρ`, `U g = ĝ`, Fricke `F = id` (windows are even), scaling `ι = id`,
Hecke `T_p (a, φ) = ((p+1) a, 2√p cos(τ log p) φ)`: the photon is the trivial eigenvalue `p + 1`, the primitive part the
tempered multiplier `|2√p cos| ≤ 2√p < p + 1` (Ramanujan's gap). -/

open RH.Thesis RH.NaturalHodge MeasureTheory

section Space
variable (ρ : ℝ → ℝ)

/-- Square-integrable functions against `ρ` on `(0, ∞)`. -/
def L2ρ (hρ0 : ∀ τ, 0 < τ → 0 ≤ ρ τ) (hρm : AEStronglyMeasurable ρ (volume.restrict (Set.Ioi 0))) :
    Submodule ℝ (ℝ → ℝ) where
  carrier := {φ | AEStronglyMeasurable φ (volume.restrict (Set.Ioi 0)) ∧
    IntegrableOn (fun τ => φ τ ^ 2 * ρ τ) (Set.Ioi 0)}
  add_mem' := by
    rintro φ ψ ⟨hφm, hφ⟩ ⟨hψm, hψ⟩
    refine ⟨hφm.add hψm, ?_⟩
    refine ((hφ.const_mul 2).add (hψ.const_mul 2)).mono' (((hφm.add hψm).pow 2).mul hρm) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    have h0 := hρ0 τ hτ
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
    nlinarith [sq_nonneg (φ τ - ψ τ), mul_nonneg (sq_nonneg (φ τ - ψ τ)) h0]
  zero_mem' := ⟨aestronglyMeasurable_const, by simp⟩
  smul_mem' := by
    rintro c φ ⟨hφm, hφ⟩
    refine ⟨hφm.const_smul c, ?_⟩
    refine MeasureTheory.IntegrableOn.congr_fun (hφ.const_mul (c ^ 2)) (fun τ _ => ?_) measurableSet_Ioi
    simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Square-integrable functions against a measure `μ`. -/
def L2μ (μ : Measure ℝ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {φ | AEStronglyMeasurable φ μ ∧ Integrable (fun τ => φ τ ^ 2) μ}
  add_mem' := by
    rintro φ ψ ⟨hφm, hφ⟩ ⟨hψm, hψ⟩
    refine ⟨hφm.add hψm, ?_⟩
    refine ((hφ.const_mul 2).add (hψ.const_mul 2)).mono' ((hφm.add hψm).pow 2) ?_
    refine Filter.Eventually.of_forall fun τ => ?_
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
    nlinarith [sq_nonneg (φ τ - ψ τ)]
  zero_mem' := ⟨aestronglyMeasurable_const, by simp⟩
  smul_mem' := by
    rintro c φ ⟨hφm, hφ⟩
    refine ⟨hφm.const_smul c, ?_⟩
    refine (hφ.const_mul (c ^ 2)).congr (Filter.Eventually.of_forall fun τ => ?_)
    simp only [Pi.smul_apply, smul_eq_mul]; ring

end Space

lemma cosTransform_heckeW {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (p : ℕ) (τ : ℝ) :
    cosTransform (heckeW p g) τ = 2 * Real.sqrt p * Real.cos (τ * Real.log p) * cosTransform g τ := by
  set L := Real.log p
  have hI : ∀ c : ℝ, Integrable (fun w => g w * Real.cos (τ * w + c)) := fun c =>
    (hg.smooth.continuous.mul (Real.continuous_cos.comp ((continuous_const.mul continuous_id).add continuous_const))).integrable_of_hasCompactSupport
      (RH.Thesis.CC.window_hasCompactSupport hg).mul_right
  unfold cosTransform heckeW
  have e1 : ∫ w, g (w + L) * Real.cos (τ * w) = ∫ u, g u * Real.cos (τ * u + (-(τ * L))) := by
    rw [← integral_add_right_eq_self (fun u => g u * Real.cos (τ * u + (-(τ * L)))) L]
    congr 1; ext w; congr 1 <;> ring_nf
  have e2 : ∫ w, g (w - L) * Real.cos (τ * w) = ∫ u, g u * Real.cos (τ * u + τ * L) := by
    rw [← integral_sub_right_eq_self (fun u => g u * Real.cos (τ * u + τ * L)) L]
    congr 1; ext w; congr 1 <;> ring_nf
  have hsplit : (fun w => Real.sqrt p * (g (w + L) + g (w - L)) * Real.cos (τ * w))
      = fun w => Real.sqrt p * (g (w + L) * Real.cos (τ * w) + g (w - L) * Real.cos (τ * w)) := by
    funext w; ring
  have hI1 : Integrable (fun w => g (w + L) * Real.cos (τ * w)) := by
    have := (hI (-(τ * L))).comp_add_right L
    refine this.congr (Filter.Eventually.of_forall fun w => ?_); simp only [Function.comp]; congr 1; ring_nf
  have hI2 : Integrable (fun w => g (w - L) * Real.cos (τ * w)) := by
    have := (hI (τ * L)).comp_sub_right L
    refine this.congr (Filter.Eventually.of_forall fun w => ?_); simp only [Function.comp]; congr 1; ring_nf
  rw [hsplit, integral_const_mul, integral_add hI1 hI2, e1, e2, ← integral_add (hI _) (hI _), ← integral_const_mul]
  rw [← integral_const_mul]
  congr 1; ext u
  rw [Real.cos_add, Real.cos_add, Real.cos_neg, Real.sin_neg]
  ring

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

lemma isWindow_mono {x y : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (hx : 0 < x) (hxy : x ≤ y) : IsWindow y g :=
  ⟨hg.smooth, hg.even, fun w hw => hg.support w (lt_of_le_of_lt (by
    have := Real.log_le_log hx hxy; linarith) hw)⟩

/-- **The natural compact square from one positive density read by every level.** -/
theorem naturalHodge_of_density (ρ : ℝ → ℝ) (hρ0 : ∀ τ, 0 < τ → 0 ≤ ρ τ)
    (hρm : AEStronglyMeasurable ρ (volume.restrict (Set.Ioi 0)))
    (hint : ∀ x, 1 < x → ∀ g, IsWindow x g → IntegrableOn (fun τ => cosTransform g τ ^ 2 * ρ τ) (Set.Ioi 0))
    (hW : ∀ x, 1 < x → ∀ g, IsWindow x g → poleMoment g = 0 →
      weilForm x g = (1 / Real.pi) * ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * ρ τ) :
    Nonempty NaturalHodgeRealisation := by
  classical
  set V := L2ρ ρ hρ0 hρm
  -- the pairing
  have hpair : ∀ φ ψ : V, IntegrableOn (fun τ => (φ : ℝ → ℝ) τ * (ψ : ℝ → ℝ) τ * ρ τ) (Set.Ioi 0) := by
    intro φ ψ
    have h1 := (φ + ψ).2.2; have h2 := φ.2.2; have h3 := ψ.2.2
    refine MeasureTheory.IntegrableOn.congr_fun (((h1.sub h2).sub h3).const_mul (1 / 2)) (fun τ _ => ?_) measurableSet_Ioi
    simp only [Submodule.coe_add, Pi.add_apply, Pi.sub_apply]; ring
  let P : V → V → ℝ := fun φ ψ => (1 / Real.pi) * ∫ τ in Set.Ioi (0:ℝ), (φ : ℝ → ℝ) τ * (ψ : ℝ → ℝ) τ * ρ τ
  have Padd : ∀ φ₁ φ₂ ψ : V, P (φ₁ + φ₂) ψ = P φ₁ ψ + P φ₂ ψ := by
    intro φ₁ φ₂ ψ; simp only [P]; rw [← mul_add, ← integral_add (hpair φ₁ ψ) (hpair φ₂ ψ)]
    congr 1; congr 1; ext τ; simp only [Submodule.coe_add, Pi.add_apply]; ring
  have Psmul : ∀ (c : ℝ) (φ ψ : V), P (c • φ) ψ = c * P φ ψ := by
    intro c φ ψ; simp only [P]
    rw [show (∫ τ in Set.Ioi (0:ℝ), ((c • φ : V) : ℝ → ℝ) τ * (ψ : ℝ → ℝ) τ * ρ τ)
        = c * ∫ τ in Set.Ioi (0:ℝ), (φ : ℝ → ℝ) τ * (ψ : ℝ → ℝ) τ * ρ τ by
        rw [← integral_const_mul]; congr 1; ext τ; simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]; ring]
    ring
  have Psymm : ∀ φ ψ : V, P φ ψ = P ψ φ := by
    intro φ ψ; simp only [P]; congr 1; congr 1; ext τ; ring
  have P0 : ∀ φ : V, P φ 0 = 0 := by intro φ; simp [P]
  -- the form
  let B : LinearMap.BilinForm ℝ (ℝ × V) :=
    LinearMap.mk₂ ℝ (fun u v => u.1 * v.1 - P u.2 v.2)
      (fun u u' v => by simp only [Prod.fst_add, Prod.snd_add, Padd]; ring)
      (fun c u v => by simp only [Prod.smul_fst, Prod.smul_snd, Psmul, smul_eq_mul]; ring)
      (fun u v v' => by simp only [Prod.fst_add, Prod.snd_add]; rw [Psymm, Padd, Psymm u.2 v.2, Psymm u.2 v'.2]; ring)
      (fun c u v => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; rw [Psymm, Psmul, Psymm]; ring)
  -- windows and the Fourier map
  let W : ℝ → Submodule ℝ (ℝ → ℝ) := fun x => if 1 < x then windowSub x else ⊥
  have hWmem : ∀ x, 1 < x → ∀ v : W x, IsWindow x (v : ℝ → ℝ) := by
    intro x hx v; have := v.2; simp only [W, if_pos hx] at this; exact this
  have hWbot : ∀ x, ¬ 1 < x → ∀ v : W x, (v : ℝ → ℝ) = 0 := by
    intro x hx v; have := v.2; simp only [W, if_neg hx, Submodule.mem_bot] at this; exact this
  have hfour : ∀ x (v : W x), cosTransform (v : ℝ → ℝ) ∈ V := by
    intro x v
    by_cases hx : 1 < x
    · exact ⟨(RH.ConnectWeil.cosTransform_continuous (hWmem x hx v)).aestronglyMeasurable,
        hint x hx _ (hWmem x hx v)⟩
    · rw [hWbot x hx v]
      have : cosTransform (0 : ℝ → ℝ) = 0 := by funext τ; simp [cosTransform]
      rw [this]; exact V.zero_mem
  have four_add : ∀ x (v v' : W x), cosTransform ((v + v' : W x) : ℝ → ℝ) = cosTransform v + cosTransform v' := by
    intro x v v'
    by_cases hx : 1 < x
    · funext τ; simp only [Submodule.coe_add, Pi.add_apply]; exact cosTransform_add_win (hWmem x hx v) (hWmem x hx v') τ
    · have e : ∀ u : W x, cosTransform (u : ℝ → ℝ) = 0 := fun u => by
        rw [hWbot x hx u]; funext τ; simp [cosTransform]
      rw [e, e, e, add_zero]
  let Fo : ∀ x, W x →ₗ[ℝ] V := fun x =>
    { toFun := fun v => ⟨cosTransform v, hfour x v⟩
      map_add' := fun v v' => by ext1; simp only [Submodule.coe_add]; exact four_add x v v'
      map_smul' := fun c v => by
        ext1; funext τ
        simp only [Submodule.coe_smul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        exact cosTransform_smul c v τ }
  have hcompl : ∀ x, ∃ q : Submodule ℝ (ℝ → ℝ), IsCompl (W x) q := fun x => Submodule.exists_isCompl (W x)
  let proj : ∀ x, (ℝ → ℝ) →ₗ[ℝ] W x := fun x =>
    Submodule.projectionOnto (W x) (hcompl x).choose (hcompl x).choose_spec
  have hproj : ∀ x, 1 < x → ∀ g, IsWindow x g → ((proj x g : W x) : ℝ → ℝ) = g := by
    intro x hx g hg
    have hmem : g ∈ W x := by simp only [W, if_pos hx]; exact hg
    have := Submodule.projectionOnto_apply_left (hcompl x).choose_spec ⟨g, hmem⟩
    simp only [proj]; rw [this]
  let U : ∀ x, (ℝ → ℝ) →ₗ[ℝ] ℝ × V := fun x => LinearMap.inr ℝ ℝ V ∘ₗ Fo x ∘ₗ proj x
  have hU : ∀ x, 1 < x → ∀ g, IsWindow x g → ((U x g).2 : ℝ → ℝ) = cosTransform g ∧ (U x g).1 = 0 := by
    intro x hx g hg
    refine ⟨?_, rfl⟩
    show cosTransform ((proj x g : W x) : ℝ → ℝ) = cosTransform g
    rw [hproj x hx g hg]
  -- Hecke multiplier
  have hmul : ∀ p : ℕ, ∀ φ : V, (fun τ => 2 * Real.sqrt p * Real.cos (τ * Real.log p) * (φ : ℝ → ℝ) τ) ∈ V := by
    intro p φ
    obtain ⟨hφm, hφ⟩ := φ.2
    refine ⟨((continuous_const.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const))).aestronglyMeasurable).mul
      hφm, ?_⟩
    refine (hφ.const_mul (4 * p)).mono' ?_ ?_
    · exact ((((continuous_const.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const))).aestronglyMeasurable).mul
        hφm).pow 2).mul hρm
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      have h0 := hρ0 τ hτ
      have hs : Real.sqrt p ^ 2 = p := Real.sq_sqrt (Nat.cast_nonneg p)
      have hc := Real.cos_sq_le_one (τ * Real.log p)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have : (2 * Real.sqrt p * Real.cos (τ * Real.log p) * (φ : ℝ → ℝ) τ) ^ 2 * ρ τ
          = 4 * p * (Real.cos (τ * Real.log p) ^ 2) * ((φ : ℝ → ℝ) τ ^ 2 * ρ τ) := by
        rw [show (2 * Real.sqrt p * Real.cos (τ * Real.log p) * (φ : ℝ → ℝ) τ) ^ 2
            = 4 * (Real.sqrt p ^ 2) * Real.cos (τ * Real.log p) ^ 2 * (φ : ℝ → ℝ) τ ^ 2 by ring, hs]; ring
      rw [this]
      have hb : 0 ≤ (φ : ℝ → ℝ) τ ^ 2 * ρ τ := by positivity
      have hp : (0:ℝ) ≤ 4 * p := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hc (mul_nonneg hp hb)]
  let Mp : ℕ → V →ₗ[ℝ] V := fun p =>
    { toFun := fun φ => ⟨_, hmul p φ⟩
      map_add' := fun φ ψ => by ext1; funext τ; simp only [Submodule.coe_add, Pi.add_apply]; ring
      map_smul' := fun c φ => by
        ext1; funext τ
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let T : ℕ → (ℝ × V) →ₗ[ℝ] ℝ × V := fun p => ((p : ℝ) + 1) • LinearMap.inl ℝ ℝ V ∘ₗ LinearMap.fst ℝ ℝ V
    + LinearMap.inr ℝ ℝ V ∘ₗ Mp p ∘ₗ LinearMap.snd ℝ ℝ V
  have hT : ∀ p (u : ℝ × V), (T p u).1 = ((p : ℝ) + 1) * u.1 ∧ T p u = (((p : ℝ) + 1) * u.1, Mp p u.2) := by
    intro p u; simp [T]
  have hUv : ∀ x, 1 < x → ∀ g, IsWindow x g → ∀ τ, ((U x g).2 : ℝ → ℝ) τ = cosTransform g τ :=
    fun x hx g hg τ => congrFun (hU x hx g hg).1 τ
  let NN : ℝ → Type := fun _ => ℝ × V
  let BB : ∀ x, LinearMap.BilinForm ℝ (NN x) := fun _ => B
  let HH : ∀ x, NN x := fun _ => ((1 : ℝ), (0 : V))
  let UU : ∀ x, (ℝ → ℝ) →ₗ[ℝ] NN x := fun x => U x
  let FF : ∀ x, NN x →ₗ[ℝ] NN x := fun x => LinearMap.id
  let TT : ∀ x, ℕ → NN x →ₗ[ℝ] NN x := fun x p => T p
  let II : ∀ x y, NN x →ₗ[ℝ] NN y := fun x y => LinearMap.id
  refine ⟨{ N := NN, B := BB, H := HH,
            U := UU,
            symm := ?_, pos := ?_, orth := ?_, weil_eq := ?_, hodge := ?_,
            nat := {
      F := FF,
      F_invol := ?_,
      F_isom := ?_,
      F_H := ?_,
      F_U := ?_,
      T := TT,
      T_selfAdj := ?_,
      T_F := ?_,
      T_H := ?_,
      T_U := ?_,
      ι := II,
      ι_id := ?_,
      ι_comp := ?_,
      ι_B := ?_,
      ι_H := ?_,
      ι_U := ?_,
      ι_F := ?_,
      ι_T := ?_ } }⟩
  · intro x _ a b; simp only [BB, HH, UU, TT, FF, II, B, LinearMap.mk₂_apply]; rw [Psymm]; ring
  · intro x _; simp only [BB, HH, UU, TT, FF, II, B, LinearMap.mk₂_apply]; rw [P0]; norm_num
  · intro x hx g hg _; simp only [BB, HH, UU, TT, FF, II, B, LinearMap.mk₂_apply]; rw [(hU x hx g hg).2, P0]; ring
  · intro x hx g hg hM
    simp only [BB, HH, UU, TT, FF, II, B, LinearMap.mk₂_apply]; rw [(hU x hx g hg).2]
    simp only [P, hUv x hx g hg]
    rw [hW x hx g hg hM]; ring_nf
  · intro x _ D hD
    simp only [BB, HH, UU, TT, FF, II, B, LinearMap.mk₂_apply] at hD ⊢
    rw [P0] at hD
    have h1 : D.1 = 0 := by simpa using hD
    rw [h1, zero_mul, zero_sub, neg_nonpos]
    simp only [P]
    refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun τ hτ => ?_)
    have := hρ0 τ hτ
    nlinarith [sq_nonneg ((D.2 : ℝ → ℝ) τ)]
  · intro x v; rfl
  · intro x _ a b; rfl
  · intro x _; rfl
  · intro x hx g hg _
    show U x (frickeW g) = U x g
    congr 1; funext w; exact hg.even w
  · intro x _ p _ a b
    simp only [BB, HH, UU, TT, FF, II, B, LinearMap.mk₂_apply, (hT p a).2, (hT p b).2]
    have : P (Mp p a.2) b.2 = P a.2 (Mp p b.2) := by
      simp only [P]; congr 1; congr 1; ext τ; simp only [Mp, LinearMap.coe_mk, AddHom.coe_mk]; ring
    rw [this]; ring
  · intro x p _ a; rfl
  · intro x _ p _
    simp only [TT, HH, UU]
    rw [(hT p _).2]
    show (((p : ℝ) + 1) * (1 : ℝ), Mp p (0 : V)) = ((p : ℝ) + 1) • ((1 : ℝ), (0 : V))
    rw [Prod.smul_mk, smul_eq_mul, smul_zero, map_zero]
  · intro x hx p _ g hg _ hhg
    simp only [TT, HH, UU]
    rw [(hT p _).2]
    ext τ
    · simp [(hU x hx _ hhg).2, (hU x hx g hg).2]
    · simp only [Mp, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hUv x hx _ hhg, hUv x hx g hg, cosTransform_heckeW hg]
  · intro x v; rfl
  · intro x y z _ _ _ v; rfl
  · intro x y _ _ a b; rfl
  · intro x y _ _; rfl
  · intro x y hx hxy g hg _
    show U x g = U y g
    have hy : 1 < y := lt_of_lt_of_le hx hxy
    have hgy : IsWindow y g := isWindow_mono hg (by linarith) hxy
    ext τ
    · rw [(hU x hx g hg).2, (hU y hy g hgy).2]
    · rw [hUv x hx g hg, hUv y hy g hgy]
  · intro x y _ _ v; rfl
  · intro x y _ _ p _ v; rfl

/-- **RH from one positive density read by every level, through the natural compact square.** -/
theorem riemannHypothesis_of_density (ρ : ℝ → ℝ) (hρ0 : ∀ τ, 0 < τ → 0 ≤ ρ τ)
    (hρm : AEStronglyMeasurable ρ (volume.restrict (Set.Ioi 0)))
    (hint : ∀ x, 1 < x → ∀ g, IsWindow x g → IntegrableOn (fun τ => cosTransform g τ ^ 2 * ρ τ) (Set.Ioi 0))
    (hW : ∀ x, 1 < x → ∀ g, IsWindow x g → poleMoment g = 0 →
      weilForm x g = (1 / Real.pi) * ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * ρ τ) :
    _root_.RiemannHypothesis :=
  RH.NaturalHodge.rh_of_natural (naturalHodge_of_density ρ hρ0 hρm hint hW).some

/-- **The natural compact square from one positive measure read by every level** (the zeros' spectral measure under RH). -/
theorem naturalHodge_of_measure (μ : Measure ℝ)
    (hint : ∀ x, 1 < x → ∀ g, IsWindow x g → Integrable (fun τ => cosTransform g τ ^ 2) μ)
    (hW : ∀ x, 1 < x → ∀ g, IsWindow x g → poleMoment g = 0 →
      weilForm x g = (1 / Real.pi) * ∫ τ, cosTransform g τ ^ 2 ∂μ) :
    Nonempty NaturalHodgeRealisation := by
  classical
  set V := L2μ μ
  -- the pairing
  have hpair : ∀ φ ψ : V, Integrable (fun τ => (φ : ℝ → ℝ) τ * (ψ : ℝ → ℝ) τ) μ := by
    intro φ ψ
    have h1 := (φ + ψ).2.2; have h2 := φ.2.2; have h3 := ψ.2.2
    refine (((h1.sub h2).sub h3).const_mul (1 / 2)).congr (Filter.Eventually.of_forall fun τ => ?_)
    simp only [Submodule.coe_add, Pi.add_apply, Pi.sub_apply]; ring
  let P : V → V → ℝ := fun φ ψ => (1 / Real.pi) * ∫ τ, (φ : ℝ → ℝ) τ * (ψ : ℝ → ℝ) τ ∂μ
  have Padd : ∀ φ₁ φ₂ ψ : V, P (φ₁ + φ₂) ψ = P φ₁ ψ + P φ₂ ψ := by
    intro φ₁ φ₂ ψ; simp only [P]; rw [← mul_add, ← integral_add (hpair φ₁ ψ) (hpair φ₂ ψ)]
    congr 1; congr 1; ext τ; simp only [Submodule.coe_add, Pi.add_apply]; ring
  have Psmul : ∀ (c : ℝ) (φ ψ : V), P (c • φ) ψ = c * P φ ψ := by
    intro c φ ψ; simp only [P]
    rw [show (∫ τ, ((c • φ : V) : ℝ → ℝ) τ * (ψ : ℝ → ℝ) τ ∂μ)
        = c * ∫ τ, (φ : ℝ → ℝ) τ * (ψ : ℝ → ℝ) τ ∂μ by
        rw [← integral_const_mul]; congr 1; ext τ; simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]; ring]
    ring
  have Psymm : ∀ φ ψ : V, P φ ψ = P ψ φ := by
    intro φ ψ; simp only [P]; congr 1; congr 1; ext τ; ring
  have P0 : ∀ φ : V, P φ 0 = 0 := by intro φ; simp [P]
  -- the form
  let B : LinearMap.BilinForm ℝ (ℝ × V) :=
    LinearMap.mk₂ ℝ (fun u v => u.1 * v.1 - P u.2 v.2)
      (fun u u' v => by simp only [Prod.fst_add, Prod.snd_add, Padd]; ring)
      (fun c u v => by simp only [Prod.smul_fst, Prod.smul_snd, Psmul, smul_eq_mul]; ring)
      (fun u v v' => by simp only [Prod.fst_add, Prod.snd_add]; rw [Psymm, Padd, Psymm u.2 v.2, Psymm u.2 v'.2]; ring)
      (fun c u v => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; rw [Psymm, Psmul, Psymm]; ring)
  -- windows and the Fourier map
  let W : ℝ → Submodule ℝ (ℝ → ℝ) := fun x => if 1 < x then windowSub x else ⊥
  have hWmem : ∀ x, 1 < x → ∀ v : W x, IsWindow x (v : ℝ → ℝ) := by
    intro x hx v; have := v.2; simp only [W, if_pos hx] at this; exact this
  have hWbot : ∀ x, ¬ 1 < x → ∀ v : W x, (v : ℝ → ℝ) = 0 := by
    intro x hx v; have := v.2; simp only [W, if_neg hx, Submodule.mem_bot] at this; exact this
  have hfour : ∀ x (v : W x), cosTransform (v : ℝ → ℝ) ∈ V := by
    intro x v
    by_cases hx : 1 < x
    · exact ⟨(RH.ConnectWeil.cosTransform_continuous (hWmem x hx v)).aestronglyMeasurable,
        hint x hx _ (hWmem x hx v)⟩
    · rw [hWbot x hx v]
      have : cosTransform (0 : ℝ → ℝ) = 0 := by funext τ; simp [cosTransform]
      rw [this]; exact V.zero_mem
  have four_add : ∀ x (v v' : W x), cosTransform ((v + v' : W x) : ℝ → ℝ) = cosTransform v + cosTransform v' := by
    intro x v v'
    by_cases hx : 1 < x
    · funext τ; simp only [Submodule.coe_add, Pi.add_apply]; exact cosTransform_add_win (hWmem x hx v) (hWmem x hx v') τ
    · have e : ∀ u : W x, cosTransform (u : ℝ → ℝ) = 0 := fun u => by
        rw [hWbot x hx u]; funext τ; simp [cosTransform]
      rw [e, e, e, add_zero]
  let Fo : ∀ x, W x →ₗ[ℝ] V := fun x =>
    { toFun := fun v => ⟨cosTransform v, hfour x v⟩
      map_add' := fun v v' => by ext1; simp only [Submodule.coe_add]; exact four_add x v v'
      map_smul' := fun c v => by
        ext1; funext τ
        simp only [Submodule.coe_smul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        exact cosTransform_smul c v τ }
  have hcompl : ∀ x, ∃ q : Submodule ℝ (ℝ → ℝ), IsCompl (W x) q := fun x => Submodule.exists_isCompl (W x)
  let proj : ∀ x, (ℝ → ℝ) →ₗ[ℝ] W x := fun x =>
    Submodule.projectionOnto (W x) (hcompl x).choose (hcompl x).choose_spec
  have hproj : ∀ x, 1 < x → ∀ g, IsWindow x g → ((proj x g : W x) : ℝ → ℝ) = g := by
    intro x hx g hg
    have hmem : g ∈ W x := by simp only [W, if_pos hx]; exact hg
    have := Submodule.projectionOnto_apply_left (hcompl x).choose_spec ⟨g, hmem⟩
    simp only [proj]; rw [this]
  let U : ∀ x, (ℝ → ℝ) →ₗ[ℝ] ℝ × V := fun x => LinearMap.inr ℝ ℝ V ∘ₗ Fo x ∘ₗ proj x
  have hU : ∀ x, 1 < x → ∀ g, IsWindow x g → ((U x g).2 : ℝ → ℝ) = cosTransform g ∧ (U x g).1 = 0 := by
    intro x hx g hg
    refine ⟨?_, rfl⟩
    show cosTransform ((proj x g : W x) : ℝ → ℝ) = cosTransform g
    rw [hproj x hx g hg]
  -- Hecke multiplier
  have hmul : ∀ p : ℕ, ∀ φ : V, (fun τ => 2 * Real.sqrt p * Real.cos (τ * Real.log p) * (φ : ℝ → ℝ) τ) ∈ V := by
    intro p φ
    obtain ⟨hφm, hφ⟩ := φ.2
    have hcm : AEStronglyMeasurable (fun τ : ℝ => 2 * Real.sqrt p * Real.cos (τ * Real.log p)) μ :=
      (continuous_const.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const))).aestronglyMeasurable
    refine ⟨hcm.mul hφm, (hφ.const_mul (4 * p)).mono' ((hcm.mul hφm).pow 2) (Filter.Eventually.of_forall fun τ => ?_)⟩
    have hs : Real.sqrt p ^ 2 = p := Real.sq_sqrt (Nat.cast_nonneg p)
    have hc := Real.cos_sq_le_one (τ * Real.log p)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have : (2 * Real.sqrt p * Real.cos (τ * Real.log p) * (φ : ℝ → ℝ) τ) ^ 2
        = 4 * p * (Real.cos (τ * Real.log p) ^ 2) * ((φ : ℝ → ℝ) τ ^ 2) := by
      rw [show (2 * Real.sqrt p * Real.cos (τ * Real.log p) * (φ : ℝ → ℝ) τ) ^ 2
          = 4 * (Real.sqrt p ^ 2) * Real.cos (τ * Real.log p) ^ 2 * (φ : ℝ → ℝ) τ ^ 2 by ring, hs]
    rw [this]
    have hb : 0 ≤ (φ : ℝ → ℝ) τ ^ 2 := by positivity
    have hp : (0:ℝ) ≤ 4 * p := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hc (mul_nonneg hp hb)]
  let Mp : ℕ → V →ₗ[ℝ] V := fun p =>
    { toFun := fun φ => ⟨_, hmul p φ⟩
      map_add' := fun φ ψ => by ext1; funext τ; simp only [Submodule.coe_add, Pi.add_apply]; ring
      map_smul' := fun c φ => by
        ext1; funext τ
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let T : ℕ → (ℝ × V) →ₗ[ℝ] ℝ × V := fun p => ((p : ℝ) + 1) • LinearMap.inl ℝ ℝ V ∘ₗ LinearMap.fst ℝ ℝ V
    + LinearMap.inr ℝ ℝ V ∘ₗ Mp p ∘ₗ LinearMap.snd ℝ ℝ V
  have hT : ∀ p (u : ℝ × V), (T p u).1 = ((p : ℝ) + 1) * u.1 ∧ T p u = (((p : ℝ) + 1) * u.1, Mp p u.2) := by
    intro p u; simp [T]
  have hUv : ∀ x, 1 < x → ∀ g, IsWindow x g → ∀ τ, ((U x g).2 : ℝ → ℝ) τ = cosTransform g τ :=
    fun x hx g hg τ => congrFun (hU x hx g hg).1 τ
  let NN : ℝ → Type := fun _ => ℝ × V
  let BB : ∀ x, LinearMap.BilinForm ℝ (NN x) := fun _ => B
  let HH : ∀ x, NN x := fun _ => ((1 : ℝ), (0 : V))
  let UU : ∀ x, (ℝ → ℝ) →ₗ[ℝ] NN x := fun x => U x
  let FF : ∀ x, NN x →ₗ[ℝ] NN x := fun x => LinearMap.id
  let TT : ∀ x, ℕ → NN x →ₗ[ℝ] NN x := fun x p => T p
  let II : ∀ x y, NN x →ₗ[ℝ] NN y := fun x y => LinearMap.id
  refine ⟨{ N := NN, B := BB, H := HH,
            U := UU,
            symm := ?_, pos := ?_, orth := ?_, weil_eq := ?_, hodge := ?_,
            nat := {
      F := FF,
      F_invol := ?_,
      F_isom := ?_,
      F_H := ?_,
      F_U := ?_,
      T := TT,
      T_selfAdj := ?_,
      T_F := ?_,
      T_H := ?_,
      T_U := ?_,
      ι := II,
      ι_id := ?_,
      ι_comp := ?_,
      ι_B := ?_,
      ι_H := ?_,
      ι_U := ?_,
      ι_F := ?_,
      ι_T := ?_ } }⟩
  · intro x _ a b; simp only [BB, HH, UU, TT, FF, II, B, LinearMap.mk₂_apply]; rw [Psymm]; ring
  · intro x _; simp only [BB, HH, UU, TT, FF, II, B, LinearMap.mk₂_apply]; rw [P0]; norm_num
  · intro x hx g hg _; simp only [BB, HH, UU, TT, FF, II, B, LinearMap.mk₂_apply]; rw [(hU x hx g hg).2, P0]; ring
  · intro x hx g hg hM
    simp only [BB, HH, UU, TT, FF, II, B, LinearMap.mk₂_apply]; rw [(hU x hx g hg).2]
    simp only [P, hUv x hx g hg]
    rw [hW x hx g hg hM]; ring_nf
  · intro x _ D hD
    simp only [BB, HH, UU, TT, FF, II, B, LinearMap.mk₂_apply] at hD ⊢
    rw [P0] at hD
    have h1 : D.1 = 0 := by simpa using hD
    rw [h1, zero_mul, zero_sub, neg_nonpos]
    simp only [P]
    exact mul_nonneg (by positivity) (integral_nonneg fun τ => mul_self_nonneg _)
  · intro x v; rfl
  · intro x _ a b; rfl
  · intro x _; rfl
  · intro x hx g hg _
    show U x (frickeW g) = U x g
    congr 1; funext w; exact hg.even w
  · intro x _ p _ a b
    simp only [BB, HH, UU, TT, FF, II, B, LinearMap.mk₂_apply, (hT p a).2, (hT p b).2]
    have : P (Mp p a.2) b.2 = P a.2 (Mp p b.2) := by
      simp only [P]; congr 1; congr 1; ext τ; simp only [Mp, LinearMap.coe_mk, AddHom.coe_mk]; ring
    rw [this]; ring
  · intro x p _ a; rfl
  · intro x _ p _
    simp only [TT, HH, UU]
    rw [(hT p _).2]
    show (((p : ℝ) + 1) * (1 : ℝ), Mp p (0 : V)) = ((p : ℝ) + 1) • ((1 : ℝ), (0 : V))
    rw [Prod.smul_mk, smul_eq_mul, smul_zero, map_zero]
  · intro x hx p _ g hg _ hhg
    simp only [TT, HH, UU]
    rw [(hT p _).2]
    ext τ
    · simp [(hU x hx _ hhg).2, (hU x hx g hg).2]
    · simp only [Mp, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hUv x hx _ hhg, hUv x hx g hg, cosTransform_heckeW hg]
  · intro x v; rfl
  · intro x y z _ _ _ v; rfl
  · intro x y _ _ a b; rfl
  · intro x y _ _; rfl
  · intro x y hx hxy g hg _
    show U x g = U y g
    have hy : 1 < y := lt_of_lt_of_le hx hxy
    have hgy : IsWindow y g := isWindow_mono hg (by linarith) hxy
    ext τ
    · rw [(hU x hx g hg).2, (hU y hy g hgy).2]
    · rw [hUv x hx g hg, hUv y hy g hgy]
  · intro x y _ _ v; rfl
  · intro x y _ _ p _ v; rfl

theorem riemannHypothesis_of_measure (μ : Measure ℝ)
    (hint : ∀ x, 1 < x → ∀ g, IsWindow x g → Integrable (fun τ => cosTransform g τ ^ 2) μ)
    (hW : ∀ x, 1 < x → ∀ g, IsWindow x g → poleMoment g = 0 →
      weilForm x g = (1 / Real.pi) * ∫ τ, cosTransform g τ ^ 2 ∂μ) :
    _root_.RiemannHypothesis :=
  RH.NaturalHodge.rh_of_natural (naturalHodge_of_measure μ hint hW).some

end RH.Plans.Hammer.NaturalOfMeasure
