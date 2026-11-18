-- VENDORED from intake/raw/plans_2026-11-17/real_axis_door/Mollify.lean@72813f35b (whole file, sealed as it is; source sha256 9d28394a295aa3d9720d74a6b3bed4e0bd0b0b6ba2673255abb776d51d4231b9): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
/-
Convolution by an even window moves across the whole-line Weil form (`NOTES.md` §8, way B).

For an even window `ρ`, a window `g` and an integrable `θ` vanishing outside a bounded interval,
`B_∞(ρ ⋆ g, θ) = B_∞(g, ρ ⋆ θ)`. The three parts of the form: the pole moment of a convolution is the product of
the pole moments; the cosine transform of `ρ ⋆ f` is the product of the cosine transforms; and convolution by an
even function is self-adjoint, which gives the cross-correlations. `ρ ⋆ θ` is a window, so what is known of the form
against windows applies to it although `θ` is only integrable.

Compiled as a module with the folder's `test.sh` (it imports `KernelTail` by stem).
-/
import Vendor.Whole.Nov17.KernelTail

namespace RH.Connections.NullWindow

open MeasureTheory Set Filter Topology RH.Thesis RH.Thesis.Xi RH.ConnectWeil RH.EFBridge
open scoped ArithmeticFunction Convolution

/-! ### Convolution -/

/-- The convolution `(ρ ⋆ f)(w) = ∫ ρ(v) f(w − v) dv`. On the route: the mollifier of the nearly null windows. -/
noncomputable def mol (ρ f : ℝ → ℝ) : ℝ → ℝ := ρ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f

theorem mol_apply (ρ f : ℝ → ℝ) (w : ℝ) : mol ρ f w = ∫ v, ρ v * f (w - v) := by
  unfold mol
  rw [MeasureTheory.convolution_def]
  rfl

theorem mol_apply_swap (ρ f : ℝ → ℝ) (w : ℝ) : mol ρ f w = ∫ t, f t * ρ (w - t) := by
  unfold mol
  rw [MeasureTheory.convolution_mul_swap]
  exact integral_congr_ae (Eventually.of_forall fun t => mul_comm _ _)

theorem mol_apply_even {ρ : ℝ → ℝ} (hρe : ∀ v, ρ (-v) = ρ v) (f : ℝ → ℝ) (w : ℝ) :
    mol ρ f w = ∫ v, ρ v * f (w + v) := by
  rw [mol_apply, ← integral_neg_eq_self (fun v => ρ v * f (w - v))]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  show ρ (-v) * f (w - -v) = ρ v * f (w + v)
  rw [hρe, sub_neg_eq_add]

/-- The pole moment of a convolution is the product of the pole moments. -/
theorem poleMoment_mol (ρ f : ℝ → ℝ) (hρ : Integrable fun v => ρ v * Real.exp (-v / 2))
    (hf : Integrable fun u => f u * Real.exp (-u / 2)) :
    poleMoment (mol ρ f) = poleMoment ρ * poleMoment f := by
  unfold poleMoment
  have key := MeasureTheory.integral_convolution (L := ContinuousLinearMap.mul ℝ ℝ) (μ := volume)
    (ν := volume) hρ hf
  rw [ContinuousLinearMap.mul_apply'] at key
  rw [← key]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  show mol ρ f w * Real.exp (-w / 2) =
    ((fun v => ρ v * Real.exp (-v / 2)) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
      fun u => f u * Real.exp (-u / 2)) w
  rw [mol_apply, MeasureTheory.convolution_def, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [ContinuousLinearMap.mul_apply']
  have h : Real.exp (-w / 2) = Real.exp (-v / 2) * Real.exp (-(w - v) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h]; ring

/-- **Convolution by an even compactly supported continuous `ρ` is self-adjoint**: `∫ (ρ ⋆ g) F = ∫ g (ρ ⋆ F)`, for
`g` continuous with compact support and `F` only locally integrable. On the route: it moves the mollifier from the
window to the rough function. -/
theorem mol_adjoint {ρ g F : ℝ → ℝ} (hρc : Continuous ρ) (hρs : HasCompactSupport ρ)
    (hρe : ∀ v, ρ (-v) = ρ v) (hgc : Continuous g) (hgs : HasCompactSupport g)
    (hk : LocallyIntegrable (fun x => F (-x)) volume) :
    ∫ w, mol ρ g w * F w = ∫ u, g u * mol ρ F u := by
  set k : ℝ → ℝ := fun x => F (-x) with hkdef
  have hkn : LocallyIntegrable (fun x => ‖k x‖) volume := fun x => (hk x).norm
  have hL : ∀ x y z : ℝ, (ContinuousLinearMap.mul ℝ ℝ) ((ContinuousLinearMap.mul ℝ ℝ) x y) z
      = (ContinuousLinearMap.mul ℝ ℝ) x ((ContinuousLinearMap.mul ℝ ℝ) y z) := fun x y z => by
    simp [mul_assoc]
  have hfg : ∀ᵐ y ∂(volume : Measure ℝ),
      ConvolutionExistsAt g ρ y (ContinuousLinearMap.mul ℝ ℝ) volume :=
    Eventually.of_forall (hρs.convolutionExists_right _ hgc.locallyIntegrable hρc)
  have hgk : ∀ᵐ x ∂(volume : Measure ℝ), ConvolutionExistsAt (fun x => ‖ρ x‖) (fun x => ‖k x‖) x
      (ContinuousLinearMap.mul ℝ ℝ) volume :=
    Eventually.of_forall (hρs.norm.convolutionExists_left _ hρc.norm hkn)
  have hfgk : ConvolutionExistsAt (fun x => ‖g x‖)
      ((fun x => ‖ρ x‖) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] fun x => ‖k x‖) 0
      (ContinuousLinearMap.mul ℝ ℝ) volume :=
    hgs.norm.convolutionExists_left _ hgc.norm
      (hρs.norm.continuous_convolution_left _ hρc.norm hkn).locallyIntegrable 0
  have assoc := MeasureTheory.convolution_assoc (L := ContinuousLinearMap.mul ℝ ℝ)
    (L₂ := ContinuousLinearMap.mul ℝ ℝ) (L₃ := ContinuousLinearMap.mul ℝ ℝ)
    (L₄ := ContinuousLinearMap.mul ℝ ℝ) (f := g) (g := ρ) (k := k) (μ := volume) (ν := volume)
    (x₀ := 0) hL hgc.aestronglyMeasurable hρc.aestronglyMeasurable hk.aestronglyMeasurable hfg hgk hfgk
  simp only [MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply', zero_sub] at assoc
  have e1 : ∫ w, mol ρ g w * F w = ∫ t, (∫ s, g s * ρ (t - s)) * k (-t) := by
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    show mol ρ g t * F t = (∫ s, g s * ρ (t - s)) * F (- -t)
    rw [mol_apply_swap, neg_neg]
  have e2 : ∫ u, g u * mol ρ F u = ∫ s, g s * ∫ u, ρ u * k (-s - u) := by
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    show g s * mol ρ F s = g s * ∫ u, ρ u * F (-(-s - u))
    rw [mol_apply_even hρe]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    show ρ u * F (s + u) = ρ u * F (-(-s - u))
    congr 2
    ring
  rw [e1, e2]
  exact assoc

/-- The cosine transform of a convolution by an even function is the product of the cosine transforms. -/
theorem cosTransform_mol {ρ f : ℝ → ℝ} (hρc : Continuous ρ) (hρs : HasCompactSupport ρ)
    (hρe : ∀ v, ρ (-v) = ρ v) (hf : Integrable f) (τ : ℝ) :
    cosTransform (mol ρ f) τ = cosTransform ρ τ * cosTransform f τ := by
  have hρi : Integrable ρ := hρc.integrable_of_hasCompactSupport hρs
  have hcosc : Continuous fun v : ℝ => Real.cos (τ * v) := by fun_prop
  have hsinc : Continuous fun v : ℝ => Real.sin (τ * v) := by fun_prop
  set A : ℝ → ℝ := fun v => ρ v * Real.cos (τ * v) with hA
  set B : ℝ → ℝ := fun u => f u * Real.cos (τ * u) with hB
  set C : ℝ → ℝ := fun v => ρ v * Real.sin (τ * v) with hC
  set D : ℝ → ℝ := fun u => f u * Real.sin (τ * u) with hD
  have bdd : ∀ {g : ℝ → ℝ} (_ : Integrable g) {φ : ℝ → ℝ} (_ : Continuous φ) (_ : ∀ v, |φ v| ≤ 1),
      Integrable fun v => g v * φ v := by
    intro g hg φ hφ hφ1
    refine Integrable.mono' hg.norm (hg.aestronglyMeasurable.mul hφ.aestronglyMeasurable)
      (Eventually.of_forall fun v => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hφ1 v)
  have hAi : Integrable A := bdd hρi hcosc fun v => Real.abs_cos_le_one _
  have hBi : Integrable B := bdd hf hcosc fun v => Real.abs_cos_le_one _
  have hCi : Integrable C := bdd hρi hsinc fun v => Real.abs_sin_le_one _
  have hDi : Integrable D := bdd hf hsinc fun v => Real.abs_sin_le_one _
  have key1 := MeasureTheory.integral_convolution (L := ContinuousLinearMap.mul ℝ ℝ) (μ := volume)
    (ν := volume) hAi hBi
  have key2 := MeasureTheory.integral_convolution (L := ContinuousLinearMap.mul ℝ ℝ) (μ := volume)
    (ν := volume) hCi hDi
  rw [ContinuousLinearMap.mul_apply'] at key1 key2
  have hC0 : ∫ v, C v = 0 := by
    have h := integral_neg_eq_self C (volume : Measure ℝ)
    have e : (fun v => C (-v)) = fun v => -C v := by
      funext v
      simp only [hC]
      rw [hρe, mul_neg, Real.sin_neg, mul_neg]
    rw [e, integral_neg] at h
    linarith
  have hAc : Continuous A := hρc.mul hcosc
  have hCc : Continuous C := hρc.mul hsinc
  have hAs : HasCompactSupport A := hρs.mul_right
  have hCs : HasCompactSupport C := hρs.mul_right
  have hpt : ∀ w, mol ρ f w * Real.cos (τ * w)
      = (A ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] B) w - (C ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] D) w := by
    intro w
    have i1 : Integrable (fun t => A t * B (w - t)) :=
      hAs.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ) hAc hBi.locallyIntegrable w
    have i2 : Integrable (fun t => C t * D (w - t)) :=
      hCs.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ) hCc hDi.locallyIntegrable w
    rw [MeasureTheory.convolution_def, MeasureTheory.convolution_def]
    simp only [ContinuousLinearMap.mul_apply']
    rw [← integral_sub i1 i2, mol_apply, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [hA, hB, hC, hD]
    have hc : Real.cos (τ * w) = Real.cos (τ * v) * Real.cos (τ * (w - v))
        - Real.sin (τ * v) * Real.sin (τ * (w - v)) := by
      rw [← Real.cos_add]; congr 1; ring
    rw [hc]; ring
  unfold cosTransform
  calc ∫ w, mol ρ f w * Real.cos (τ * w)
      = ∫ w, ((A ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] B) w
          - (C ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] D) w) :=
        integral_congr_ae (Eventually.of_forall hpt)
    _ = (∫ w, (A ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] B) w)
          - ∫ w, (C ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] D) w :=
        integral_sub (hAi.integrable_convolution _ hBi) (hCi.integrable_convolution _ hDi)
    _ = (∫ v, ρ v * Real.cos (τ * v)) * ∫ u, f u * Real.cos (τ * u) := by
        rw [key1, key2, hC0, zero_mul, sub_zero]

/-- The cross-correlation of `ρ ⋆ g` with `F` is that of `g` with `ρ ⋆ F`. -/
theorem crossAutocorr_mol_left {ρ g F : ℝ → ℝ} (hρc : Continuous ρ) (hρs : HasCompactSupport ρ)
    (hρe : ∀ v, ρ (-v) = ρ v) (hgc : Continuous g) (hgs : HasCompactSupport g) (hF : Integrable F)
    (t : ℝ) : crossAutocorr (mol ρ g) F t = crossAutocorr g (mol ρ F) t := by
  unfold crossAutocorr
  have hk : LocallyIntegrable (fun x => (fun w => F (w + t)) (-x)) volume :=
    ((hF.comp_add_right t).comp_neg).locallyIntegrable
  rw [mol_adjoint hρc hρs hρe hgc hgs hk]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  show g u * mol ρ (fun w => F (w + t)) u = g u * mol ρ F (u + t)
  rw [mol_apply, mol_apply]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  show ρ v * F (u - v + t) = ρ v * F (u + t - v)
  congr 2
  ring

theorem crossAutocorr_mol_right {ρ g F : ℝ → ℝ} (hρc : Continuous ρ) (hρs : HasCompactSupport ρ)
    (hρe : ∀ v, ρ (-v) = ρ v) (hgc : Continuous g) (hgs : HasCompactSupport g) (hF : Integrable F)
    (t : ℝ) : crossAutocorr F (mol ρ g) t = crossAutocorr (mol ρ F) g t := by
  rw [crossAutocorr_swap (mol ρ g) F t, crossAutocorr_mol_left hρc hρs hρe hgc hgs hF (-t),
    ← crossAutocorr_swap g (mol ρ F) t]

/-! ### A mollified function is a window -/

theorem mol_eq_zero_of_support {ρ f : ℝ → ℝ} {r a : ℝ} (hρ : ∀ v, r < |v| → ρ v = 0)
    (hf : ∀ u, a < |u| → f u = 0) {w : ℝ} (hw : r + a < |w|) : mol ρ f w = 0 := by
  rw [mol_apply]
  have e : (fun v => ρ v * f (w - v)) = fun _ => (0 : ℝ) := by
    funext v
    by_cases hv : r < |v|
    · rw [hρ v hv, zero_mul]
    · have h1 : |w| ≤ |w - v| + |v| := by
        have := abs_add_le (w - v) v
        simpa using this
      have h2 : a < |w - v| := by linarith [not_lt.mp hv]
      rw [hf _ h2, mul_zero]
  rw [e, integral_zero]

theorem mol_even {ρ f : ℝ → ℝ} (hρe : ∀ v, ρ (-v) = ρ v) (hfe : ∀ u, f (-u) = f u) (w : ℝ) :
    mol ρ f (-w) = mol ρ f w := by
  unfold mol
  exact MeasureTheory.convolution_neg_of_neg_eq _ (Eventually.of_forall hρe) (Eventually.of_forall hfe)

theorem mol_contDiff {ρ f : ℝ → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hρs : HasCompactSupport ρ)
    (hf : LocallyIntegrable f volume) : ContDiff ℝ (⊤ : ℕ∞) (mol ρ f) := by
  unfold mol
  exact hρs.contDiff_convolution_left _ hρ hf

/-- `|ρ ⋆ f| ≤ sup|ρ| · ∫ |f|`. -/
theorem abs_mol_le {ρ f : ℝ → ℝ} {R : ℝ} (hR : ∀ v, |ρ v| ≤ R) (hf : Integrable f) (w : ℝ) :
    |mol ρ f w| ≤ R * ∫ u, |f u| := by
  rw [mol_apply_swap]
  have hpt : ∀ t, ‖f t * ρ (w - t)‖ ≤ R * |f t| := fun t => by
    rw [Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hR _) (abs_nonneg _)
  have key := norm_integral_le_of_norm_le (f := fun t => f t * ρ (w - t)) (hf.abs.const_mul R)
    (Eventually.of_forall hpt)
  rw [integral_const_mul] at key
  exact key

/-- **The convolution of a window with an even locally integrable function vanishing outside the window of level
`x` is a window**, of level `yρ · x`. On the route: the rough function, mollified, is a function the nullity of the
kernel applies to. -/
theorem isWindow_mol {yρ x : ℝ} (hyρ : 0 < yρ) (hx : 0 < x) {ρ f : ℝ → ℝ} (hρ : IsWindow yρ ρ)
    (hfe : ∀ u, f (-u) = f u) (hfs : ∀ u, Real.log x / 2 < |u| → f u = 0)
    (hf : LocallyIntegrable f volume) : IsWindow (yρ * x) (mol ρ f) where
  smooth := mol_contDiff hρ.smooth (RH.Thesis.CC.window_hasCompactSupport hρ) hf
  even := mol_even hρ.even hfe
  support := fun w hw => mol_eq_zero_of_support hρ.support hfs (by
    rw [Real.log_mul hyρ.ne' hx.ne'] at hw
    linarith)

/-! ### Integrability of an `L²` function of a window -/

/-- An `L²` function vanishing outside `[−a, a]` is integrable. -/
theorem integrable_of_memLp_support {θ : ℝ → ℝ} {a : ℝ} (hL : MemLp θ 2 volume)
    (hsupp : ∀ w, a < |w| → θ w = 0) : Integrable θ := by
  have hsq : Integrable fun w => θ w ^ 2 := hL.integrable_sq
  have hind : Integrable (Set.indicator (Icc (-a) a) fun _ : ℝ => (1 : ℝ)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)
  refine Integrable.mono' ((hind.add hsq).div_const 2) hL.aestronglyMeasurable
    (Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs]
  show |θ w| ≤ (Set.indicator (Icc (-a) a) (fun _ : ℝ => (1 : ℝ)) w + θ w ^ 2) / 2
  by_cases hw : w ∈ Icc (-a) a
  · rw [Set.indicator_of_mem hw]
    nlinarith [sq_nonneg (|θ w| - 1), sq_abs (θ w)]
  · have hw' : a < |w| := by
      by_contra hle
      exact hw ⟨by linarith [neg_abs_le w, not_lt.mp hle], by linarith [le_abs_self w, not_lt.mp hle]⟩
    rw [hsupp w hw', Set.indicator_of_notMem hw]
    simp

/-- An integrable function vanishing outside `[−a, a]`, against `e^{−u/2}`, is integrable. -/
theorem integrable_mul_exp_neg_half {θ : ℝ → ℝ} {a : ℝ} (hθ : Integrable θ)
    (hsupp : ∀ w, a < |w| → θ w = 0) : Integrable fun u => θ u * Real.exp (-u / 2) := by
  refine Integrable.mono' (hθ.norm.const_mul (Real.exp (a / 2)))
    (hθ.aestronglyMeasurable.mul (by fun_prop : Continuous fun u : ℝ => Real.exp (-u / 2)).aestronglyMeasurable)
    (Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.abs_exp, Real.norm_eq_abs, mul_comm]
  by_cases hu : a < |u|
  · rw [hsupp u hu, abs_zero, mul_zero, mul_zero]
  · have h1 : -u / 2 ≤ a / 2 := by linarith [neg_abs_le u, not_lt.mp hu]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h1) (abs_nonneg _)

/-! ### The mollifier moves across the form -/

/-- **Convolution by an even window moves across the whole-line form**: `B_∞(ρ ⋆ g, θ) = B_∞(g, ρ ⋆ θ)` for
windows `ρ`, `g` and an integrable `θ` vanishing outside a bounded interval. On the route: the pairing of a
mollified cut with a rough function is the pairing of the cut with a window. -/
theorem weilBInf_mol {yρ yg : ℝ} {ρ g θ : ℝ → ℝ} (hρ : IsWindow yρ ρ) (hg : IsWindow yg g)
    (hθ : Integrable θ) {a : ℝ} (hθs : ∀ w, a < |w| → θ w = 0) :
    weilBInf (mol ρ g) θ = weilBInf g (mol ρ θ) := by
  have hρc := hρ.smooth.continuous
  have hρs := RH.Thesis.CC.window_hasCompactSupport hρ
  have hgc := hg.smooth.continuous
  have hgs := RH.Thesis.CC.window_hasCompactSupport hg
  have hgi : Integrable g := hgc.integrable_of_hasCompactSupport hgs
  have hpole1 : poleMoment (mol ρ g) = poleMoment ρ * poleMoment g :=
    poleMoment_mol ρ g (RH.ConnectWeil.int_pole hρ) (RH.ConnectWeil.int_pole hg)
  have hpole2 : poleMoment (mol ρ θ) = poleMoment ρ * poleMoment θ :=
    poleMoment_mol ρ θ (RH.ConnectWeil.int_pole hρ) (integrable_mul_exp_neg_half hθ hθs)
  have hA : 2 * poleMoment (mol ρ g) * poleMoment θ = 2 * poleMoment g * poleMoment (mol ρ θ) := by
    rw [hpole1, hpole2]; ring
  have hB : (∫ τ in Ioi (0 : ℝ), cosTransform (mol ρ g) τ * cosTransform θ τ * archKernel τ)
      = ∫ τ in Ioi (0 : ℝ), cosTransform g τ * cosTransform (mol ρ θ) τ * archKernel τ := by
    refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    show cosTransform (mol ρ g) τ * cosTransform θ τ * archKernel τ
      = cosTransform g τ * cosTransform (mol ρ θ) τ * archKernel τ
    rw [cosTransform_mol hρc hρs hρ.even hgi, cosTransform_mol hρc hρs hρ.even hθ]
    ring
  have hC : (∑' n : ℕ, Λ n / Real.sqrt (n : ℝ) *
        (crossAutocorr (mol ρ g) θ (Real.log (n : ℝ)) + crossAutocorr θ (mol ρ g) (Real.log (n : ℝ))))
      = ∑' n : ℕ, Λ n / Real.sqrt (n : ℝ) *
        (crossAutocorr g (mol ρ θ) (Real.log (n : ℝ)) + crossAutocorr (mol ρ θ) g (Real.log (n : ℝ))) := by
    refine tsum_congr fun n => ?_
    rw [crossAutocorr_mol_left hρc hρs hρ.even hgc hgs hθ,
      crossAutocorr_mol_right hρc hρs hρ.even hgc hgs hθ]
  unfold weilBInf
  rw [hA, hB, hC]

end RH.Connections.NullWindow

#print axioms RH.Connections.NullWindow.mol_apply
#print axioms RH.Connections.NullWindow.mol_apply_swap
#print axioms RH.Connections.NullWindow.mol_apply_even
#print axioms RH.Connections.NullWindow.poleMoment_mol
#print axioms RH.Connections.NullWindow.mol_adjoint
#print axioms RH.Connections.NullWindow.cosTransform_mol
#print axioms RH.Connections.NullWindow.crossAutocorr_mol_left
#print axioms RH.Connections.NullWindow.crossAutocorr_mol_right
#print axioms RH.Connections.NullWindow.mol_eq_zero_of_support
#print axioms RH.Connections.NullWindow.mol_even
#print axioms RH.Connections.NullWindow.mol_contDiff
#print axioms RH.Connections.NullWindow.abs_mol_le
#print axioms RH.Connections.NullWindow.isWindow_mol
#print axioms RH.Connections.NullWindow.integrable_of_memLp_support
#print axioms RH.Connections.NullWindow.integrable_mul_exp_neg_half
#print axioms RH.Connections.NullWindow.weilBInf_mol
