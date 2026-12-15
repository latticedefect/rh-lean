-- MOVED from intake/raw/plans_2026-11-16/modular_bootstrap/FarDual.lean@b75b7a677 (whole file, raw).
/-
`RH.Bootstrap.FarDual` — what a far completion gives beyond photon-free positivity: with a far completion at level `x`
the Weil form is monotone in `ĝ²`, the pair of translates of a window costs at most four times the window, and the
pairs of translates of a null window are null. A window that breaks the translation bound rules a far completion out.
-/
import Mathlib
import Vendor.Whole.Nov16.Bootstrap

namespace RH.Bootstrap.FarDual

open MeasureTheory RH.Thesis RH.Hammer.WeilCohnElkies RH.Bootstrap

/-- The pair of translates of `b` by `±a`: `w ↦ b(w − a) + b(w + a)`. -/
def pair (a : ℝ) (b : ℝ → ℝ) : ℝ → ℝ := fun w => b (w - a) + b (w + a)

/-- A window has compact support. Used for the integrability of a window against a continuous function. -/
lemma window_compact {y : ℝ} {b : ℝ → ℝ} (hb : IsWindow y b) : HasCompactSupport b := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -(Real.log y / 2)) (b := Real.log y / 2)) ?_
  intro w hw
  apply hb.support
  by_contra h
  rw [not_lt] at h
  exact hw (Set.mem_Icc.mpr (abs_le.mp h))

/-- The pair of translates by `±a` of a level-`y` window is a level-`x` window when `(log y)/2 + a ≤ (log x)/2`. The
pair is the test window of the translation bound. -/
theorem isWindow_pair {x y a : ℝ} {b : ℝ → ℝ} (hb : IsWindow y b) (ha : 0 ≤ a)
    (hxy : Real.log y / 2 + a ≤ Real.log x / 2) : IsWindow x (pair a b) where
  smooth := (hb.smooth.comp (contDiff_id.sub contDiff_const)).add (hb.smooth.comp (contDiff_id.add contDiff_const))
  even := fun w => by
    simp only [pair]
    rw [show -w - a = -(w + a) by ring, show -w + a = -(w - a) by ring, hb.even, hb.even]; ring
  support := fun w hw => by
    simp only [pair]
    have h1 : |w| - |a| ≤ |w - a| := abs_sub_abs_le_abs_sub w a
    have h2 : |w| - |a| ≤ |w + a| := by
      have := abs_sub_abs_le_abs_sub w (-a); rwa [abs_neg, sub_neg_eq_add] at this
    rw [abs_of_nonneg ha] at h1 h2
    rw [hb.support (w - a) (by linarith), hb.support (w + a) (by linarith)]; simp

/-- The transform of the pair is `2cos(τa)` times the transform of the window. Its square is at most four times the
window's, which is what a nonnegative lifted kernel turns into the translation bound. -/
theorem cosTransform_pair {y : ℝ} {b : ℝ → ℝ} (hb : IsWindow y b) (a τ : ℝ) :
    cosTransform (pair a b) τ = 2 * Real.cos (τ * a) * cosTransform b τ := by
  have hc : Continuous b := hb.smooth.continuous
  have hcs := window_compact hb
  set F1 : ℝ → ℝ := fun u => b u * Real.cos (τ * (u + a)) with hF1
  set F2 : ℝ → ℝ := fun u => b u * Real.cos (τ * (u - a)) with hF2
  have i1 : Integrable F1 := (hc.mul (by fun_prop)).integrable_of_hasCompactSupport hcs.mul_right
  have i2 : Integrable F2 := (hc.mul (by fun_prop)).integrable_of_hasCompactSupport hcs.mul_right
  have s1 : (fun w => b (w - a) * Real.cos (τ * w)) = fun w => F1 (w - a) := by
    funext w; simp only [hF1]; rw [sub_add_cancel]
  have s2 : (fun w => b (w + a) * Real.cos (τ * w)) = fun w => F2 (w + a) := by
    funext w; simp only [hF2]; rw [add_sub_cancel_right]
  have e1 : ∫ w, b (w - a) * Real.cos (τ * w) = ∫ u, F1 u := by
    rw [s1]; exact integral_sub_right_eq_self F1 a
  have e2 : ∫ w, b (w + a) * Real.cos (τ * w) = ∫ u, F2 u := by
    rw [s2]; exact integral_add_right_eq_self F2 a
  have j1 : Integrable (fun w => b (w - a) * Real.cos (τ * w)) := by rw [s1]; exact i1.comp_sub_right a
  have j2 : Integrable (fun w => b (w + a) * Real.cos (τ * w)) := by rw [s2]; exact i2.comp_add_right a
  unfold cosTransform pair
  calc ∫ w, (b (w - a) + b (w + a)) * Real.cos (τ * w)
      = ∫ w, (b (w - a) * Real.cos (τ * w) + b (w + a) * Real.cos (τ * w)) := by
        congr 1; funext w; ring
    _ = (∫ w, b (w - a) * Real.cos (τ * w)) + ∫ w, b (w + a) * Real.cos (τ * w) := integral_add j1 j2
    _ = (∫ u, F1 u) + ∫ u, F2 u := by rw [e1, e2]
    _ = ∫ u, (F1 u + F2 u) := (integral_add i1 i2).symm
    _ = ∫ u, 2 * Real.cos (τ * a) * (b u * Real.cos (τ * u)) := by
        congr 1; funext u; simp only [hF1, hF2]
        rw [mul_add, mul_sub, Real.cos_add, Real.cos_sub]; ring
    _ = 2 * Real.cos (τ * a) * ∫ u, b u * Real.cos (τ * u) := integral_const_mul _ _

/-- The pole moment of the pair is `(e^{−a/2} + e^{a/2})` times the pole moment of the window. A window of zero pole
moment has a pair of zero pole moment, so the far completion's sum rule applies to both. -/
theorem poleMoment_pair {y : ℝ} {b : ℝ → ℝ} (hb : IsWindow y b) (a : ℝ) :
    poleMoment (pair a b) = (Real.exp (-a / 2) + Real.exp (a / 2)) * poleMoment b := by
  have hc : Continuous b := hb.smooth.continuous
  have hcs := window_compact hb
  set G1 : ℝ → ℝ := fun u => b u * Real.exp (-(u + a) / 2) with hG1
  set G2 : ℝ → ℝ := fun u => b u * Real.exp (-(u - a) / 2) with hG2
  have i1 : Integrable G1 := (hc.mul (by fun_prop)).integrable_of_hasCompactSupport hcs.mul_right
  have i2 : Integrable G2 := (hc.mul (by fun_prop)).integrable_of_hasCompactSupport hcs.mul_right
  have s1 : (fun w => b (w - a) * Real.exp (-w / 2)) = fun w => G1 (w - a) := by
    funext w; simp only [hG1]; rw [sub_add_cancel]
  have s2 : (fun w => b (w + a) * Real.exp (-w / 2)) = fun w => G2 (w + a) := by
    funext w; simp only [hG2]; rw [add_sub_cancel_right]
  have e1 : ∫ w, b (w - a) * Real.exp (-w / 2) = ∫ u, G1 u := by
    rw [s1]; exact integral_sub_right_eq_self G1 a
  have e2 : ∫ w, b (w + a) * Real.exp (-w / 2) = ∫ u, G2 u := by
    rw [s2]; exact integral_add_right_eq_self G2 a
  have j1 : Integrable (fun w => b (w - a) * Real.exp (-w / 2)) := by rw [s1]; exact i1.comp_sub_right a
  have j2 : Integrable (fun w => b (w + a) * Real.exp (-w / 2)) := by rw [s2]; exact i2.comp_add_right a
  have h1 : ∀ u : ℝ, Real.exp (-(u + a) / 2) = Real.exp (-a / 2) * Real.exp (-u / 2) := fun u => by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : ∀ u : ℝ, Real.exp (-(u - a) / 2) = Real.exp (a / 2) * Real.exp (-u / 2) := fun u => by
    rw [← Real.exp_add]; congr 1; ring
  unfold poleMoment pair
  calc ∫ w, (b (w - a) + b (w + a)) * Real.exp (-w / 2)
      = ∫ w, (b (w - a) * Real.exp (-w / 2) + b (w + a) * Real.exp (-w / 2)) := by
        congr 1; funext w; ring
    _ = (∫ w, b (w - a) * Real.exp (-w / 2)) + ∫ w, b (w + a) * Real.exp (-w / 2) := integral_add j1 j2
    _ = (∫ u, G1 u) + ∫ u, G2 u := by rw [e1, e2]
    _ = ∫ u, (G1 u + G2 u) := (integral_add i1 i2).symm
    _ = ∫ u, (Real.exp (-a / 2) + Real.exp (a / 2)) * (b u * Real.exp (-u / 2)) := by
        congr 1; funext u; simp only [hG1, hG2]; rw [h1, h2]; ring
    _ = (Real.exp (-a / 2) + Real.exp (a / 2)) * ∫ u, b u * Real.exp (-u / 2) := integral_const_mul _ _

/-- For a far completion and a window of zero pole moment, `ĝ²` times the lifted kernel is integrable on `(0, ∞)`. -/
lemma lift_integrable {x : ℝ} (C : FarCompletion x) {g : ℝ → ℝ} (hg : IsWindow x g) (hM : poleMoment g = 0) :
    IntegrableOn (fun τ => cosTransform g τ ^ 2 * (Ex x τ + C.F τ)) (Set.Ioi 0) := by
  have := (integrableOn_sq_Ex hg).add (C.int g hg hM)
  refine this.congr (ae_of_all _ fun τ => ?_)
  simp only [Pi.add_apply]; ring

/-- With a far completion at level `x`, two level-`x` windows of zero pole moment with `ĝ₁² ≤ ĝ₂²` at every positive
frequency have `W_x(g₁) ≤ W_x(g₂)`. Photon-free positivity alone is the case `g₁ = 0`; this is the extra content of a
far completion, and so a necessary condition for the converse of the class's certification. -/
theorem far_monotone {x : ℝ} (hx : 1 < x) (C : FarCompletion x) {g₁ g₂ : ℝ → ℝ}
    (h1 : IsWindow x g₁) (h2 : IsWindow x g₂) (m1 : poleMoment g₁ = 0) (m2 : poleMoment g₂ = 0)
    (hle : ∀ τ, 0 < τ → cosTransform g₁ τ ^ 2 ≤ cosTransform g₂ τ ^ 2) :
    weilForm x g₁ ≤ weilForm x g₂ := by
  rw [weilForm_eq_lift hx C h1 m1, weilForm_eq_lift hx C h2 m2]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine setIntegral_mono_on (lift_integrable C h1 m1) (lift_integrable C h2 m2) measurableSet_Ioi ?_
  intro τ hτ
  exact mul_le_mul_of_nonneg_right (hle τ hτ) (C.lift τ hτ)

/-- With a far completion at level `x`, a level-`y` window `b` of zero pole moment and a shift `a ≥ 0` with
`(log y)/2 + a ≤ (log x)/2` satisfy `W_x(b(· − a) + b(· + a)) ≤ 4 W_x(b)`. The difference `4W_x(b) − W_x(pair)` is the
form of the odd pair `b(· − a) − b(· + a)`, so a far completion carries positivity on odd pairs as well as on even
windows. -/
theorem far_translation_bound {x y a : ℝ} (hx : 1 < x) (C : FarCompletion x) {b : ℝ → ℝ}
    (hb : IsWindow y b) (ha : 0 ≤ a) (hxy : Real.log y / 2 + a ≤ Real.log x / 2) (hM : poleMoment b = 0) :
    weilForm x (pair a b) ≤ 4 * weilForm x b := by
  have hbx : IsWindow x b := ⟨hb.smooth, hb.even, fun w hw => hb.support w (by linarith)⟩
  have he := isWindow_pair hb ha hxy
  have hMe : poleMoment (pair a b) = 0 := by rw [poleMoment_pair hb, hM, mul_zero]
  rw [weilForm_eq_lift hx C he hMe, weilForm_eq_lift hx C hbx hM]
  have key : ∫ τ in Set.Ioi (0:ℝ), cosTransform (pair a b) τ ^ 2 * (Ex x τ + C.F τ)
      ≤ ∫ τ in Set.Ioi (0:ℝ), 4 * (cosTransform b τ ^ 2 * (Ex x τ + C.F τ)) := by
    refine setIntegral_mono_on (lift_integrable C he hMe) ((lift_integrable C hbx hM).const_mul 4)
      measurableSet_Ioi ?_
    intro τ hτ
    rw [cosTransform_pair hb]
    have hK := C.lift τ hτ
    have hc : Real.cos (τ * a) ^ 2 ≤ 1 := Real.cos_sq_le_one _
    have hsq : (2 * Real.cos (τ * a) * cosTransform b τ) ^ 2 ≤ 4 * cosTransform b τ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg (cosTransform b τ))]
    calc (2 * Real.cos (τ * a) * cosTransform b τ) ^ 2 * (Ex x τ + C.F τ)
        ≤ 4 * cosTransform b τ ^ 2 * (Ex x τ + C.F τ) := mul_le_mul_of_nonneg_right hsq hK
      _ = 4 * (cosTransform b τ ^ 2 * (Ex x τ + C.F τ)) := by ring
  rw [integral_const_mul] at key
  have hpi : (0:ℝ) ≤ 1 / Real.pi := by positivity
  calc 1 / Real.pi * ∫ τ in Set.Ioi (0:ℝ), cosTransform (pair a b) τ ^ 2 * (Ex x τ + C.F τ)
      ≤ 1 / Real.pi * (4 * ∫ τ in Set.Ioi (0:ℝ), cosTransform b τ ^ 2 * (Ex x τ + C.F τ)) :=
        mul_le_mul_of_nonneg_left key hpi
    _ = 4 * (1 / Real.pi * ∫ τ in Set.Ioi (0:ℝ), cosTransform b τ ^ 2 * (Ex x τ + C.F τ)) := by ring

/-- With a far completion at level `x`, the pair of translates of a window of zero pole moment and zero form has zero
form. Null windows spread under translation wherever a far completion exists, which constrains the levels above a
critical level. -/
theorem null_pair_of_far {x y a : ℝ} (hx : 1 < x) (C : FarCompletion x) {b : ℝ → ℝ}
    (hb : IsWindow y b) (ha : 0 ≤ a) (hxy : Real.log y / 2 + a ≤ Real.log x / 2) (hM : poleMoment b = 0)
    (h0 : weilForm x b = 0) : weilForm x (pair a b) = 0 := by
  have hup := far_translation_bound hx C hb ha hxy hM
  have hMe : poleMoment (pair a b) = 0 := by rw [poleMoment_pair hb, hM, mul_zero]
  have hlow := pfLevel_of_far hx C (pair a b) (isWindow_pair hb ha hxy) hMe
  rw [h0, mul_zero] at hup
  exact le_antisymm hup hlow

/-- If some level-`y` window of zero pole moment and some admissible shift have `4 W_x(b) < W_x(pair)`, there is no far
completion at level `x`. This is the test that separates photon-free positivity from the existence of a far
completion. -/
theorem no_far_of_translation_fail {x y a : ℝ} (hx : 1 < x) {b : ℝ → ℝ}
    (hb : IsWindow y b) (ha : 0 ≤ a) (hxy : Real.log y / 2 + a ≤ Real.log x / 2) (hM : poleMoment b = 0)
    (hfail : 4 * weilForm x b < weilForm x (pair a b)) : IsEmpty (FarCompletion x) :=
  ⟨fun C => absurd (far_translation_bound hx C hb ha hxy hM) (not_le.mpr hfail)⟩

end RH.Bootstrap.FarDual
#print axioms RH.Bootstrap.FarDual.window_compact
#print axioms RH.Bootstrap.FarDual.isWindow_pair
#print axioms RH.Bootstrap.FarDual.cosTransform_pair
#print axioms RH.Bootstrap.FarDual.poleMoment_pair
#print axioms RH.Bootstrap.FarDual.lift_integrable
#print axioms RH.Bootstrap.FarDual.far_monotone
#print axioms RH.Bootstrap.FarDual.far_translation_bound
#print axioms RH.Bootstrap.FarDual.null_pair_of_far
#print axioms RH.Bootstrap.FarDual.no_far_of_translation_fail
