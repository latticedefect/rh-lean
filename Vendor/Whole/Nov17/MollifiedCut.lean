-- VENDORED from intake/raw/plans_2026-11-17/real_axis_door/MollifiedCut.lean@72813f35b (whole file, sealed as it is; source sha256 5cbbe236029ededf558f0aa28b94ee01755d3b79c76a02449f687e382b3ba965): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
/-
The mollified cuts of the kernel of `ξ` are nearly null, and the door from the overlap (`NOTES.md` §8, way B).

For a window `h`, `B_∞(Φ_X, h) = B_∞(Φ_X, h) − B_∞(Φ, h)` by the nullity of the kernel, and the three parts of the
difference are bounded by the tail `Φ − Φ_X`: its weighted `L¹` norms, against the pole moment of `h`, the integral
of `|ĥ k|`, and the bound of `h`. For `h = ρ ⋆ θ`, `θ` a unit `L²` function of a level, these three are bounded by
the `L¹` norm of `θ`. With `B_∞(ρ ⋆ Φ_X, θ) = B_∞(Φ_X, ρ ⋆ θ)` this is the near-nullity of `ρ ⋆ Φ_X`, and the overlap
door of `LocalisedLimit.lean` applies.

Compiled as a module with the folder's `test.sh` (it imports `Mollify` by stem).
-/
import Vendor.Whole.Nov17.Mollify

namespace RH.Connections.NullWindow

open MeasureTheory Set Filter Topology RH.Thesis RH.Thesis.Xi RH.ConnectWeil RH.EFBridge
open scoped ArithmeticFunction

/-! ### The tail as a function -/

/-- The tail of the kernel beyond its cut, `Φ − Φ_X`. -/
noncomputable def xiTail (X : ℝ) (u : ℝ) : ℝ := xiKernel u - xiCut X u

theorem xiTail_measurable (X : ℝ) : Measurable (xiTail X) :=
  xiKernel_measurable.sub (xiCut_measurable X)

theorem abs_xiTail_le (X u : ℝ) : |xiTail X u| ≤ |xiKernel u| := abs_sub_xiCut_le X u

/-- A measurable function under the kernel has every exponentially weighted absolute value integrable. -/
theorem weight_integrable_of_abs_le {g : ℝ → ℝ} (hg : Measurable g) (hle : ∀ u, |g u| ≤ |xiKernel u|)
    (c : ℝ) : Integrable fun w => |g w| * Real.exp (c * |w|) := by
  refine Integrable.mono' (xiKernel_abs_integrable c)
    ((hg.abs).mul (by fun_prop : Continuous fun u : ℝ => Real.exp (c * |u|)).measurable).aestronglyMeasurable
    (Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_abs, Real.abs_exp]
  exact mul_le_mul_of_nonneg_right (hle u) (Real.exp_pos _).le

/-! ### The comb, term by term -/

/-- The term of index `n` of the comb of the whole-line form. -/
noncomputable def combTerm (g h : ℝ → ℝ) (n : ℕ) : ℝ :=
  Λ n / Real.sqrt (n : ℝ) * (crossAutocorr g h (Real.log (n : ℝ)) + crossAutocorr h g (Real.log (n : ℝ)))

/-- The cross-correlation of any `g` with a window decays exponentially in the shift, in the weighted `L¹` norm of
`g`: `|∫ g(w) h(w + s) dw| ≤ H e^{c (log y)/2} e^{−c|s|} ∫ |g| e^{c|w|}`. -/
theorem abs_crossAutocorr_le_gen {g : ℝ → ℝ} {y : ℝ} {h : ℝ → ℝ} (hh : IsWindow y h) {H : ℝ}
    (hH : ∀ w, |h w| ≤ H) {c : ℝ} (hc : 0 ≤ c) (hg : Integrable fun w => |g w| * Real.exp (c * |w|))
    (s : ℝ) :
    |crossAutocorr g h s| ≤ H * Real.exp (c * (Real.log y / 2)) * Real.exp (-(c * |s|))
      * ∫ w, |g w| * Real.exp (c * |w|) := by
  have hH0 : 0 ≤ H := (abs_nonneg (h 0)).trans (hH 0)
  set A : ℝ := H * Real.exp (c * (Real.log y / 2)) * Real.exp (-(c * |s|)) with hA
  have hA0 : 0 ≤ A := by positivity
  have hpt : ∀ w, ‖g w * h (w + s)‖ ≤ A * (|g w| * Real.exp (c * |w|)) := by
    intro w
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hw : Real.log y / 2 < |w + s|
    · rw [hh.support _ hw, abs_zero, mul_zero]
      exact mul_nonneg hA0 (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
    · have hw' : |w + s| ≤ Real.log y / 2 := not_lt.mp hw
      have h0 : |s| ≤ |w + s| + |w| := by
        have := abs_sub (w + s) w
        simpa using this
      have h1 : |s| ≤ |w| + Real.log y / 2 := by linarith
      have h1' : c * |s| ≤ c * |w| + c * (Real.log y / 2) := by
        calc c * |s| ≤ c * (|w| + Real.log y / 2) := mul_le_mul_of_nonneg_left h1 hc
          _ = c * |w| + c * (Real.log y / 2) := by ring
      have h2 : (1 : ℝ) ≤ Real.exp (c * (Real.log y / 2)) * Real.exp (-(c * |s|)) * Real.exp (c * |w|) := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.one_le_exp
        linarith
      calc |g w| * |h (w + s)| ≤ |g w| * H := mul_le_mul_of_nonneg_left (hH _) (abs_nonneg _)
        _ = H * |g w| * 1 := by ring
        _ ≤ H * |g w| *
              (Real.exp (c * (Real.log y / 2)) * Real.exp (-(c * |s|)) * Real.exp (c * |w|)) :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg hH0 (abs_nonneg _))
        _ = A * (|g w| * Real.exp (c * |w|)) := by rw [hA]; ring
  have key := norm_integral_le_of_norm_le (f := fun w => g w * h (w + s)) (hg.const_mul A)
    (Eventually.of_forall hpt)
  rw [integral_const_mul] at key
  exact key

/-- **Each term of the comb is at most a constant over `n²`**, the constant linear in the weighted `L¹` norm of `g`
with weight `e^{3|w|}`. On the route: the comb of the tail is as small as the tail. -/
theorem abs_combTerm_le {g : ℝ → ℝ} {y : ℝ} {h : ℝ → ℝ} (hh : IsWindow y h) {H : ℝ}
    (hH : ∀ w, |h w| ≤ H) (hg : Integrable fun w => |g w| * Real.exp (3 * |w|)) (n : ℕ) :
    |combTerm g h n|
      ≤ 2 * (H * Real.exp (3 * (Real.log y / 2)) * ∫ w, |g w| * Real.exp (3 * |w|)) * (1 / (n : ℝ) ^ 2) := by
  set K : ℝ := H * Real.exp (3 * (Real.log y / 2)) * ∫ w, |g w| * Real.exp (3 * |w|) with hK
  have hcross : ∀ s : ℝ, |crossAutocorr g h s| ≤ K * Real.exp (-(3 * |s|)) := by
    intro s
    have h1 := abs_crossAutocorr_le_gen hh hH (c := 3) (by norm_num) hg s
    calc |crossAutocorr g h s|
        ≤ H * Real.exp (3 * (Real.log y / 2)) * Real.exp (-(3 * |s|))
            * ∫ w, |g w| * Real.exp (3 * |w|) := h1
      _ = K * Real.exp (-(3 * |s|)) := by rw [hK]; ring
  unfold combTerm
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hΛ0 : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
  have hΛ : Λ n ≤ n :=
    ArithmeticFunction.vonMangoldt_le_log.trans ((Real.log_le_sub_one_of_pos hnpos).trans (by linarith))
  have hsqrt : (1 : ℝ) ≤ Real.sqrt n := Real.one_le_sqrt.mpr hn1
  have hcoef0 : 0 ≤ Λ n / Real.sqrt n := div_nonneg hΛ0 (Real.sqrt_nonneg _)
  have hcoef : Λ n / Real.sqrt n ≤ n := (div_le_self hΛ0 hsqrt).trans hΛ
  have hexp : Real.exp (-(3 * Real.log n)) = 1 / (n : ℝ) ^ 3 := by
    rw [Real.exp_neg, show (3 : ℝ) * Real.log n = ((3 : ℕ) : ℝ) * Real.log n by norm_num,
      Real.exp_nat_mul, Real.exp_log hnpos, one_div]
  have c1 : |crossAutocorr g h (Real.log n)| ≤ K * (1 / (n : ℝ) ^ 3) := by
    have := hcross (Real.log n)
    rwa [abs_of_nonneg hlog0, hexp] at this
  have c2 : |crossAutocorr h g (Real.log n)| ≤ K * (1 / (n : ℝ) ^ 3) := by
    rw [crossAutocorr_swap g h]
    have := hcross (-Real.log n)
    rwa [abs_neg, abs_of_nonneg hlog0, hexp] at this
  rw [abs_mul, abs_of_nonneg hcoef0]
  calc Λ n / Real.sqrt n * |crossAutocorr g h (Real.log n) + crossAutocorr h g (Real.log n)|
      ≤ (n : ℝ) * (K * (1 / (n : ℝ) ^ 3) + K * (1 / (n : ℝ) ^ 3)) :=
        mul_le_mul hcoef ((abs_add_le _ _).trans (add_le_add c1 c2)) (abs_nonneg _) hnpos.le
    _ = 2 * K * (1 / (n : ℝ) ^ 2) := by field_simp; ring

theorem combTerm_summable {g : ℝ → ℝ} {y : ℝ} {h : ℝ → ℝ} (hh : IsWindow y h) {H : ℝ}
    (hH : ∀ w, |h w| ≤ H) (hg : Integrable fun w => |g w| * Real.exp (3 * |w|)) :
    Summable (combTerm g h) := by
  refine Summable.of_norm_bounded
    ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left
      (2 * (H * Real.exp (3 * (Real.log y / 2)) * ∫ w, |g w| * Real.exp (3 * |w|)))) (fun n => ?_)
  rw [Real.norm_eq_abs]
  exact abs_combTerm_le hh hH hg n

/-- The cross-correlations of the kernel and of its cut with a window differ by that of the tail. -/
theorem crossAutocorr_sub_xiCut {y : ℝ} {h : ℝ → ℝ} (hh : IsWindow y h) (X s : ℝ) :
    crossAutocorr xiKernel h s - crossAutocorr (xiCut X) h s = crossAutocorr (xiTail X) h s := by
  obtain ⟨H, hH⟩ := window_bounded hh
  have hφ : Measurable fun w => h (w + s) :=
    (hh.smooth.continuous.comp (continuous_id.add continuous_const)).measurable
  have hB : ∀ w, |h (w + s)| ≤ H * Real.exp (0 * |w|) := fun w => by
    rw [zero_mul, Real.exp_zero, mul_one]; exact hH _
  have hI1 := integrable_mul_of_abs_le_xiKernel xiKernel_measurable (fun _ => le_rfl) hφ hB
  have hI2 := integrable_mul_of_abs_le_xiKernel (xiCut_measurable X) (abs_xiCut_le X) hφ hB
  unfold crossAutocorr
  rw [← integral_sub hI1 hI2]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  show xiKernel w * h (w + s) - xiCut X w * h (w + s) = xiTail X w * h (w + s)
  unfold xiTail
  ring

theorem combTerm_sub_xiCut {y : ℝ} {h : ℝ → ℝ} (hh : IsWindow y h) (X : ℝ) (n : ℕ) :
    combTerm xiKernel h n - combTerm (xiCut X) h n = combTerm (xiTail X) h n := by
  have e1 := crossAutocorr_sub_xiCut hh X (Real.log (n : ℝ))
  have e2 : crossAutocorr h xiKernel (Real.log (n : ℝ)) - crossAutocorr h (xiCut X) (Real.log (n : ℝ))
      = crossAutocorr h (xiTail X) (Real.log (n : ℝ)) := by
    rw [crossAutocorr_swap xiKernel h, crossAutocorr_swap (xiCut X) h, crossAutocorr_swap (xiTail X) h]
    exact crossAutocorr_sub_xiCut hh X (-Real.log (n : ℝ))
  unfold combTerm
  rw [← e1, ← e2]
  ring

/-! ### The cut against a window -/

theorem abs_cosTransform_le_integral {f : ℝ → ℝ} (hf : Integrable f) (τ : ℝ) :
    |cosTransform f τ| ≤ ∫ u, |f u| := by
  have hpt : ∀ w, ‖f w * Real.cos (τ * w)‖ ≤ |f w| := fun w => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  exact norm_integral_le_of_norm_le (f := fun w => f w * Real.cos (τ * w)) hf.abs (Eventually.of_forall hpt)

/-- **The whole-line form of the cut against a window is bounded by the tail**: for a window `h` of a level `y > 1`
bounded by `H`, `|B_∞(Φ_X, h)|` is at most `2 |M₀(h)| ∫|T| e^{|u|/2} + (1/π) ∫|T| ∫|ĥ k| + 2 H y^{3/2} ∫|T| e^{3|u|} Σ 1/n²`,
`T = Φ − Φ_X`. On the route: the nullity of the kernel, with a rate, uniform over the windows of given size. -/
theorem abs_weilBInf_xiCut_le {y : ℝ} (hy : 1 < y) {h : ℝ → ℝ} (hh : IsWindow y h) {H : ℝ}
    (hH : ∀ w, |h w| ≤ H) {X : ℝ} (hX : 0 ≤ X) :
    |weilBInf (xiCut X) h| ≤ 2 * |poleMoment h| * (∫ u, |xiTail X u| * Real.exp (1 / 2 * |u|))
      + (1 / Real.pi) * ((∫ u, |xiTail X u|) * ∫ τ in Ioi (0 : ℝ), |cosTransform h τ * archKernel τ|)
      + 2 * (H * Real.exp (3 * (Real.log y / 2)) * ∫ w, |xiTail X w| * Real.exp (3 * |w|))
          * ∑' n : ℕ, 1 / (n : ℝ) ^ 2 := by
  have h0 : weilBInf xiKernel h = 0 := kernelNull y h hy hh
  -- the pole part
  have hP : |poleMoment (xiCut X) - poleMoment xiKernel| ≤ ∫ u, |xiTail X u| * Real.exp (1 / 2 * |u|) := by
    rw [abs_sub_comm]
    exact abs_poleMoment_sub_xiCut_le X
  -- the archimedean part
  have hint : IntegrableOn (fun τ : ℝ => cosTransform h τ * archKernel τ) (Ioi 0) :=
    window_cos_arch_integrable hh
  have hKc : Continuous (cosTransform xiKernel) :=
    RH.LevelThree.continuous_cosTransform_of_le xiKernel_measurable.aestronglyMeasurable
      xiKernel_integrable.abs (fun _ => le_rfl)
  have hCc : Continuous (cosTransform (xiCut X)) :=
    RH.ConnectWeil.cosTransform_continuous (xiCut_isWindow hX)
  have hbdI : ∀ {F : ℝ → ℝ}, Continuous F → (∀ τ, |F τ| ≤ ∫ u, |xiKernel u|) →
      IntegrableOn (fun τ : ℝ => F τ * cosTransform h τ * archKernel τ) (Ioi 0) := by
    intro F hF hFb
    have hm : AEStronglyMeasurable (fun τ : ℝ => F τ * (cosTransform h τ * archKernel τ))
        (volume.restrict (Ioi 0)) := hF.aestronglyMeasurable.mul hint.aestronglyMeasurable
    have hi : Integrable (fun τ : ℝ => F τ * (cosTransform h τ * archKernel τ))
        (volume.restrict (Ioi 0)) := by
      refine Integrable.mono' ((Integrable.abs hint).const_mul (∫ u, |xiKernel u|)) hm
        (Eventually.of_forall fun τ => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hFb τ) (abs_nonneg _)
    refine hi.congr (Eventually.of_forall fun τ => ?_)
    show F τ * (cosTransform h τ * archKernel τ) = F τ * cosTransform h τ * archKernel τ
    ring
  have hIc := hbdI hCc (abs_cosTransform_xiCut_le X)
  have hIk := hbdI hKc (abs_cosTransform_le_integral xiKernel_integrable)
  have hA : |(∫ τ in Ioi (0 : ℝ), cosTransform (xiCut X) τ * cosTransform h τ * archKernel τ)
      - ∫ τ in Ioi (0 : ℝ), cosTransform xiKernel τ * cosTransform h τ * archKernel τ|
      ≤ (∫ u, |xiTail X u|) * ∫ τ in Ioi (0 : ℝ), |cosTransform h τ * archKernel τ| := by
    rw [← integral_sub hIc hIk, ← integral_const_mul]
    have hpt : ∀ τ : ℝ, ‖cosTransform (xiCut X) τ * cosTransform h τ * archKernel τ
        - cosTransform xiKernel τ * cosTransform h τ * archKernel τ‖
        ≤ (∫ u, |xiTail X u|) * |cosTransform h τ * archKernel τ| := by
      intro τ
      have e : cosTransform (xiCut X) τ * cosTransform h τ * archKernel τ
          - cosTransform xiKernel τ * cosTransform h τ * archKernel τ
          = (cosTransform (xiCut X) τ - cosTransform xiKernel τ) * (cosTransform h τ * archKernel τ) := by
        ring
      rw [e, Real.norm_eq_abs, abs_mul, abs_sub_comm]
      exact mul_le_mul_of_nonneg_right (abs_cosTransform_sub_xiCut_le X τ) (abs_nonneg _)
    exact norm_integral_le_of_norm_le (μ := volume.restrict (Ioi (0 : ℝ)))
      (f := fun τ : ℝ => cosTransform (xiCut X) τ * cosTransform h τ * archKernel τ
        - cosTransform xiKernel τ * cosTransform h τ * archKernel τ)
      ((Integrable.abs hint).const_mul (∫ u, |xiTail X u|)) (Eventually.of_forall hpt)
  -- the comb
  have hgT := weight_integrable_of_abs_le (xiTail_measurable X) (abs_xiTail_le X) 3
  have hgK := weight_integrable_of_abs_le xiKernel_measurable (fun _ => le_rfl) 3
  have hgC := weight_integrable_of_abs_le (xiCut_measurable X) (abs_xiCut_le X) 3
  have hsK := combTerm_summable hh hH hgK
  have hsC := combTerm_summable hh hH hgC
  have hS : |(∑' n : ℕ, combTerm (xiCut X) h n) - ∑' n : ℕ, combTerm xiKernel h n|
      ≤ 2 * (H * Real.exp (3 * (Real.log y / 2)) * ∫ w, |xiTail X w| * Real.exp (3 * |w|))
          * ∑' n : ℕ, 1 / (n : ℝ) ^ 2 := by
    rw [abs_sub_comm, ← hsK.tsum_sub hsC, ← Real.norm_eq_abs]
    have hsum := ((Real.summable_one_div_nat_pow.mpr one_lt_two).hasSum.mul_left
      (2 * (H * Real.exp (3 * (Real.log y / 2)) * ∫ w, |xiTail X w| * Real.exp (3 * |w|))))
    refine tsum_of_norm_bounded hsum (fun n => ?_)
    rw [combTerm_sub_xiCut hh X n, Real.norm_eq_abs]
    exact abs_combTerm_le hh hH hgT n
  -- assemble
  have e : weilBInf (xiCut X) h = weilBInf (xiCut X) h - weilBInf xiKernel h := by rw [h0, sub_zero]
  have hform : ∀ g : ℝ → ℝ, weilBInf g h = 2 * poleMoment g * poleMoment h
      + (1 / Real.pi) * (∫ τ in Ioi (0 : ℝ), cosTransform g τ * cosTransform h τ * archKernel τ)
      - ∑' n : ℕ, combTerm g h n := fun g => rfl
  rw [e, hform, hform]
  have hπ : 0 < 1 / Real.pi := by positivity
  set Pc := poleMoment (xiCut X)
  set Pk := poleMoment xiKernel
  set Ph := poleMoment h
  set Ic := ∫ τ in Ioi (0 : ℝ), cosTransform (xiCut X) τ * cosTransform h τ * archKernel τ
  set Ik := ∫ τ in Ioi (0 : ℝ), cosTransform xiKernel τ * cosTransform h τ * archKernel τ
  set Sc := ∑' n : ℕ, combTerm (xiCut X) h n
  set Sk := ∑' n : ℕ, combTerm xiKernel h n
  have e2 : 2 * Pc * Ph + 1 / Real.pi * Ic - Sc - (2 * Pk * Ph + 1 / Real.pi * Ik - Sk)
      = 2 * (Pc - Pk) * Ph + 1 / Real.pi * (Ic - Ik) - (Sc - Sk) := by ring
  rw [e2]
  have b1 : |2 * (Pc - Pk) * Ph| ≤ 2 * |Ph| * ∫ u, |xiTail X u| * Real.exp (1 / 2 * |u|) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc 2 * |Pc - Pk| * |Ph| = 2 * |Ph| * |Pc - Pk| := by ring
      _ ≤ 2 * |Ph| * ∫ u, |xiTail X u| * Real.exp (1 / 2 * |u|) :=
          mul_le_mul_of_nonneg_left hP (by positivity)
  have b2 : |1 / Real.pi * (Ic - Ik)| ≤ 1 / Real.pi
      * ((∫ u, |xiTail X u|) * ∫ τ in Ioi (0 : ℝ), |cosTransform h τ * archKernel τ|) := by
    rw [abs_mul, abs_of_pos hπ]
    exact mul_le_mul_of_nonneg_left hA hπ.le
  calc |2 * (Pc - Pk) * Ph + 1 / Real.pi * (Ic - Ik) - (Sc - Sk)|
      ≤ |2 * (Pc - Pk) * Ph + 1 / Real.pi * (Ic - Ik)| + |Sc - Sk| := abs_sub _ _
    _ ≤ (|2 * (Pc - Pk) * Ph| + |1 / Real.pi * (Ic - Ik)|) + |Sc - Sk| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add b1 b2) hS

/-! ### The mollified cuts are nearly null -/

theorem abs_poleMoment_le_of_support {θ : ℝ → ℝ} {a : ℝ} (hθ : Integrable θ)
    (hsupp : ∀ w, a < |w| → θ w = 0) : |poleMoment θ| ≤ Real.exp (a / 2) * ∫ u, |θ u| := by
  unfold poleMoment
  have hpt : ∀ u, ‖θ u * Real.exp (-u / 2)‖ ≤ Real.exp (a / 2) * |θ u| := by
    intro u
    rw [Real.norm_eq_abs, abs_mul, Real.abs_exp, mul_comm]
    by_cases hu : a < |u|
    · rw [hsupp u hu, abs_zero, mul_zero, mul_zero]
    · have h1 : -u / 2 ≤ a / 2 := by linarith [neg_abs_le u, not_lt.mp hu]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h1) (abs_nonneg _)
  have key := norm_integral_le_of_norm_le (f := fun u => θ u * Real.exp (-u / 2)) (hθ.abs.const_mul _)
    (Eventually.of_forall hpt)
  rw [integral_const_mul] at key
  exact key

/-- **The mollified cuts of the kernel are nearly null, with a rate.** For an even window `ρ` there is `C` with:
for every level `x > 1` and every `X ≥ 0`, the window `ρ ⋆ Φ_X` is null up to
`C ((log x)/2 + ½) e^{3 (log x)/2 − 4X}` against every even unit `L²` function of the level. On the route: the
input of the overlap doors that does not depend on the zeros, proved. -/
theorem nearNull_mol_xiCut {yρ : ℝ} (hyρ : 1 ≤ yρ) {ρ : ℝ → ℝ} (hρ : IsWindow yρ ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x X : ℝ, 1 < x → 0 ≤ X →
      NearNull x (C * (Real.log x / 2 + 1 / 2) * Real.exp (3 * (Real.log x / 2) - 4 * X))
        (mol ρ (xiCut X)) := by
  obtain ⟨R, hR⟩ := window_bounded hρ
  have hR0 : 0 ≤ R := (abs_nonneg (ρ 0)).trans (hR 0)
  have hyρ0 : 0 < yρ := by linarith
  set r : ℝ := Real.log yρ / 2 with hr
  have hr0 : 0 ≤ r := div_nonneg (Real.log_nonneg hyρ) (by norm_num)
  set Pρ : ℝ := |poleMoment ρ| with hPρ
  set Aρ : ℝ := ∫ τ in Ioi (0 : ℝ), |cosTransform ρ τ * archKernel τ| with hAρ
  set M : ℝ → ℝ := fun c => ∫ u, |xiKernel u| * Real.exp (c * |u|) with hM
  set Z : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ 2 with hZ
  have hM0 : ∀ c, 0 ≤ M c := fun c =>
    integral_nonneg fun u => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hAρ0 : 0 ≤ Aρ := integral_nonneg fun τ => abs_nonneg _
  have hZ0 : 0 ≤ Z := tsum_nonneg fun n => by positivity
  have hPρ0 : 0 ≤ Pρ := abs_nonneg _
  set C1 : ℝ := 2 * Pρ * M (1 / 2 + 4) with hC1
  set C2 : ℝ := 1 / Real.pi * (M (0 + 4) * Aρ) with hC2
  set C3 : ℝ := 2 * (R * Real.exp (3 * r) * M (3 + 4)) * Z with hC3
  have hC10 : 0 ≤ C1 := by rw [hC1]; exact mul_nonneg (mul_nonneg (by norm_num) hPρ0) (hM0 _)
  have hC20 : 0 ≤ C2 := by
    rw [hC2]; exact mul_nonneg (by positivity) (mul_nonneg (hM0 _) hAρ0)
  have hC30 : 0 ≤ C3 := by
    rw [hC3]
    exact mul_nonneg (mul_nonneg (by norm_num)
      (mul_nonneg (mul_nonneg hR0 (Real.exp_pos _).le) (hM0 _))) hZ0
  refine ⟨C1 + C2 + C3, by linarith, fun x X hx hX θ hL hev hsupp hunit => ?_⟩
  set a : ℝ := Real.log x / 2 with ha
  have ha0 : 0 ≤ a := div_nonneg (Real.log_nonneg hx.le) (by norm_num)
  have hθ : Integrable θ := integrable_of_memLp_support hL hsupp
  set N : ℝ := ∫ u, |θ u| with hN
  have hN0 : 0 ≤ N := integral_nonneg fun u => abs_nonneg _
  have hN1 : N ≤ a + 1 / 2 := integral_abs_le_of_unit ha0 hL hsupp hunit
  have hx0 : 0 < x := by linarith
  have hw : IsWindow (yρ * x) (mol ρ θ) := isWindow_mol hyρ0 hx0 hρ hev hsupp hθ.locallyIntegrable
  have hy' : 1 < yρ * x := by nlinarith
  have hHw : ∀ v, |mol ρ θ v| ≤ R * N := abs_mol_le hR hθ
  rw [weilBInf_mol hρ (xiCut_isWindow hX) hθ hsupp]
  have main := abs_weilBInf_xiCut_le hy' hw hHw hX
  -- the tails
  set E : ℝ := Real.exp (-(4 * X)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have t1 : (∫ u, |xiTail X u| * Real.exp (1 / 2 * |u|)) ≤ E * M (1 / 2 + 4) :=
    xiKernel_tail_le (1 / 2) (b := 4) (by norm_num) hX
  have t2 : (∫ u, |xiTail X u|) ≤ E * M (0 + 4) := by
    have h := xiKernel_tail_le 0 (b := 4) (by norm_num) hX
    have e : (∫ u, |xiKernel u - xiCut X u| * Real.exp (0 * |u|)) = ∫ u, |xiTail X u| := by
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      show |xiKernel u - xiCut X u| * Real.exp (0 * |u|) = |xiTail X u|
      rw [zero_mul, Real.exp_zero, mul_one]
      rfl
    rw [e] at h
    exact h
  have t3 : (∫ w, |xiTail X w| * Real.exp (3 * |w|)) ≤ E * M (3 + 4) :=
    xiKernel_tail_le 3 (b := 4) (by norm_num) hX
  have hT1 : 0 ≤ ∫ u, |xiTail X u| * Real.exp (1 / 2 * |u|) :=
    integral_nonneg fun u => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hT2 : 0 ≤ ∫ u, |xiTail X u| := integral_nonneg fun u => abs_nonneg _
  have hT3 : 0 ≤ ∫ w, |xiTail X w| * Real.exp (3 * |w|) :=
    integral_nonneg fun u => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  -- the window `ρ ⋆ θ`
  have hpw : |poleMoment (mol ρ θ)| ≤ Pρ * (Real.exp (a / 2) * N) := by
    rw [poleMoment_mol ρ θ (RH.ConnectWeil.int_pole hρ) (integrable_mul_exp_neg_half hθ hsupp), abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_poleMoment_le_of_support hθ hsupp) (abs_nonneg _)
  have hρc := hρ.smooth.continuous
  have hρs := RH.Thesis.CC.window_hasCompactSupport hρ
  have hintρ : IntegrableOn (fun τ : ℝ => cosTransform ρ τ * archKernel τ) (Ioi 0) :=
    window_cos_arch_integrable hρ
  have haw : (∫ τ in Ioi (0 : ℝ), |cosTransform (mol ρ θ) τ * archKernel τ|) ≤ N * Aρ := by
    rw [hAρ, ← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun τ => abs_nonneg _)
      ((Integrable.abs hintρ).const_mul N) (Eventually.of_forall fun τ => ?_)
    show |cosTransform (mol ρ θ) τ * archKernel τ| ≤ N * |cosTransform ρ τ * archKernel τ|
    rw [cosTransform_mol hρc hρs hρ.even hθ, abs_mul, abs_mul, abs_mul]
    calc |cosTransform ρ τ| * |cosTransform θ τ| * |archKernel τ|
        ≤ |cosTransform ρ τ| * N * |archKernel τ| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (abs_cosTransform_le_integral hθ τ) (abs_nonneg _)) (abs_nonneg _)
      _ = N * (|cosTransform ρ τ| * |archKernel τ|) := by ring
  have hlev : Real.log (yρ * x) / 2 = r + a := by
    rw [Real.log_mul hyρ0.ne' hx0.ne', hr, ha]; ring
  -- sizes
  set G : ℝ := Real.exp (3 * a) with hG
  have hG1 : 1 ≤ G := Real.one_le_exp (by positivity)
  have hg2 : Real.exp (a / 2) ≤ G := Real.exp_le_exp.mpr (by linarith)
  have hG0 : 0 < G := Real.exp_pos _
  have s1 : 2 * |poleMoment (mol ρ θ)| * (∫ u, |xiTail X u| * Real.exp (1 / 2 * |u|))
      ≤ C1 * (N * (E * G)) := by
    have h1 : 2 * |poleMoment (mol ρ θ)| ≤ 2 * (Pρ * (G * N)) :=
      mul_le_mul_of_nonneg_left
        (hpw.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg2 hN0) hPρ0))
        (by norm_num)
    calc 2 * |poleMoment (mol ρ θ)| * (∫ u, |xiTail X u| * Real.exp (1 / 2 * |u|))
        ≤ 2 * (Pρ * (G * N)) * (E * M (1 / 2 + 4)) :=
          mul_le_mul h1 t1 hT1 (by positivity)
      _ = C1 * (N * (E * G)) := by rw [hC1]; ring
  have s2 : 1 / Real.pi * ((∫ u, |xiTail X u|)
        * ∫ τ in Ioi (0 : ℝ), |cosTransform (mol ρ θ) τ * archKernel τ|) ≤ C2 * (N * (E * G)) := by
    have hI0 : 0 ≤ ∫ τ in Ioi (0 : ℝ), |cosTransform (mol ρ θ) τ * archKernel τ| :=
      integral_nonneg fun τ => abs_nonneg _
    have h1 : (∫ u, |xiTail X u|) * ∫ τ in Ioi (0 : ℝ), |cosTransform (mol ρ θ) τ * archKernel τ|
        ≤ (E * M (0 + 4)) * (N * Aρ) :=
      mul_le_mul t2 haw hI0 (mul_nonneg hE0.le (hM0 _))
    have h2 : (E * M (0 + 4)) * (N * Aρ) ≤ (E * M (0 + 4)) * (N * Aρ) * G :=
      le_mul_of_one_le_right (mul_nonneg (mul_nonneg hE0.le (hM0 _)) (mul_nonneg hN0 hAρ0)) hG1
    calc 1 / Real.pi * ((∫ u, |xiTail X u|)
          * ∫ τ in Ioi (0 : ℝ), |cosTransform (mol ρ θ) τ * archKernel τ|)
        ≤ 1 / Real.pi * ((E * M (0 + 4)) * (N * Aρ) * G) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
      _ = C2 * (N * (E * G)) := by rw [hC2]; ring
  have s3 : 2 * (R * N * Real.exp (3 * (Real.log (yρ * x) / 2))
        * ∫ w, |xiTail X w| * Real.exp (3 * |w|)) * ∑' n : ℕ, 1 / (n : ℝ) ^ 2 ≤ C3 * (N * (E * G)) := by
    have hexp : Real.exp (3 * (Real.log (yρ * x) / 2)) = Real.exp (3 * r) * G := by
      rw [hlev, hG, ← Real.exp_add]; congr 1; ring
    rw [hexp]
    have h1 : R * N * (Real.exp (3 * r) * G) * ∫ w, |xiTail X w| * Real.exp (3 * |w|)
        ≤ R * N * (Real.exp (3 * r) * G) * (E * M (3 + 4)) :=
      mul_le_mul_of_nonneg_left t3 (by positivity)
    calc 2 * (R * N * (Real.exp (3 * r) * G) * ∫ w, |xiTail X w| * Real.exp (3 * |w|))
          * ∑' n : ℕ, 1 / (n : ℝ) ^ 2
        ≤ 2 * (R * N * (Real.exp (3 * r) * G) * (E * M (3 + 4))) * Z :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) hZ0
      _ = C3 * (N * (E * G)) := by rw [hC3]; ring
  have hEG : E * G = Real.exp (3 * a - 4 * X) := by
    rw [hE, hG, ← Real.exp_add]; congr 1; ring
  have hEG0 : 0 ≤ E * G := by positivity
  calc |weilBInf (xiCut X) (mol ρ θ)|
      ≤ C1 * (N * (E * G)) + C2 * (N * (E * G)) + C3 * (N * (E * G)) :=
        main.trans (add_le_add (add_le_add s1 s2) s3)
    _ = (C1 + C2 + C3) * (N * (E * G)) := by ring
    _ ≤ (C1 + C2 + C3) * ((a + 1 / 2) * (E * G)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hN1 hEG0) (by linarith)
    _ = (C1 + C2 + C3) * (a + 1 / 2) * Real.exp (3 * a - 4 * X) := by rw [hEG]; ring

/-! ### The door -/

/-- **Door.** Let `ρ` be an even window. Ground states `θ k` at levels `x k → ∞` whose overlap with the mollified
cut of the kernel of `ξ`, `ρ ⋆ Φ_X` with `X = (log x k)/2 − 1 − (log yρ)/2` (the largest cut that fits the level),
stays above one `δ > 0`, give Mathlib's `RiemannHypothesis`. On the route: the near-nullity is proved, so the one
input left is that the ground state is not orthogonal to the kernel of `ξ`. -/
theorem riemannHypothesis_of_kernel_overlap {yρ : ℝ} (hyρ : 1 ≤ yρ) {ρ : ℝ → ℝ} (hρ : IsWindow yρ ρ)
    (x : ℕ → ℝ) (hx : Tendsto x atTop atTop) (hxbig : ∀ k, yρ * Real.exp 2 ≤ x k) (m : ℕ → ℝ)
    (θ : ℕ → ℝ → ℝ) (hgs : ∀ k, IsGroundState (x k) (m k) (θ k)) (δ : ℝ) (hδ : 0 < δ)
    (hov : ∀ k, δ ≤ |∫ w, θ k w * mol ρ (xiCut (Real.log (x k) / 2 - 1 - Real.log yρ / 2)) w|) :
    _root_.RiemannHypothesis := by
  obtain ⟨C, hC0, hC⟩ := nearNull_mol_xiCut hyρ hρ
  have hyρ0 : 0 < yρ := by linarith
  have he2 : (1 : ℝ) < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hxpos : ∀ k, 0 < x k := fun k => lt_of_lt_of_le (by positivity) (hxbig k)
  have hx1 : ∀ k, 1 < x k := fun k => lt_of_lt_of_le (by nlinarith) (hxbig k)
  have hX0 : ∀ k, 0 ≤ Real.log (x k) / 2 - 1 - Real.log yρ / 2 := by
    intro k
    have h1 : Real.log (yρ * Real.exp 2) ≤ Real.log (x k) :=
      Real.log_le_log (by positivity) (hxbig k)
    rw [Real.log_mul hyρ0.ne' (Real.exp_pos 2).ne', Real.log_exp] at h1
    linarith
  -- the level of the mollified cut is the level itself
  have hlevel : ∀ k, yρ * Real.exp (2 * (Real.log (x k) / 2 - 1 - Real.log yρ / 2 + 1)) = x k := by
    intro k
    have e : 2 * (Real.log (x k) / 2 - 1 - Real.log yρ / 2 + 1) = Real.log (x k) - Real.log yρ := by ring
    rw [e, Real.exp_sub, Real.exp_log (hxpos k), Real.exp_log hyρ0]
    field_simp
  have hh : ∀ k, IsWindow (x k) (mol ρ (xiCut (Real.log (x k) / 2 - 1 - Real.log yρ / 2))) := by
    intro k
    have hc := xiCut_isWindow (hX0 k)
    have hwin := isWindow_mol hyρ0 (Real.exp_pos _) hρ hc.even hc.support
      hc.smooth.continuous.locallyIntegrable
    rw [hlevel k] at hwin
    exact hwin
  have ha : Tendsto (fun k => Real.log (x k) / 2) atTop atTop :=
    (Real.tendsto_log_atTop.comp hx).atTop_div_const (by norm_num)
  have hF : Tendsto (fun a : ℝ => C * (a + 1 / 2) * Real.exp (3 * a - 4 * (a - 1 - Real.log yρ / 2)))
      atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h2 := Real.tendsto_exp_neg_atTop_nhds_zero
    have h3 := ((h1.add (h2.const_mul (1 / 2))).const_mul (C * Real.exp (4 + 4 * (Real.log yρ / 2))))
    rw [mul_zero, add_zero, mul_zero] at h3
    refine h3.congr fun a => ?_
    have e : 3 * a - 4 * (a - 1 - Real.log yρ / 2) = (4 + 4 * (Real.log yρ / 2)) + (-a) := by ring
    have e2 : Real.exp (3 * a - 4 * (a - 1 - Real.log yρ / 2))
        = Real.exp (4 + 4 * (Real.log yρ / 2)) * Real.exp (-a) := by rw [e, Real.exp_add]
    rw [e2]
    ring
  have hε : Tendsto (fun k => C * (Real.log (x k) / 2 + 1 / 2)
      * Real.exp (3 * (Real.log (x k) / 2) - 4 * (Real.log (x k) / 2 - 1 - Real.log yρ / 2)))
      atTop (𝓝 0) := hF.comp ha
  exact riemannHypothesis_of_nearNull_overlap x hx m θ hgs x hx1 (fun _ => le_rfl)
    (fun k => mol ρ (xiCut (Real.log (x k) / 2 - 1 - Real.log yρ / 2))) hh _ hε
    (fun k => hC (x k) _ (hx1 k) (hX0 k)) δ hδ hov

end RH.Connections.NullWindow

#print axioms RH.Connections.NullWindow.xiTail_measurable
#print axioms RH.Connections.NullWindow.abs_xiTail_le
#print axioms RH.Connections.NullWindow.weight_integrable_of_abs_le
#print axioms RH.Connections.NullWindow.abs_crossAutocorr_le_gen
#print axioms RH.Connections.NullWindow.abs_combTerm_le
#print axioms RH.Connections.NullWindow.combTerm_summable
#print axioms RH.Connections.NullWindow.crossAutocorr_sub_xiCut
#print axioms RH.Connections.NullWindow.combTerm_sub_xiCut
#print axioms RH.Connections.NullWindow.abs_cosTransform_le_integral
#print axioms RH.Connections.NullWindow.abs_weilBInf_xiCut_le
#print axioms RH.Connections.NullWindow.abs_poleMoment_le_of_support
#print axioms RH.Connections.NullWindow.nearNull_mol_xiCut
#print axioms RH.Connections.NullWindow.riemannHypothesis_of_kernel_overlap
